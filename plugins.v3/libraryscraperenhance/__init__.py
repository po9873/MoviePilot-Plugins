import importlib.util
import difflib
import hashlib
import json
import os
import queue
import re
import shutil
import subprocess
import threading
import time
import traceback
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from pathlib import Path
from typing import List, Tuple, Dict, Any, Optional, Callable
from dateutil.parser import isoparse
import pytz
from apscheduler.triggers.cron import CronTrigger
from app import schemas
from app.chain.scraping import ScrapingChain, ScrapingConfig
from app.schemas.types import ScrapingPolicy
from app.chain.media.facade import MediaChain
from app.chain.storage import StorageChain
from app.sdk.config import settings
from app.sdk.media import MetaInfoPath
from app.db.oper.transferhistory import TransferHistoryOper
from app.db.oper.systemconfig import SystemConfigOper
from app.sdk.media import NfoReader
from app.sdk.logging import logger
from app.plugins import _PluginBase
from app.schemas import MediaSource, MediaType
from app.sdk.media import resolve_media_identity
from app.sdk.utilities import SystemUtils
from app.sdk.network import RequestUtils
from app.domain.meta.metamusic import MetaMusic
from app.modules.douban import DoubanApi
from app.sdk.cache import Cache
from app.sdk.events import eventmanager, Event
from app.sdk.services import MediaServerHelper
from app.sdk.utilities import StringUtils
from app.schemas import WebhookEventInfo, ServiceInfo
from app.schemas.types import EventType, MessageType
try:
    from app.modules.themoviedb import TmdbApi
except Exception:
    TmdbApi = None
_METADATA_SOURCES = {
    "TMDB": "themoviedb",
    "Douban": "douban",
    "Bangumi": "bangumi",
    "AniList": "anilist",
    "IMDb": "imdb",
    "TVDB": "tvdb",
    "DoubanMusic": "douban_music",
    "MusicBrainz": "musicbrainz",
    "TheAudioDB": "theaudiodb",
}
_SOURCE_TITLES = {
    "TMDB": "TMDB",
    "Douban": "豆瓣",
    "Bangumi": "Bangumi",
    "AniList": "AniList",
    "IMDb": "IMDb",
    "TVDB": "TVDB",
    "DoubanMusic": "豆瓣音乐",
    "MusicBrainz": "MusicBrainz",
    "TheAudioDB": "TheAudioDB",
}
_MOVIE_SOURCES = ("TMDB", "Douban", "Bangumi", "AniList", "IMDb", "TVDB")
_MUSIC_SOURCES = ("DoubanMusic", "MusicBrainz", "TheAudioDB")
_MUSIC_DIR_KEYWORDS = ("音乐", "music", "album", "专辑", "song", "audio")
_NFO_ROOT_ENDS = ("</episodedetails>", "</movie>", "</tvshow>", "</season>")
# 插件写入的中文完整演员块标记：增量/校验据此判断「演员齐全且已是中文」，
# 避免旧版 NFO（只有零星客串/英文角色）被当成正常内容跳过。
_NFO_ACTOR_MARKER = "<!-- lse-actors-zh -->"
def _credit_field(credit: Any, key: str, default: Any = None) -> Any:
    """兼容 dict / pydantic 对象两种演员条目取值。"""
    if isinstance(credit, dict):
        return credit.get(key, default)
    return getattr(credit, key, default)
def _build_nfo_actor_blocks(mediainfo) -> List[str]:
    """把刮削时的 mediainfo.actors 转成 NFO <actor> 节点文本（格式同 MP 刮削产物）。"""
    from xml.sax.saxutils import escape as _xml
    actors = getattr(mediainfo, "actors", None) or []
    if not actors:
        return []
    ms = str(getattr(mediainfo, "media_source", "") or "").lower()
    is_tmdb = "tmdb" in ms or "themoviedb" in ms
    blocks: List[str] = []
    for credit in actors:
        profile, avatar_url = "", ""
        if isinstance(credit, str):
            name, role, tmdb_id, thumb = credit.strip(), "", "", ""
        else:
            name = str(_credit_field(credit, "name") or "").strip()
            role = str(_credit_field(credit, "character") or _credit_field(credit, "role") or "").strip()
            profile = _credit_field(credit, "profile_path")
            avatar = _credit_field(credit, "avatar")
            if isinstance(avatar, dict):
                avatar_url = str(avatar.get("large") or avatar.get("normal") or "").strip()
            else:
                avatar_url = str(avatar or "").strip()
            raw_id = str(_credit_field(credit, "id") or "").strip()
            tid = raw_id if (raw_id.isdigit() and (is_tmdb or profile)) else ""
            tmdb_id = tid
            thumb = f"https://image.tmdb.org/t/p/original{profile}" if (profile and tid) else ""
        if not name:
            continue
        # 几处都找不到头像的龙套：不写进 NFO（资料库无剧照、豆瓣无头像）
        if not profile and not avatar_url:
            continue
        role = re.sub(r"^(饰|饰演)\s*", "", role).strip()
        lines = ["  <actor>", f"    <name>{_xml(name)}</name>", "    <type>Actor</type>"]
        if role:
            lines.append(f"    <role>{_xml(role)}</role>")
        if tmdb_id:
            lines.append(f"    <tmdbid>{tmdb_id}</tmdbid>")
        if thumb:
            lines.append(f"    <thumb>{_xml(thumb)}</thumb>")
        if tmdb_id:
            lines.append(f"    <profile>https://www.themoviedb.org/person/{tmdb_id}</profile>")
        lines.append("  </actor>")
        blocks.append("\n".join(lines))
    return blocks
def _patch_nfo_actors_from_mediainfo(fileitem, mediainfo, replace_existing: bool = False) -> None:
    """插件刮削流程的 NFO 演员补写：刮削生成/跳过 NFO 后，若 NFO 里没有 <actor>"""
    if not fileitem or not mediainfo:
        return
    raw = str(getattr(fileitem, "path", "") or "").strip()
    if not raw:
        return
    mtype = getattr(mediainfo, "type", None)
    mtype_name = str(getattr(mtype, "value", mtype) or "").lower()
    if mtype_name == "music":
        return
    p = Path(raw)
    ftype = str(getattr(fileitem, "type", "") or "").lower()
    if ftype == "file" or p.suffix:
        candidates = [p.with_suffix(".nfo")]
    else:
        if mtype_name == "movie":
            candidates = [p / "movie.nfo", p / (p.name + ".nfo")]
        elif re.match(r"^season\s*\d+$", p.name, re.I):
            candidates = [p / "season.nfo"]
        else:
            candidates = [p / "tvshow.nfo"]
    blocks = None
    for nfo in candidates:
        try:
            if not nfo.exists():
                # MP 的 metadata_nfo 偶发返回空（例如单集缺 TMDb 分集信息），这里兜底补建
                # 最小 NFO，保证 NFO 存在且中文演员块写入，不被增量重复判成缺 NFO。
                from xml.sax.saxutils import escape as _xml
                if blocks is None:
                    blocks = _build_nfo_actor_blocks(mediainfo)
                if not blocks:
                    continue
                _title = _xml(str(getattr(mediainfo, "title", "") or p.stem))
                _ms = str(getattr(mediainfo, "media_source", "") or "").lower()
                _mid = str(getattr(mediainfo, "media_id", "") or "").strip()
                _utype = ("tmdb" if ("tmdb" in _ms or "themoviedb" in _ms) else
                          "imdb" if "imdb" in _ms else
                          "tvdb" if "tvdb" in _ms else
                          "douban" if "douban" in _ms else "")
                if ftype == "file" or p.suffix:
                    _root = "movie" if mtype_name == "movie" else "episodedetails"
                elif mtype_name == "movie":
                    _root = "movie"
                elif re.match(r"^season\s*\d+$", p.name, re.I):
                    _root = "season"
                else:
                    _root = "tvshow"
                out = ['<?xml version="1.0" encoding="utf-8"?>', f"<{_root}>"]
                if _utype and _mid:
                    _uid = _xml(_mid)
                    out.append(f'  <uniqueid type="{_utype}" default="true">{_uid}</uniqueid>')
                    out.append(f'  <{_utype}id>{_uid}</{_utype}id>')
                if _root == "episodedetails":
                    _sm = re.search(r"S(\d+)\s*E(\d+)", p.name, re.I)
                    _season = getattr(mediainfo, "season", None)
                    _episode = getattr(mediainfo, "episode", None)
                    _season = _season if _season not in (None, "") else (_sm.group(1) if _sm else "")
                    _episode = _episode if _episode not in (None, "") else (_sm.group(2) if _sm else "")
                    out.append(f"  <title>{_title}</title>")
                    if _season != "":
                        out.append(f"  <season>{_season}</season>")
                    if _episode != "":
                        out.append(f"  <episode>{_episode}</episode>")
                elif _root == "movie":
                    out.append(f"  <title>{_title}</title>")
                    _year = getattr(mediainfo, "year", None)
                    if _year:
                        out.append(f"  <year>{_xml(str(_year))}</year>")
                elif _root == "tvshow":
                    out.append(f"  <title>{_title}</title>")
                else:
                    _sm2 = re.match(r"^season\s*(\d+)$", p.name, re.I)
                    if _sm2:
                        out.append(f"  <seasonnumber>{_sm2.group(1)}</seasonnumber>")
                out.extend(blocks)
                out.append("  " + _NFO_ACTOR_MARKER)
                out.append(f"</{_root}>")
                nfo.write_text("\n".join(out) + "\n", encoding="utf-8")
                logger.info(f"刮削 NFO 缺失补建：{nfo.name}（{len(blocks)} 人）")
                continue
            text = nfo.read_text(encoding="utf-8")
            if re.search(r"<actor[\s>]", text, re.I):
                if not replace_existing:
                    continue
                # 全量覆盖/异常重写：旧演员块（含旧标记）整块清掉，写入已中文化的本次演员
                text = re.sub(r"[ \t]*<actor>.*?</actor>\s*", "", text, flags=re.S)
                text = re.sub(r"[ \t]*<!--\s*lse-actors-zh\s*-->\s*", "", text)
            root_end = next((tag for tag in _NFO_ROOT_ENDS if tag in text), None)
            if not root_end:
                continue
            if blocks is None:
                blocks = _build_nfo_actor_blocks(mediainfo)
            if not blocks:
                return
            insert_blocks = blocks + ["  " + _NFO_ACTOR_MARKER]
            nfo.write_text(
                text.replace(root_end, "\n".join(insert_blocks) + "\n" + root_end),
                encoding="utf-8",
            )
            logger.info(f"刮削 NFO 演员补写：{nfo.name}（{len(blocks)} 人）")
        except Exception as err:
            logger.debug(f"刮削 NFO 演员补写跳过 {nfo}: {err}")
class _LibraryScrapingEnhanceChain(ScrapingChain):
    """媒体库刮削增强：排除预览缓存目录 + 补缺专用策略。"""
    missing_only = False
    _MISSINGONLY_KEYS = (
        "movie_nfo", "movie_poster", "movie_backdrop", "movie_logo", "movie_disc",
        "movie_banner", "movie_thumb", "movie_landscape", "movie_clearart",
        "tv_nfo", "tv_poster", "tv_backdrop", "tv_logo", "tv_banner",
        "tv_thumb", "tv_landscape", "tv_clearart",
        "season_nfo", "season_poster", "season_backdrop", "season_banner",
        "season_thumb", "season_landscape",
        "episode_nfo", "episode_thumb",
    )
    def _apply_missing_only(self):
        """把刮削策略临时替换为「仅缺失」，已有 NFO/图片一律不动。"""
        if self.missing_only:
            self.scraping_policies = ScrapingConfig(
                {k: ScrapingPolicy.MISSINGONLY for k in self._MISSINGONLY_KEYS}
            )
    def scrape_metadata(self, fileitem, *args, **kwargs):
        if fileitem and LibraryScraperEnhance._LibraryScraperEnhance__is_trickplay_path(Path(fileitem.path)):
            return False, "跳过 Jellyfin 预览缓存目录"
        self._apply_missing_only()
        result = super().scrape_metadata(fileitem, *args, **kwargs)
        # 刮削时就把演员写进 NFO（缺 <actor> 才补；全量/异常重写时整块替换旧演员）
        try:
            _patch_nfo_actors_from_mediainfo(
                fileitem, kwargs.get("mediainfo"),
                bool(kwargs.get("overwrite")) or bool(getattr(self, "replace_actor_blocks", False)),
            )
        except Exception:
            pass
        return result
class LibraryScraperEnhance(_PluginBase):
    """媒体库刮削增强：增量+校验双定时、占位NFO修复、数据源/演员/图片可选、Emby刷新、演职人员增强。"""
    plugin_name = "媒体库刮削增强"
    plugin_desc = "对媒体库进行刮削，补齐缺失元数据和图片。"
    plugin_icon = "scraper.png"
    plugin_version = "3.2.1"
    plugin_author = "po9873"
    author_url = ""
    plugin_config_prefix = "libraryscraperenhance_"
    plugin_order = 7
    user_level = 1
    _scheduler = None
    _enabled = False
    _onlyonce = False
    _run_mode = "full"
    _MODE_NAMES = {"incr": "增量", "full": "全量", "verify": "校验补齐", "mirror": "回传网盘",
                   "actor": "演员增强", "cd2fix": "CloudDrive2联动修复",
                   "posterfix": "海报中文修复", "namerepair": "串名修复"}
    _cron_incr = None
    _cron_verify = None
    _scraper_paths = ""
    _exclude_paths = ""
    _scraper_storage = "local"
    _mirror_enabled = False
    _mirror_storage = ""
    _mirror_src_storage = "local"
    _mirror_root_local = ""
    _mirror_root_remote = ""
    _mirror_roots_local = []
    _mirror_roots_remote = []
    _mirror_force = False
    _mirror_paths = None
    _cron_mirror = None
    _mirror_delay = 0.0
    _mirror_batch = 0
    _mirror_rest = 0.0
    _mirror_cooldown = 300
    _mirror_max_files = 0
    _mirror_until = 0.0
    _mirror_fail_streak = 0
    _mirror_cooldowns = 0
    _mirror_abort = False
    _mirror_last_err = ""
    _mirror_last_call = 0.0
    _mirror_is_net = True
    _mirror_throttle_enabled = True
    _cd2_link_enabled = True
    _cd2_gate_wait = 10
    _cd2_gate_poll = 5
    _cd2_client = None
    _cd2_link_stat = None
    _mirror_stat = None
    _mirror_dir_cache = None
    _main_source = ""
    _actor_source = "Douban"
    _music_artist_source = ""
    _music_name_source = ""
    _music_avatar_source = ""
    _emby_refresh = False
    _emby_server = ""
    _emby_host = ""
    _emby_apikey = ""
    _actor_enhance_enabled = False
    _clearcache = False
    _mediaservers = None
    _num = None
    _cron = None
    _tmdbapi = TmdbApi() if TmdbApi is not None else None
    _doubanapi = DoubanApi()
    _cache = Cache("ttl", 2000, 7 * 24 * 60 * 60)
    _queue = queue.Queue()
    _stop_event = None
    _consumer = None
    _name_source = "Douban"
    _avatar_source = "themoviedb"
    _event = threading.Event()
    # 并发刮削时对共享状态（断点指纹、缺图标记、计数）加锁，避免并发写坏文件
    _scrape_state_lock = threading.RLock()
    _scrape_workers = 8
    _running_mode = None
    _running_since = 0.0
    _MODE_STALE_HOURS = 4
    _target_dir = "dir"
    _target_file = "file"
    def __notify(self, title: str, text: str = "") -> None:
        """运行节点通知：走 MP 内置通知渠道（TG/微信/钉钉等配置的渠道都会收到）。"""
        try:
            self.post_message(mtype=MessageType.Plugin, title=title, text=text)
        except Exception as err:
            logger.warn(f"发送通知失败：{err}")
    def init_plugin(self, config: dict = None):
        """读取配置并重建一次性刮削任务。"""
        if config:
            self._enabled = config.get("enabled") or False
            self._onlyonce = config.get("onlyonce") or False
            self._run_mode = config.get("run_mode") or "full"
            if self._run_mode not in ("incr", "full", "verify", "mirror", "actor", "cd2fix", "posterfix", "namerepair"):
                self._run_mode = "full"
            self._cron_incr = config.get("cron_incr") or ""
            self._cron_verify = config.get("cron_verify") or ""
            self._scraper_paths = config.get("scraper_paths") or ""
            if isinstance(self._scraper_paths, list):
                self._scraper_paths = "\n".join(str(x) for x in self._scraper_paths if x)
            self._exclude_paths = config.get("exclude_paths") or ""
            if isinstance(self._exclude_paths, list):
                self._exclude_paths = "\n".join(str(x) for x in self._exclude_paths if x)
            self._scraper_storage = config.get("scraper_storage") or "local"
            self._mirror_enabled = config.get("mirror_enabled") or False
            self._mirror_storage = (config.get("mirror_storage") or "").strip()
            self._mirror_src_storage = (config.get("mirror_src_storage") or "local").strip()
            def _roots_list(val):
                out = []
                for x in (val or []):
                    s = str(x or "").strip()
                    if not s:
                        continue
                    if not s.startswith("/"):
                        s = "/" + s
                    out.append(s.rstrip("/"))
                return out
            self._mirror_roots_local = _roots_list(config.get("mirror_roots_local"))
            self._mirror_roots_remote = _roots_list(config.get("mirror_roots_remote"))
            if not self._mirror_roots_local:
                _single = (config.get("mirror_root_local") or "").strip().rstrip("/")
                if _single:
                    self._mirror_roots_local = [_single]
            if not self._mirror_roots_remote:
                _remote = (config.get("mirror_root_remote") or "").strip()
                if _remote and not _remote.startswith("/"):
                    _remote = "/" + _remote
                if _remote.rstrip("/"):
                    self._mirror_roots_remote = [_remote.rstrip("/")]
            self._mirror_root_local = self._mirror_roots_local[0] if self._mirror_roots_local else ""
            self._mirror_root_remote = self._mirror_roots_remote[0] if self._mirror_roots_remote else ""
            self._mirror_force = config.get("mirror_force") or False
            self._mirror_paths = config.get("mirror_paths") or []
            if isinstance(self._mirror_paths, str):
                self._mirror_paths = [x for x in self._mirror_paths.split("\n") if x]
            self._cron_mirror = config.get("cron_mirror") or ""
            try:
                self._mirror_delay = float(config.get("mirror_delay") or 0)
            except Exception:
                self._mirror_delay = 0.0
            try:
                self._mirror_batch = int(float(config.get("mirror_batch") or 0))
            except Exception:
                self._mirror_batch = 0
            try:
                self._mirror_rest = float(config.get("mirror_rest") or 0)
            except Exception:
                self._mirror_rest = 0.0
            try:
                self._mirror_cooldown = int(float(config.get("mirror_cooldown") or 300))
            except Exception:
                self._mirror_cooldown = 300
            try:
                self._mirror_max_files = int(float(config.get("mirror_max_files") or 0))
            except Exception:
                self._mirror_max_files = 0
            self._mirror_throttle_enabled = config.get("mirror_throttle", True)
            if self._mirror_throttle_enabled is None:
                self._mirror_throttle_enabled = True
            self._cd2_link_enabled = config.get("cd2_link_enabled", True)
            if self._cd2_link_enabled is None:
                self._cd2_link_enabled = True
            try:
                self._cd2_gate_wait = max(1, int(float(config.get("cd2_gate_wait") or 10)))
            except Exception:
                self._cd2_gate_wait = 10
            try:
                self._cd2_gate_poll = max(1, int(float(config.get("cd2_gate_poll") or 5)))
            except Exception:
                self._cd2_gate_poll = 5
            self._main_source = config.get("main_source") or ""
            self._actor_source = config.get("actor_source") or ""
            self._music_artist_source = config.get("music_artist_source") or "DoubanMusic"
            self._music_name_source = config.get("music_name_source") or ""
            self._music_avatar_source = config.get("music_avatar_source") or ""
            self._emby_refresh = config.get("emby_refresh") or False
            self._emby_server = config.get("emby_server") or ""
            self._emby_host = (config.get("emby_host") or "").rstrip("/")
            self._emby_apikey = config.get("emby_apikey") or ""
            self._actor_enhance_enabled = config.get("actor_enhance_enabled") or False
            if self._emby_server:
                host, apikey = self.__resolve_emby_server(self._emby_server)
                if host:
                    self._emby_host = host
                if apikey:
                    self._emby_apikey = apikey
            self._clearcache = config.get("clearcache") or False
            self._mediaservers = config.get("mediaservers") or []
            self._num = config.get("num")
            self._cron = config.get("cron")
            self._name_source = config.get("name_source") or "Douban"
            self._avatar_source = config.get("avatar_source") or "themoviedb"
            self._overview_source = config.get("overview_source") or "tmdb"
        self.stop_service()
        if self._clearcache:
            logger.info("媒体库刮削增强：演职人员缓存清除")
            self._cache.clear(self._region)
            self._clearcache = False
        if self._actor_enhance_enabled:
            self._start_hook_consumer()
        if self._onlyonce:
            logger.info(f"媒体库刮削增强：立即运行一次 {self._MODE_NAMES.get(self._run_mode, self._run_mode)} 刮削")
            if self._run_mode == "actor":
                _job_func, _job_args = self.__run_actor_chain, []
            elif self._run_mode == "cd2fix":
                _job_func, _job_args = self.__cd2_fix_run, []
            elif self._run_mode == "posterfix":
                _job_func, _job_args = self.__poster_fix_run, []
            elif self._run_mode == "namerepair":
                _job_func, _job_args = self.__name_repair_run, []
            else:
                _job_func, _job_args = self.__scrape_wrapper, [self._run_mode]
            self._onlyonce = False
            self.__save_config()
            def _once_runner(fn= _job_func, args=_job_args, mname=self._MODE_NAMES.get(self._run_mode, self._run_mode)):
                try:
                    logger.info(f"媒体库刮削增强：一次性任务线程启动 {mname}")
                    fn(*args)
                    logger.info(f"媒体库刮削增强：一次性任务线程结束 {mname}")
                except Exception as err:
                    logger.error(f"媒体库刮削增强：一次性任务线程异常 {mname} -> {err}")
            _t = threading.Thread(target=_once_runner,
                                  name=f"LSE-once-{self._run_mode}", daemon=True)
            _t.start()
            if not hasattr(self, "_once_threads"):
                self._once_threads = []
            self._once_threads.append(_t)
    def __run_actor_chain(self):
        """演员增强本地链：串名修复 → 演员增强。"""
        try:
            logger.info("=== 演员增强链：先跑串名修复（清理损坏实体）===")
            self.__name_repair_run(chained=True)
        except Exception as err0:
            logger.error(f"串名修复异常（不阻断演员增强）：{err0}")
        if self._event.is_set():
            return
        try:
            self._actor_enhance_run()
        except Exception as err1:
            logger.error(f"演员增强异常：{err1}")
        # 闭环对账：串名修复清空过、但重建后仍为空的条目，用清空前的备份回滚，杜绝中断丢演员
        self.__restore_empty_cast_from_backup()
        # 闭环自查：全库审计空演员条目，资料库有演员的直接补回，不依赖外部脚本盯
        self.__audit_emby_cast()
        logger.info("=== 演员增强链完成（纯本地 Emby 操作，上传由 mirror 独立负责）===")
    def __audit_emby_cast(self):
        """演员闭环自查入口：审计所有已连接的 Emby。"""
        try:
            services = self.service_infos() or {}
            for name, svc in services.items():
                if (svc.type or "").lower() != "emby":
                    continue
                self.__audit_emby_cast_for(svc)
        except Exception as err:
            logger.warn(f"演员闭环自查异常：{err}")
    def __audit_emby_cast_for(self, svc: ServiceInfo):
        """分页审计条目，演员为空但资料库 NFO 有演员的直接补回；补回后接着做完整增强（中文名/头像/简介/角色）。"""
        audited, fixed = 0, 0
        fixed_items: List[dict] = []
        start, page_size, max_total = 0, 1000, 200000
        while start < max_total:
            if self._event.is_set():
                return
            res = self.__emby_api(
                svc,
                f"[HOST]/emby/Users/[USER]/Items?Limit={page_size}&StartIndex={start}"
                "&IncludeItemTypes=Movie,Series,Episode&Fields=Path&Recursive=true")
            if not (res and res.status_code == 200):
                logger.warn(f"演员闭环自查：分页取条目失败（第 {start} 条起）")
                break
            items = res.json().get("Items") or []
            if not items:
                break
            for it in items:
                if it.get("People"):
                    continue
                nfo = self.__nfo_for_item(it.get("Path"))
                if not nfo:
                    continue
                audited += 1
                peoples = self.__nfo_peoples(nfo)
                if not peoples:
                    continue
                try:
                    info = self._get_item_info(svc, it.get("Id"))
                    if info and self._write_people(
                            svc, info, peoples,
                            str(it.get("Name") or "?"), "演员闭环自查"):
                        fixed += 1
                        fixed_items.append(it)
                except Exception as err:
                    logger.debug(f"演员闭环自查写回失败：{it.get('Name')} -> {err}")
            start += page_size
        logger.info(f"演员闭环自查 {svc.name}：空演员条目 {audited} 个，从资料库补回 {fixed} 个")
        # 闭环不残缺：补回名字的条目必须接着走完整增强（中文名/头像/简介/角色/锁定），不只补名字
        for it in fixed_items:
            if self._event.is_set():
                logger.info("演员闭环自查：收到停止信号，剩余条目的完整增强留待下一轮")
                return
            _done = threading.Event()
            _box = {}
            def _enhance_one(m=it, s=svc):
                try:
                    self._handle_media(s, m)
                except Exception as err:
                    _box["err"] = err
                finally:
                    _done.set()
            _t = threading.Thread(target=_enhance_one, daemon=True,
                                  name=f"LSE-audit-enh-{str(it.get('Name') or '')[:20]}")
            _t.start()
            if not _done.wait(180):
                logger.error(f"<{it.get('Name')}> 自查补回后完整增强超时(180s)，跳过继续")
            elif "err" in _box:
                logger.error(f"<{it.get('Name')}> 自查补回后完整增强异常：{_box['err']}")
            else:
                logger.info(f"<{it.get('Name')}> 自查补回后已完成完整增强（中文名/头像/简介）")
    def __nfo_for_item(self, item_path) -> Optional[Path]:
        """按媒体条目路径定位对应 NFO：文件同名 .nfo，目录用 tvshow/movie.nfo。"""
        try:
            p = Path(str(item_path or ""))
        except Exception:
            return None
        if not p or not str(p):
            return None
        if p.is_dir():
            for cand in ("tvshow.nfo", "movie.nfo"):
                c = p / cand
                if c.exists():
                    return c
            return None
        nfo = p.with_suffix(".nfo")
        if nfo.exists():
            return nfo
        nfo = p.parent / "movie.nfo"
        return nfo if nfo.exists() else None
    def __frame_image_list(self) -> Dict[str, float]:
        """抽帧图登记表：文件相对路径 -> 抽帧时图片修改时间，存插件缓存不落文件。"""
        try:
            return self._cache_get("frame_filled_images", {}) or {}
        except Exception:
            return {}
    def __frame_image_mark(self, parent: Path, stem: str):
        """记录抽帧补图；真图后来覆盖时（文件时间变化）自动失效。"""
        try:
            img = next((p for ext in (".jpg", ".jpeg", ".png", ".webp")
                        if (p := parent / (stem + ext)).exists()), None)
            if not img:
                return
            data = self.__frame_image_list()
            data[str(img)] = img.stat().st_mtime
            self._cache.set("frame_filled_images", data, None, self._region)
        except Exception as err:
            logger.debug(f"抽帧图登记失败：{stem} -> {err}")
    def __frame_image_pending(self, img: Path) -> bool:
        """图片是否仍是抽帧图（未完结剧集后续补了真图时为否）。"""
        try:
            data = self.__frame_image_list()
            key = str(img)
            if key not in data:
                return False
            marked_mtime = float(data[key])
            if abs(img.stat().st_mtime - marked_mtime) > 1:
                data.pop(key, None)
                self._cache.set("frame_filled_images", data, None, self._region)
                return False
            return True
        except Exception:
            return False
    @staticmethod
    def __nfo_peoples(nfo_path: Path) -> List[dict]:
        """解析 NFO 演员块为 Emby 演员列表（含角色），供闭环自查补回。"""
        try:
            text = nfo_path.read_text(encoding="utf-8", errors="ignore")
        except Exception:
            return []
        out: List[dict] = []
        for block in re.findall(r"<actor\b[^>]*>(.*?)</actor>", text, re.S | re.I):
            m = re.search(r"<name[^>]*>(.*?)</name>", block, re.S | re.I)
            if not m:
                continue
            name = re.sub(r"<[^>]+>", "", m.group(1)).strip()
            if not name:
                continue
            r = re.search(r"<role[^>]*>(.*?)</role>", block, re.S | re.I)
            role = re.sub(r"<[^>]+>", "", r.group(1)).strip() if r else ""
            out.append({"Name": name, "Type": "Actor", "Role": role})
        return out
    def __restore_empty_cast_from_backup(self):
        """重建后对账：被串名修复清空却没重建成功（仍为空）的条目，用备份恢复演员。"""
        try:
            services = self.service_infos() or {}
            for name, svc in services.items():
                if (svc.type or "").lower() != "emby":
                    continue
                key = f"namerepair_backup:{name}"
                backup = self._cache_get(key, {}) or {}
                if not backup:
                    continue
                restored = 0
                for iid, people in list(backup.items()):
                    if not people:
                        continue
                    res = self.__emby_api(svc,
                        f"[HOST]/emby/Users/[USER]/Items/{iid}?Fields=People")
                    if not res or res.status_code != 200:
                        continue
                    cur = res.json().get("People") or []
                    if cur:
                        # 已重建成功：从备份移除，无需再回滚
                        backup.pop(iid, None)
                        continue
                    info = res.json()
                    info["People"] = people
                    upd = self.__emby_api(svc, f"[HOST]/emby/Items/{iid}",
                                          method="post", data=json.dumps(info))
                    if upd and upd.status_code in (200, 204):
                        restored += 1
                        backup.pop(iid, None)
                self._cache.set(key, backup, None, self._region)
                logger.info(f"闭环对账 {name}：待回滚 {len(backup)} 条，本轮回滚空演员 {restored} 条")
        except Exception as err:
            logger.warn(f"闭环对账异常：{err}")
    def __save_config(self):
        self.update_config({
            "onlyonce": False,
            "run_mode": self._run_mode,
            "enabled": self._enabled,
            "cron_incr": self._cron_incr,
            "cron_verify": self._cron_verify,
            "scraper_paths": [x for x in str(self._scraper_paths or "").split("\n") if x],
            "exclude_paths": [x for x in str(self._exclude_paths or "").split("\n") if x],
            "scraper_storage": self._scraper_storage,
            "mirror_enabled": self._mirror_enabled,
            "mirror_storage": self._mirror_storage,
            "mirror_src_storage": self._mirror_src_storage,
            "mirror_root_local": self._mirror_root_local,
            "mirror_root_remote": self._mirror_root_remote,
            "mirror_roots_local": self._mirror_roots_local or [],
            "mirror_roots_remote": self._mirror_roots_remote or [],
            "mirror_force": self._mirror_force,
            "mirror_paths": self._mirror_paths or [],
            "cron_mirror": self._cron_mirror,
            "mirror_delay": self._mirror_delay,
            "mirror_batch": self._mirror_batch,
            "mirror_rest": self._mirror_rest,
            "mirror_cooldown": self._mirror_cooldown,
            "mirror_max_files": self._mirror_max_files,
            "mirror_throttle": self._mirror_throttle_enabled,
            "cd2_link_enabled": self._cd2_link_enabled,
            "main_source": self._main_source,
            "actor_source": self._actor_source,
            "music_artist_source": self._music_artist_source,
            "music_name_source": self._music_name_source,
            "music_avatar_source": self._music_avatar_source,
            "emby_refresh": self._emby_refresh,
            "emby_server": self._emby_server,
            "emby_host": self._emby_host,
            "emby_apikey": self._emby_apikey,
            "actor_enhance_enabled": self._actor_enhance_enabled,
            "clearcache": False,
            "mediaservers": self._mediaservers,
            "num": self._num,
            "cron": self._cron,
            "name_source": self._name_source,
            "avatar_source": self._avatar_source,
        })
    def _actor_enhance_run(self, full_library: Optional[bool] = None,
                           chained: bool = False) -> None:
        """演职人员增强：扫描媒体服务器最近 N 天的入库条目处理。"""
        if not chained and not self.__try_enter_mode("actor"):
            return
        _orig_num = self._num
        try:
            if full_library is None:
                full_library = getattr(self, "_run_mode", "") == "actor"
            _orig_full_flag = getattr(self, "_actor_full", False)
            self._actor_full = full_library
            if full_library:
                self._num = 36500
                logger.info("演员增强：全库模式，时间窗临时放大到 36500 天")
            services = self.service_infos() or {}
            try:
                if not services:
                    logger.warning("演员增强：未获取到已连接的媒体服务器，跳过")
                    return
                for name, service in services.items():
                    logger.info(f"开始获取媒体服务器 {name} 最近 {self._num} 天的媒体数据")
                    medias = self._get_latest_medias(service)
                    if not medias:
                        for _rt in range(3):
                            logger.warn(
                                f"演员增强：媒体数据取到 0 条，疑似媒体服务器忙，60 秒后重试（第{_rt + 1}次）")
                            time.sleep(60)
                            medias = self._get_latest_medias(service)
                            if medias:
                                break
                    if not medias:
                        logger.warn("演员增强：多次重试仍取到 0 条，本轮终止（不当作已完成）")
                        continue
                    logger.info(f"获取媒体服务器 {name} 最近 {self._num} 天的媒体数据共 {len(medias)} 条")
                    for media in medias:
                        _done = threading.Event()
                        _box = {}
                        def _run_one(m=media):
                            try:
                                self._handle_media(service, m)
                            except Exception as err:
                                _box["err"] = err
                                _box["tb"] = traceback.format_exc()
                            finally:
                                _done.set()
                        _t = threading.Thread(target=_run_one, daemon=True,
                                              name=f"LSE-actor-one-{media.get('Name', '')[:20]}")
                        _t.start()
                        if not _done.wait(180):
                            logger.error(
                                f"<{media.get('Name')}> 演职人员增强单条超时(180s)，"
                                f"跳过继续（疑似网络卡死，条目保留待下次）"
                            )
                        elif "err" in _box:
                            logger.error(
                                f"<{media.get('Name')}> 演职人员增强单条异常，跳过继续：{_box['err']}\n"
                                f"{_box.get('tb', '')}"
                            )
                    logger.info(f"媒体服务器 {name} 演职人员增强完成")
                    # 先恢复（有头像的龙套重新显示）再隐藏（仍无头像的剔除并标记）
                    self._restore_hidden_extras(service)
                    self._hide_no_avatar_extras(service)
                self.__notify(
                    "演职人员增强完成",
                    f"媒体服务器：{'、'.join(services.keys()) if services else '无'}",
                )
            finally:
                self._num = _orig_num
                self._actor_full = _orig_full_flag
        finally:
            if not chained:
                self.__leave_mode("actor")
    def _hide_no_avatar_extras(self, mediaserver: ServiceInfo) -> None:
        """几处都找不到头像的龙套：从 Emby 条目演职人员中剔除，并同步清理本地 NFO。
        只要没有头像就隐藏，不管有无编号；已处理条目走缓存，避免每轮重复请求。"""
        try:
            names = set()
            start, total = 0, 1
            while start < total and start < 30000:
                res = self.__emby_api(mediaserver,
                    "[HOST]/emby/Persons?Recursive=true&Fields=ProviderIds,ImageTags"
                    f"&StartIndex={start}&Limit=2000&EnableTotalRecordCount=true")
                if not res or res.status_code != 200:
                    logger.warn("隐藏龙套：获取人物实体失败，本轮跳过")
                    return
                j = res.json() or {}
                total = j.get("TotalRecordCount") or 0
                for p in (j.get("Items") or []):
                    if (p.get("ImageTags") or {}).get("Primary"):
                        continue
                    nm = (p.get("Name") or "").strip()
                    if nm:
                        names.add(nm)
                start += 2000
            if not names:
                logger.info("隐藏龙套：无无头像且无编号的人物，跳过")
                return
            done_key = f"hide_extras_done:{mediaserver.name}"
            done_ids = set(self._cache_get(done_key) or [])
            items, itotal, istart = [], 1, 0
            while istart < itotal and istart < 40000:
                res = self.__emby_api(mediaserver,
                    "[HOST]/emby/Items?IncludeItemTypes=Movie,Series&Fields=People,Path"
                    f"&StartIndex={istart}&Limit=1000&EnableTotalRecordCount=true")
                if not res or res.status_code != 200:
                    logger.warn("隐藏龙套：获取条目列表失败，本轮跳过")
                    return
                j = res.json() or {}
                itotal = j.get("TotalRecordCount") or 0
                items.extend(j.get("Items") or [])
                istart += 1000
            updated = 0
            for it in items:
                iid = str(it.get("Id"))
                people = it.get("People") or []
                keep = [p for p in people if (p.get("Name") or "") not in names]
                if len(keep) == len(people) or iid in done_ids:
                    continue
                it["People"] = keep
                res = self.__emby_api(mediaserver, f"[HOST]/emby/Items/{iid}",
                                      method="post", data=json.dumps(it))
                if res and res.status_code < 300:
                    updated += 1
                    done_ids.add(iid)
                    removed_people = [p for p in people
                                      if (p.get("Name") or "") in names]
                    # 隐藏必须打标记：之后资料库给这些人补了头像要自动恢复显示
                    self.__record_hidden_extras(mediaserver, it, removed_people)
                    self._strip_nfo_extras(
                        it.get("Path") or "",
                        {p.get("Name") for p in removed_people if p.get("Name")},
                    )
                else:
                    logger.warn(f"隐藏龙套：条目更新失败 {it.get('Name')}")
            self._cache.set(done_key, sorted(done_ids), None, self._region)
            logger.info(f"隐藏龙套：名单 {len(names)} 人，本轮剔除条目 {updated} 个")
        except Exception as err:
            logger.warn(f"隐藏龙套异常：{err}")
    def __hidden_extras_key(self, mediaserver: ServiceInfo) -> str:
        return f"hidden_extras:{mediaserver.name}"
    def __record_hidden_extras(self, mediaserver: ServiceInfo, item: dict,
                               removed: List[dict]) -> None:
        """隐藏龙套必须打标记：记下人名/角色/被移除的条目，之后有头像了自动恢复。"""
        try:
            key = self.__hidden_extras_key(mediaserver)
            hidden = self._cache_get(key) or {}
            for p in removed:
                nm = (p.get("Name") or "").strip()
                if not nm:
                    continue
                rec = hidden.setdefault(nm, {"role": "", "items": {}})
                if not rec.get("role") and p.get("Role"):
                    rec["role"] = str(p.get("Role"))
                rec["items"][str(item.get("Id"))] = str(item.get("Name") or "")
            self._cache.set(key, hidden, None, self._region)
        except Exception as err:
            logger.debug(f"隐藏龙套标记失败：{err}")
    def _restore_hidden_extras(self, mediaserver: ServiceInfo) -> None:
        """被隐藏的龙套后来有头像了（资料库补图）：自动恢复显示，并同步 NFO。"""
        try:
            key = self.__hidden_extras_key(mediaserver)
            hidden = self._cache_get(key) or {}
            if not hidden:
                return
            restored, still_hidden = 0, {}
            for nm, rec in hidden.items():
                try:
                    import urllib.parse as _up
                    res = self.__emby_api(
                        mediaserver,
                        f"[HOST]/emby/Persons/{_up.quote(nm)}"
                        "?Fields=ImageTags,ProviderIds")
                    info = res.json() if (res and res.status_code == 200) else None
                    if not info or not ((info.get("ImageTags") or {}).get("Primary")):
                        still_hidden[nm] = rec
                        continue
                    role = rec.get("role") or ""
                    for iid in (rec.get("items") or {}):
                        it_res = self.__emby_api(
                            mediaserver,
                            f"[HOST]/emby/Users/[USER]/Items/{iid}")
                        it = it_res.json() if (it_res and it_res.status_code == 200) else None
                        if not it:
                            continue
                        people = it.get("People") or []
                        if any((p.get("Name") or "") == nm for p in people):
                            continue
                        entry = {"Name": nm, "Type": "Actor"}
                        if role:
                            entry["Role"] = role
                        people.append(entry)
                        it["People"] = people
                        ok = self.__emby_api(
                            mediaserver, f"[HOST]/emby/Items/{iid}",
                            method="post", data=json.dumps(it))
                        if ok and ok.status_code < 300:
                            restored += 1
                            self._write_nfo_actors(mediaserver, it, people,
                                                   str(it.get("Name") or nm))
                except Exception as err:
                    logger.debug(f"恢复龙套 {nm} 异常：{err}")
                    still_hidden[nm] = rec
            self._cache.set(key, still_hidden, None, self._region)
            if restored:
                logger.info(f"龙套恢复：{restored} 个条目重新显示了已有头像的演员")
        except Exception as err:
            logger.warn(f"恢复龙套异常：{err}")
    def _strip_nfo_extras(self, media_path: str, names: set) -> None:
        """从本地 NFO 中移除指定姓名的演员节点。"""
        if not media_path or not names:
            return
        try:
            import xml.etree.ElementTree as ET
            p = Path(media_path)
            if p.suffix.lower() in (".strm", ".mkv", ".mp4", ".avi", ".ts",
                                    ".wmv", ".flv", ".m2ts"):
                candidates = [p.with_suffix(".nfo"), p.parent / "movie.nfo"]
            else:
                candidates = [p / "tvshow.nfo", p / "movie.nfo"]
            for nf in candidates:
                if not nf.is_file():
                    continue
                tree = ET.parse(nf)
                root = tree.getroot()
                changed = False
                for parent in root.iter():
                    for actor in list(parent):
                        if actor.tag == "actor" and \
                                (actor.findtext("name") or "").strip() in names:
                            parent.remove(actor)
                            changed = True
                if changed:
                    tree.write(nf, encoding="utf-8", xml_declaration=True)
        except Exception as err:
            logger.debug(f"隐藏龙套 NFO 清理失败：{media_path} -> {err}")
    def get_state(self) -> bool:
        """返回定时刮削服务的启用状态。"""
        return self._enabled
    @staticmethod
    def get_command() -> List[Dict[str, Any]]:
        """本插件不提供消息命令。"""
        pass
    @staticmethod
    def __available_source_values() -> List[str]:
        """读取本机 MP 实际安装的元数据识别模块，只列出可用的数据源。"""
        available = []
        for enum_name, module_name in _METADATA_SOURCES.items():
            try:
                if importlib.util.find_spec(f"app.modules.{module_name}"):
                    available.append(enum_name)
            except Exception:
                continue
        return available
    @classmethod
    def __source_options(cls, with_auto: bool = True, with_none: bool = False) -> List[Dict[str, str]]:
        items = []
        if with_auto:
            items.append({"title": "自动（跟随MP系统设置）", "value": ""})
        if with_none:
            items.append({"title": "不合并（保留主源演员）", "value": ""})
        for enum_name in cls.__available_source_values():
            items.append({"title": _SOURCE_TITLES.get(enum_name, enum_name), "value": enum_name})
        return items
    @staticmethod
    def __source_enum(enum_name: str) -> Optional[MediaSource]:
        try:
            return MediaSource[enum_name]
        except KeyError:
            return None
    def get_api(self) -> List[Dict[str, Any]]:
        return [
            {
                "path": "/storages",
                "endpoint": self.api_storages,
                "methods": ["GET"],
                "auth": "bear",
                "summary": "列出MP已注册的存储实例",
            },
            {
                "path": "/list_dir",
                "endpoint": self.api_list_dir,
                "methods": ["GET"],
                "auth": "bear",
                "summary": "浏览存储目录（任意存储实例）",
            },
            {
                "path": "/clear_failed_dirs",
                "endpoint": self.api_clear_failed_dirs,
                "methods": ["POST"],
                "auth": "bear",
                "summary": "清除可放行的验收失败登记（误判/无演职数据/头像缺失）",
            },
            {
                "path": "/restore_marks",
                "endpoint": self.api_restore_marks,
                "methods": ["POST"],
                "auth": "bear",
                "summary": "从插件日志恢复验收失败标记（更新重启清缓存后用）",
            },
        ]
    def api_storages(self, *args, **kwargs):
        try:
            storages = self.__list_storages()
        except Exception as err:
            logger.warn(f"读取存储列表失败：{err}")
            storages = [{"id": "local", "name": "本地"}]
        return {"code": 0, "msg": "ok", "data": storages}
    # 清除规则：原因含这些关键词的登记可放行
    _CLEAR_RULES = ("重建后仍多出", "资料库无本集演职员数据", "主演头像缺失")
    # 保留规则：真问题不随批量清除放行
    _KEEP_RULES = ("中文姓名未通过", "中文名未通过", "无演职人员名单",
                   "名单与资料库不一致且无权威数据")
    def api_clear_failed_dirs(self, *args, **kwargs):
        """在运行中进程内清除可放行的验收失败登记，让回传闸门放行这些目录。"""
        try:
            failed = self.__acceptance_failed_map()
            total = len(failed)
            cleared = 0
            for d, r in list(failed.items()):
                r = str(r)
                if any(k in r for k in self._CLEAR_RULES) and not any(k in r for k in self._KEEP_RULES):
                    failed.pop(d, None)
                    cleared += 1
            if cleared:
                self.__marks_write(failed)
            logger.info(f"接口清除验收登记：放行 {cleared} 个目录，保留 {len(failed)} 个（清前共 {total} 个）")
            return {"code": 0, "msg": "ok", "data": {"cleared": cleared, "kept": len(failed), "total": total}}
        except Exception as err:
            logger.error(f"清除验收登记失败：{err}")
            return {"code": 1, "msg": str(err)}
    def api_restore_marks(self, *args, **kwargs):
        """从插件日志重建验收失败标记。

        容器重启/更新会清空内存登记，导致被标记目录再也得不到重新检测；
        日志里每条「闭环验收不合格」都带目录与原因，按目录去重恢复登记，
        让后续增量强制重新检测这些目录（合格自动解除）。
        """
        try:
            import glob as _glob
            logs = sorted(_glob.glob("/config/logs/plugins/libraryscraperenhance.log*"))
            restored = {}
            scanned = 0
            for lp in logs:
                try:
                    with open(lp, encoding="utf-8", errors="replace") as fh:
                        for line in fh:
                            if "闭环验收不合格" not in line:
                                continue
                            m_t = re.match(r"【\w+】(2026-\d\d-\d\d \d\d:\d\d:\d\d)", line)
                            if not m_t or m_t.group(1) < "2026-12-21 18:13:00":
                                continue
                            m = re.search(r"闭环验收不合格：(.+?)（(?:该目录暂不回传|已登记待重检)：(.+)）\s*$", line)
                            if not m:
                                continue
                            reason, media_dir = m.group(1).strip(), m.group(2).strip()
                            scanned += 1
                            restored[media_dir] = reason
                except Exception:
                    continue
            failed = self.__acceptance_failed_map()
            added = 0
            for d, r in restored.items():
                if d not in failed:
                    added += 1
                failed[d] = r
            if restored:
                self.__marks_write(failed)
            logger.info(f"接口恢复验收标记：日志不合格 {scanned} 条，按目录去重 {len(restored)} 个，新增 {added} 个")
            return {"code": 0, "msg": "ok",
                    "data": {"log_rows": scanned, "dirs": len(restored), "added": added, "total": len(failed)}}
        except Exception as err:
            logger.error(f"恢复验收标记失败：{err}")
            return {"code": 1, "msg": str(err)}
    @staticmethod
    def __list_storages() -> List[Dict[str, Any]]:
        """读取MP设置-存储里已注册的存储实例（本地/115网盘/CloudDrive储存…）。"""
        result = [{"id": "local", "name": "本地"}]
        try:
            from app.application.storage import StorageHelper
            for conf in (StorageHelper.get_storagies() or []):
                sid = getattr(conf, "id", None) or (conf.get("id") if isinstance(conf, dict) else None)
                name = getattr(conf, "name", None) or (conf.get("name") if isinstance(conf, dict) else None)
                if sid and sid != "local":
                    result.append({"id": str(sid), "name": str(name or sid)})
        except Exception as err:
            logger.warn(f"StorageHelper 读取存储失败，尝试系统配置：{err}")
            try:
                confs = SystemConfigOper().get("Storages") or []
                for conf in confs:
                    if isinstance(conf, dict) and conf.get("id"):
                        result.append({"id": str(conf["id"]), "name": str(conf.get("name") or conf["id"])})
            except Exception as err2:
                logger.warn(f"系统配置读取存储失败：{err2}")
        return result
    def api_list_dir(self, storage: str = "local", path: str = "/", *args, **kwargs):
        """浏览任意存储实例的目录（本地直接遍历，云端走MP存储链）。"""
        try:
            path = path or "/"
            if storage == "local":
                p = Path(path)
                if not p.exists():
                    return {"code": 1, "msg": "目录不存在", "data": []}
                dirs = []
                for child in sorted(p.iterdir(), key=lambda x: x.name):
                    if child.is_dir() and not child.name.startswith(".") \
                            and not child.name.lower().endswith(".trickplay"):
                        dirs.append({"name": child.name, "path": str(child)})
                return {"code": 0, "msg": "ok", "data": dirs}
            name = path.rstrip("/").split("/")[-1] or path
            item = schemas.FileItem(
                storage=storage, type="dir", path=path, name=name,
                basename=name, modify_time=0,
            )
            items = StorageChain().list_files(item) or []
            dirs = []
            for f in items:
                ftype = getattr(f, "type", None)
                fpath = getattr(f, "path", None)
                if not fpath or (ftype and ftype != "dir"):
                    continue
                fname = getattr(f, "name", None) or fpath.rstrip("/").split("/")[-1]
                if fname.startswith("."):
                    continue
                dirs.append({"name": fname, "path": fpath})
            return {"code": 0, "msg": "ok", "data": dirs}
        except Exception as err:
            logger.warn(f"浏览目录失败 {storage}:{path} -> {err}")
            return {"code": 1, "msg": str(err), "data": []}
    _MIRROR_EXTS = (".nfo", ".jpg", ".jpeg", ".png", ".webp")
    _UUID_NAME_RE = re.compile(
        r"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-"
        r"[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$"
    )
    _EPISODE_TITLE_PATTERN = re.compile(r"^\s*(第\s*\d+\s*[集话話]|[Ee][Pp]?\d+)\s*$")
    _ROLE_PERSON_TYPES = ("Actor", "GuestStar")
    _ZH_NUMBER_MAP = {
        "零": "0", "一": "1", "二": "2", "两": "2", "三": "3", "四": "4",
        "五": "5", "六": "6", "七": "7", "八": "8", "九": "9", "十": "10",
    }
    @classmethod
    def __is_mirror_file(cls, path: Path) -> bool:
        """判断该文件是否属于回传范围（仅 NFO / 图片，不含 mediainfo.json）。"""
        if path.suffix.lower() not in cls._MIRROR_EXTS:
            return False
        if cls._UUID_NAME_RE.match(path.stem):
            logger.warn(f"回传：跳过异常 UUID 命名文件（禁止污染网盘）：{path.name}")
            return False
        try:
            if path.stat().st_size == 0:
                logger.warn(f"回传：跳过 0 字节空文件：{path.name}")
                return False
        except OSError:
            return False
        return True
    def __reset_mirror_state(self):
        """重置网盘回传的运行时流控状态。"""
        self._mirror_until = 0.0
        self._mirror_fail_streak = 0
        self._mirror_cooldowns = 0
        self._mirror_abort = False
    def __mirror_ready(self) -> bool:
        """回传所需配置是否齐备。"""
        if not self._mirror_enabled or not self._mirror_storage:
            return False
        if not self._mirror_roots_local or not self._mirror_roots_remote:
            logger.warn("回传已启用但未配置源根/目标根目录，跳过回传")
            return False
        return True
    def __cd2_get_client(self):
        """拿一个已认证的 CloudDrive2 gRPC 客户端。"""
        if getattr(self, "_cd2_client", None) is not None:
            return self._cd2_client
        try:
            creds = self.__cd2_creds_from_runtime()
            if not creds:
                logger.debug("CloudDrive2联动：未取到 CloudDriveDisk 凭据，跳过联动")
                return None
            host, port, user, pwd = creds
            from clouddrive2_client import CloudDriveClient
            cli = CloudDriveClient(
                address=f"{host}:{port}",
                options=[
                    ("grpc.keepalive_time_ms", 30000),
                    ("grpc.keepalive_timeout_ms", 10000),
                ],
            )
            if not cli.authenticate(user, pwd):
                logger.warn("CloudDrive2联动：认证失败，跳过联动")
                try:
                    cli.close()
                except Exception:
                    pass
                return None
            self._cd2_client = cli
            logger.info("CloudDrive2联动：已连接 CloudDrive2 上传队列")
            return cli
        except Exception as e:
            logger.debug(f"CloudDrive2联动：初始化失败 {e}")
            return None
    def __cd2_creds_from_runtime(self):
        """从 MP 运行时拿 CloudDriveDisk 插件的明文凭据。"""
        try:
            from app.runtime.extensions.plugin.manager import PluginManager
            pm = PluginManager()
            store = getattr(pm, "_plugin_instance_store", None)
            insts = store() if callable(store) else store
            if isinstance(insts, dict):
                for k, v in insts.items():
                    if "clouddrive" not in str(k).lower():
                        continue
                    obj = getattr(v, "instance", None) or v
                    host = getattr(obj, "_host", None)
                    port = getattr(obj, "_port", None)
                    user = getattr(obj, "_username", None)
                    pwd = getattr(obj, "_password", None)
                    if user and pwd:
                        return (str(host or "localhost").strip(),
                                str(port or "19798").strip(),
                                str(user).strip(), pwd)
        except Exception as e:
            logger.debug(f"CloudDrive2联动：运行时注册表取凭据失败 {e}")
        try:
            import os
            import urllib.request
            key = os.environ.get("API_TOKEN", "") or ""
            if key:
                req = urllib.request.Request(
                    "http://127.0.0.1:3005/api/v1/plugin/CloudDriveDisk",
                    headers={"X-API-KEY": key},
                )
                data = json.load(urllib.request.urlopen(req, timeout=5))["data"]
                if data.get("username") and data.get("password"):
                    logger.info("CloudDrive2联动：已从 MP 配置读取 CloudDriveDisk 凭据")
                    return (str(data.get("host") or "localhost").strip(),
                            str(data.get("port") or "19798").strip(),
                            str(data["username"]).strip(), data["password"])
        except Exception as e:
            logger.debug(f"CloudDrive2联动：配置API取凭据失败 {e}")
        return None
    def __cd2_failed_items(self):
        """列出 CloudDrive2 上传队列里的失败项。"""
        cli = self.__cd2_get_client()
        if cli is None:
            return []
        try:
            terminal, finish = cli.upload_terminal_enums()
            resp = cli.get_upload_file_list(get_all=True)
            ufs = getattr(resp, "uploadFiles", None) or []
            out = []
            for uf in ufs:
                enum = getattr(uf, "statusEnum", None)
                status = str(getattr(uf, "status", "") or "")
                dest = str(getattr(uf, "destPath", "") or "")
                key = str(getattr(uf, "key", "") or "")
                if not key:
                    continue
                is_fail = False
                if terminal:
                    is_fail = enum in terminal and (finish is None or enum != finish)
                if not is_fail:
                    low = status.lower()
                    is_fail = any(x in low for x in
                                  ("error", "fail", "cancel", "abort", "770004"))
                if is_fail:
                    out.append((key, dest, status))
            return out
        except Exception as e:
            logger.debug(f"CloudDrive2联动：查询失败项异常 {e}")
            return []
    def __cd2_clear_failed(self, dest_path: str = "") -> int:
        """清理 CloudDrive2 上传队列里的失败项。"""
        if not self._cd2_link_enabled:
            return 0
        cli = self.__cd2_get_client()
        if cli is None:
            return 0
        items = self.__cd2_failed_items()
        if not items:
            return 0
        keys = []
        for key, dest, _ in items:
            if dest_path:
                try:
                    from pathlib import Path as _P
                    if _P(dest).as_posix().rstrip("/") != \
                            _P(dest_path).as_posix().rstrip("/"):
                        continue
                except Exception:
                    if dest.rstrip("/") != dest_path.rstrip("/"):
                        continue
            keys.append(key)
        if not keys:
            return 0
        try:
            cli.cancel_upload_files(keys)
            logger.info(f"CloudDrive2联动：清理失败上传任务 {len(keys)} 个"
                        + (f"（{dest_path}）" if dest_path else ""))
            return len(keys)
        except Exception as e:
            logger.warn(f"CloudDrive2联动：清理失败任务出错 {e}")
            return 0
    def __cd2_reconcile(self, remote_file=None, limit_err=None):
        """上传失败后的联动：清理 CloudDrive2 队列里对应路径的失败残留项。"""
        if not self._cd2_link_enabled:
            return
        try:
            dest = str(remote_file) if remote_file is not None else ""
            self.__cd2_clear_failed(dest)
        except Exception as e:
            logger.debug(f"CloudDrive2联动：reconcile 异常 {e}")
    def __cd2_retransmit_jobs(self, jobs) -> None:
        """逐个直接重传失败文件（走已有 StorageChain + mirror 流控）。"""
        if not jobs:
            return
        self.__reset_mirror_state()
        self._mirror_is_net = bool(self._mirror_throttle_enabled) and \
            self.__mirror_target_is_net()
        chain = StorageChain()
        stat = {"sent": 0, "fail": 0, "skip": 0}
        for idx, (dest, src, _status) in enumerate(jobs, 1):
            if self._event.is_set() or self._mirror_abort:
                logger.info("CloudDrive2重传：已停止")
                break
            self.__mirror_throttle(idx)
            remote = Path(dest)
            dir_item = self.__net_call(
                chain.get_file_item, storage=self._mirror_storage,
                path=remote.parent, tag="CloudDrive2重传查目录")
            if not dir_item:
                logger.warn(f"CloudDrive2重传：目标目录不存在，跳过 {dest}")
                stat["skip"] += 1
                continue
            up = None
            try:
                up = self.__net_call(
                    chain.upload_file, fileitem=dir_item, path=src,
                    new_name=remote.name, tag="CloudDrive2重传")
            except Exception as e:
                logger.warn(f"CloudDrive2重传：异常 {dest} -> {e}")
                self.__mirror_note_fail(e)
            if up:
                stat["sent"] += 1
                self.__mirror_note_ok()
                logger.info(f"CloudDrive2重传：成功 {dest}")
            else:
                stat["fail"] += 1
                if not (getattr(self, "_mirror_last_err", "") and
                        self.__mirror_is_limit_err(self._mirror_last_err)):
                    self.__mirror_note_fail()
        logger.info(
            f"CloudDrive2重传：本轮完成 成功 {stat['sent']} / 失败 {stat['fail']} / 跳过 {stat['skip']}")
    def __cd2_reap_failed(self) -> int:
        """运行中轻量检测：扫一遍 CloudDrive2 上传队列，把失败项（如 115 770004 限流"""
        if not self._cd2_link_enabled:
            return 0
        items = self.__cd2_failed_items()
        if not items:
            return 0
        cli = self.__cd2_get_client()
        if cli is None:
            return 0
        keys = []
        pending = getattr(self, "_cd2_pending", None)
        if pending is None:
            pending = self._cd2_pending = []
        for key, dest, status in items:
            src = self.__cd2_local_source(dest)
            if src is None:
                continue
            keys.append(key)
            pending.append((dest, str(src), status))
            logger.warn(f"CloudDrive2联动检测：上传失败项已发现并清理 [{status}] {dest}")
            stat = getattr(self, "_mirror_stat", None)
            if isinstance(stat, dict):
                stat["fail"] = stat.get("fail", 0) + 1
            self.__mirror_note_fail(status or "CloudDrive2上传失败")
        if not keys:
            return 0
        try:
            cli.cancel_upload_files(keys)
            logger.info(
                f"CloudDrive2联动检测：已清理失败上传任务 {len(keys)} 个"
                f"（已记录路径，冷却后直接重传补齐）"
            )
        except Exception as e:
            logger.warn(f"CloudDrive2联动检测：清理失败任务出错 {e}")
            return 0
        return len(keys)
    def __cd2_gate(self) -> None:
        """CloudDrive2 上传门禁：队列里还有失败项（如 115 770004 限流 FatalError）就不上传。"""
        if not self._cd2_link_enabled:
            return
        foreign_warned = False
        pending = getattr(self, "_cd2_pending", None)
        if pending is None:
            pending = self._cd2_pending = []
        while not self._event.is_set() and not getattr(self, "_mirror_abort", False):
            items = self.__cd2_failed_items()
            if not items:
                if pending:
                    jobs = pending[:]
                    pending.clear()
                    logger.info(f"CloudDrive2联动门禁：直接重传补齐已记录失败文件 {len(jobs)} 个")
                    self.__cd2_retransmit_jobs(jobs)
                    continue
                return
            cli = self.__cd2_get_client()
            if cli is None:
                return
            keys = []
            jobs = []
            foreign = 0
            for key, dest, status in items:
                src = self.__cd2_local_source(dest)
                if src is None:
                    foreign += 1
                    continue
                keys.append(key)
                jobs.append((dest, str(src), status))
                logger.warn(f"CloudDrive2联动门禁：清理上传失败项 [{status}] {dest}")
            if foreign and not foreign_warned:
                logger.warn(
                    f"CloudDrive2联动门禁：队列另有 {foreign} 个非本插件范围的失败项，"
                    "不代清理，请自行在 CloudDrive2 界面处理"
                )
                foreign_warned = True
            if keys:
                stat = getattr(self, "_mirror_stat", None)
                if isinstance(stat, dict):
                    stat["fail"] = stat.get("fail", 0) + len(keys)
                try:
                    cli.cancel_upload_files(keys)
                except Exception as e:
                    logger.warn(f"CloudDrive2联动门禁：清理失败任务出错 {e}")
                    return
            if not keys and foreign:
                return
            wait = max(int(self._mirror_cooldown or 0), 120)
            logger.warn(
                f"CloudDrive2联动门禁：队列失败项未清零，冷却 {wait} 秒后直接重传补齐"
                "（CloudDrive2 没报错才继续上传，避免失败项堆积）"
            )
            self.__mirror_sleep(wait)
            if jobs:
                logger.info(f"CloudDrive2联动门禁：冷却结束，直接重传补齐 {len(jobs)} 个失败文件")
                self.__cd2_retransmit_jobs(jobs)
                jobs = []
    def __cd2_close(self):
        """停止时关闭 gRPC 客户端。"""
        cli = getattr(self, "_cd2_client", None)
        if cli is not None:
            try:
                cli.close()
            except Exception:
                pass
            self._cd2_client = None
    def __cd2_local_source(self, dest_path: str):
        """把 CloudDrive2 上传队列里的远端路径反推成本地源文件路径。"""
        if not dest_path or not self._mirror_roots_local:
            return None
        p = str(dest_path).replace("\\", "/")
        anchor = "媒体库/"
        idx = p.rfind(anchor)
        if idx < 0:
            anchor = "媒体库"
            idx = p.rfind(anchor)
        if idx < 0:
            return None
        rel = p[idx + len(anchor):].lstrip("/")
        if not rel:
            return None
        for _root in self._mirror_roots_local:
            local = Path(_root) / rel
            if local.exists():
                return local
        return None
    def __cd2_fix_run(self):
        """CloudDrive2 联动修复（run_mode=cd2fix，一次性）："""
        logger.info("=== CloudDrive2联动修复：开始扫描上传队列失败项 ===")
        if not self.__try_enter_mode("cd2fix"):
            return
        try:
            self.__cd2_fix_run_inner()
        finally:
            self.__leave_mode("cd2fix")
    def __cd2_fix_run_inner(self):
        try:
            self.__local_heal_from_mirror()
        except Exception as err:
            logger.debug(f"本地自愈异常：{err}")
        try:
            self.__uuid_sweep_remote()
        except Exception as err:
            logger.debug(f"随机名轮扫异常：{err}")
        cli = self.__cd2_get_client()
        if cli is None:
            logger.warn("CloudDrive2联动修复：无法连接 CloudDrive2，跳过")
            return
        try:
            items = self.__cd2_failed_items()
            logger.info(f"CloudDrive2联动修复：发现失败上传项 {len(items)} 个")
            if not items:
                logger.info("CloudDrive2联动修复：队列无失败项，无需处理")
                return
            jobs = []
            for key, dest, status in items:
                src = self.__cd2_local_source(dest)
                if src is None:
                    logger.warn(f"CloudDrive2联动修复：找不到本地源文件，跳过 {dest}")
                    continue
                jobs.append((key, dest, src, status))
            logger.info(f"CloudDrive2联动修复：其中 {len(jobs)} 个可重传（本地源存在）")
            if not jobs:
                return
            cleared = self.__cd2_clear_failed()
            logger.info(f"CloudDrive2联动修复：已清理失败任务 {cleared} 个")
            wait = max(int(self._mirror_cooldown or 0), 60)
            logger.info(f"CloudDrive2联动修复：冷却 {wait} 秒后开始重传")
            self.__mirror_sleep(wait)
            self.__reset_mirror_state()
            self.__cd2_retransmit_jobs([(d, str(s), st) for _k, d, s, st in jobs])
            logger.info("=== CloudDrive2联动修复：结束 ===")
        finally:
            self.__cd2_close()
    _MIRROR_NAME_BAN_RE = re.compile(
        r"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}"
        r"\.(jpg|jpeg|png|webp|nfo)$", re.I)
    @classmethod
    def __safe_mirror_name(cls, name: str) -> bool:
        """上传文件名黑名单：乱码 UUID 名 / 隐藏临时文件 / 残留影子文件一律不上传。"""
        low = (name or "").lower()
        if not low or low.startswith("."):
            return False
        if cls._MIRROR_NAME_BAN_RE.match(name):
            return False
        if low.endswith((".lse-new", ".lse-heal", ".tmp", ".partial", ".crdownload",
                         ".download", ".bak")) or ".tmp." in low:
            return False
        return True
    def __full_progress_file(self) -> Path:
        base = str(getattr(settings, "CONFIG_DIR", "") or "/config")
        return Path(base) / "plugins" / "libraryscraperenhance" / "full_progress.json"
    def __full_batch_start(self, mode: str) -> Optional[float]:
        if mode != "full":
            return None
        try:
            p = self.__full_progress_file()
            if p.exists():
                data = json.loads(p.read_text(encoding="utf-8") or "{}")
                if data.get("active") and data.get("batch_start"):
                    bs = float(data["batch_start"])
                    if time.time() - bs < 86400:
                        logger.info(f"全量断点续跑：沿用批次起始 {int(bs)}，跳过已完成目标")
                        return bs
                    logger.info("全量断点批次超过24小时，按新批次全量覆盖")
            st = time.time()
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps({"active": True, "batch_start": st, "done": []}), encoding="utf-8")
            logger.info(f"全量新批次：记录起始 {int(st)}")
            return st
        except Exception as err:
            logger.warn(f"全量断点状态读写失败：{err}")
            return None
    def __clear_full_progress(self):
        try:
            self.__full_progress_file().write_text(
                json.dumps({"active": False, "batch_start": 0, "done": []}), encoding="utf-8")
            logger.info("全量批次完成：清除断点状态")
        except Exception as err:
            logger.debug(f"清除全量断点状态失败：{err}")
    def __mirror_progress_file(self) -> Path:
        base = str(getattr(settings, "CONFIG_DIR", "") or "/config")
        return Path(base) / "plugins" / "libraryscraperenhance" / "mirror_progress.json"
    # ---------------- 分集无图标记（避免增量反复重刮远端无图的剧集） ----------------
    def __noimg_file(self) -> Path:
        base = str(getattr(settings, "CONFIG_DIR", "") or "/config")
        return Path(base) / "plugins" / "libraryscraperenhance" / "no_image.json"
    def __noimg_load(self) -> dict:
        if getattr(self, "_noimg_state", None) is None:
            data = {}
            try:
                p = self.__noimg_file()
                if p.exists():
                    raw = json.loads(p.read_text(encoding="utf-8") or "{}")
                    if isinstance(raw, dict):
                        data = raw
            except Exception:
                pass
            self._noimg_state = data
        return self._noimg_state
    @staticmethod
    def __file_stamp(path: Path) -> str:
        try:
            st = path.stat()
            return f"{int(st.st_mtime_ns)}:{int(st.st_size)}"
        except OSError:
            return ""
    def __noimg_mark(self, path: Path):
        with self._scrape_state_lock:
            return self.__noimg_mark_unlocked(path)

    def __noimg_mark_unlocked(self, path: Path):
        """记下「远端确无分集图」的媒体文件；文件变动后标记自动失效会重新尝试补图。"""
        stamp = self.__file_stamp(path)
        if not stamp:
            return
        state = self.__noimg_load()
        state[str(path)] = stamp
        try:
            p = self.__noimg_file()
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(state, ensure_ascii=False), encoding="utf-8")
        except Exception:
            pass
    def __noimg_is_marked(self, path: Path) -> bool:
        state = self.__noimg_load()
        stamp = state.get(str(path))
        return bool(stamp) and stamp == self.__file_stamp(path)
    # ---------------- CMS 回写防循环 ----------------
    def __cms_guard_file(self) -> Path:
        base = str(getattr(settings, "CONFIG_DIR", "") or "/config")
        return Path(base) / "plugins" / "libraryscraperenhance" / "cms_guard.json"
    def __cms_guard_load(self) -> dict:
        if getattr(self, "_cms_guard", None) is None:
            data = {"dirs": {}}
            try:
                p = self.__cms_guard_file()
                if p.exists():
                    raw = json.loads(p.read_text(encoding="utf-8") or "{}")
                    if isinstance(raw, dict) and isinstance(raw.get("dirs"), dict):
                        data = raw
            except Exception as err:
                logger.debug(f"CMS防循环状态读取失败：{err}")
            self._cms_guard = data
            self._cms_guard_last_save = 0.0
        return self._cms_guard
    def __cms_guard_save(self, force: bool = False):
        with self._scrape_state_lock:
            return self.__cms_guard_save_unlocked(force)

    def __cms_guard_save_unlocked(self, force: bool = False):
        if not force and time.time() - getattr(self, "_cms_guard_last_save", 0.0) < 30:
            return
        guard = getattr(self, "_cms_guard", None)
        if guard is None:
            return
        try:
            p = self.__cms_guard_file()
            p.parent.mkdir(parents=True, exist_ok=True)
            tmp = p.with_suffix(".json.tmp")
            tmp.write_text(json.dumps(guard, ensure_ascii=False), encoding="utf-8")
            tmp.replace(p)
            self._cms_guard_last_save = time.time()
        except Exception as err:
            logger.debug(f"CMS防循环状态保存失败：{err}")
    @staticmethod
    def __file_sha256(path: Path) -> str:
        h = hashlib.sha256()
        with open(path, "rb") as f:
            for chunk in iter(lambda: f.read(65536), b""):
                h.update(chunk)
        return h.hexdigest()
    def __cms_guard_record_dir(self, local_dir: Path):
        with self._scrape_state_lock:
            return self.__cms_guard_record_dir_unlocked(local_dir)

    def __cms_guard_record_dir_unlocked(self, local_dir: Path):
        """mirror 上传完成后记录本地文件指纹，用于识别 CMS 回写覆盖，防止刮削/回传死循环。"""
        try:
            if not local_dir or not local_dir.is_dir():
                return
            files = {}
            for f in sorted(local_dir.iterdir()):
                if not f.is_file() or not self.__is_mirror_file(f):
                    continue
                try:
                    st = f.stat()
                    meta = {
                        "size": int(st.st_size),
                        "mtime_ns": int(st.st_mtime_ns),
                        "hash": self.__file_sha256(f),
                    }
                    files[f.name] = meta
                except Exception:
                    continue
            if not files:
                return
            guard = self.__cms_guard_load()
            prev = (guard.get("dirs") or {}).get(str(local_dir)) or {}
            now = time.time()
            # 保留 1 小时内的修复计数：即使本次回传成功刷新了指纹，也不能清零计数，
            # 否则「CMS 覆盖→修复→回传→再覆盖」的循环永远触发不到第 3 次 block 保护
            repairs = [
                t for t in (prev.get("repairs") or [])
                if isinstance(t, (int, float)) and now - float(t) < 3600
            ]
            guard["dirs"][str(local_dir)] = {
                "uploaded_at": now, "files": files, "repairs": repairs,
            }
            self.__cms_guard_save()
        except Exception:
            pass
    def _cms_file_still_ok(self, fp: Path) -> bool:
        """CMS 指纹比对发现变化后，判断当前本地文件内容是否依然完好（非外部损坏）。"""
        try:
            if not fp.exists():
                return False
            suf = fp.suffix.lower()
            if suf == ".nfo":
                _src, _mid, _ok = self.__check_nfo_quality(fp)
                if not (_ok and _src):
                    return False
                _ai = self.__nfo_actor_info(fp)
                if not _ai.get("has") or _ai.get("latin"):
                    return False
                return True
            if suf in (".jpg", ".jpeg", ".png", ".webp"):
                return self.__image_content_ok(fp)
            return fp.stat().st_size > 0
        except Exception:
            return False
    def __dir_snapshot(self, path: Path) -> dict:
        """目录文件快照（相对路径 -> 大小+mtime），用于判断补缺刮削是否真的写了文件。"""
        snap = {}
        try:
            for f in path.rglob("*"):
                if not f.is_file():
                    continue
                try:
                    st = f.stat()
                    snap[str(f.relative_to(path))] = (int(st.st_size), int(st.st_mtime_ns))
                except OSError:
                    continue
        except OSError:
            pass
        return snap
    def __cms_guard_action(self, path: Path, target_type: str) -> str:
        """检测 mirror 上传后本地文件是否被外部（CMS）改写/删除。"""
        try:
            if not self._mirror_enabled:
                return ""
            dir_path = path if target_type == self._target_dir else path.parent
            guard = self.__cms_guard_load()
            entry = (guard.get("dirs") or {}).get(str(dir_path))
            if not isinstance(entry, dict):
                return ""
            files = entry.get("files") or {}
            if not files:
                return ""
            if target_type == self._target_dir:
                names = list(files.keys())
            else:
                stem = path.stem
                names = [n for n in files if Path(n).stem == stem]
            if not names:
                return ""
            changed = False
            bad_change = False
            bad_names = []
            for name in names:
                meta = files.get(name) or {}
                fp = dir_path / name
                if not fp.exists():
                    changed = True
                    bad_change = True
                    bad_names.append(name)
                    break
                st = fp.stat()
                same = True
                if int(st.st_size) != int(meta.get("size", -1)):
                    same = False
                # 按内容哈希比对：CMS 用 115 的同一内容重写本地文件时文件会换 mtime，
                # 只看 mtime 会把「内容没变」误判成外部覆盖，导致无意义的反复修复
                elif meta.get("hash"):
                    if self.__file_sha256(fp) != meta.get("hash"):
                        same = False
                elif fp.suffix.lower() == ".nfo":
                    if self.__file_sha256(fp) != meta.get("hash"):
                        same = False
                elif int(st.st_mtime_ns) != int(meta.get("mtime_ns", 0)):
                    same = False
                if not same:
                    changed = True
                    if not self._cms_file_still_ok(fp):
                        bad_change = True
                        bad_names.append(name)
                        break
            if not changed:
                return ""
            if bad_change:
                # 先尝试从回传目标只读复制回本地（同步程序回放网盘事件删了本地文件时）：
                # 网盘里是完好的，直接复制回来即可，不必重刮再回传（否则又触发网盘事件死循环）
                rdir = self.__mirror_target(dir_path)
                if rdir is not None and bad_names:
                    restored_all = True
                    for name in bad_names:
                        if not self.__restore_local_from_remote(rdir / name, dir_path / name):
                            restored_all = False
                            break
                    if restored_all:
                        self.__cms_guard_record_dir(dir_path)
                        self.__cms_guard_save(force=True)
                        logger.info(f"CMS回写保护：本地被删文件已从回传目标恢复，跳过重刮：{path}")
                        return ""
            if not bad_change:
                # 内容变了但仍是合法中文 NFO/有效图片：多半是插件自身刚补写但尚未回传
                # （例如上次任务中断没走到回传），不是 CMS 覆盖损坏。刷新指纹跳过强制重刮，
                # 避免把正常内容当成外部损坏反复修复。
                self.__cms_guard_record_dir(dir_path)
                self.__cms_guard_save(force=True)
                logger.info(f"CMS回写保护：本地文件已更新且内容有效，刷新指纹跳过修复：{path}")
                return ""
            now = time.time()
            repairs = [
                t for t in (entry.get("repairs") or [])
                if isinstance(t, (int, float)) and now - float(t) < 3600
            ]
            if len(repairs) >= 2:
                if now - float(entry.get("last_guard_log", 0) or 0) > 3600:
                    entry["last_guard_log"] = now
                    self.__cms_guard_save(force=True)
                    logger.warn(
                        f"CMS回写保护：本地文件反复被外部覆盖，已停止自动修复防循环：{path}"
                    )
                return "block"
            repairs.append(now)
            entry["repairs"] = repairs
            self.__cms_guard_save(force=True)
            logger.warn(
                f"CMS回写保护：检测到外部覆盖本地文件，修复后照常刷新 Emby/回传（1小时内第{len(repairs)}次）：{path}"
            )
            return "repair"
        except Exception:
            return ""
    def __mirror_done_dirs(self) -> set:
        """读取回传断点：本批次已完成的目录集合。超过24小时视为过期，不续。"""
        try:
            p = self.__mirror_progress_file()
            if p.exists():
                data = json.loads(p.read_text(encoding="utf-8") or "{}")
                if data.get("active") and data.get("batch_start"):
                    if time.time() - float(data["batch_start"]) < 86400:
                        return set(data.get("done") or [])
                    logger.info("回传断点超过24小时，按新批次从头比对")
        except Exception as err:
            logger.debug(f"读取回传断点失败：{err}")
        return set()
    def __mirror_mark_dir(self, done: set, cur: str, batch_start: float):
        """标记一个目录回传完成并落盘（含批次起始时间）。"""
        done.add(cur)
        try:
            p = self.__mirror_progress_file()
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps({"active": True, "batch_start": batch_start,
                                     "done": sorted(done)}), encoding="utf-8")
        except Exception as err:
            logger.debug(f"保存回传断点失败：{err}")
    def __mirror_clear_progress(self):
        """回传全部完成：清除断点。"""
        try:
            p = self.__mirror_progress_file()
            if p.exists():
                p.unlink()
            logger.info("回传全部完成：清除断点状态")
        except Exception as err:
            logger.debug(f"清除回传断点失败：{err}")
    def __mirror_schedule_resume(self):
        """回传因限流中断后，安排本进程内定时自动续跑（无需外部 cron）。"""
        if getattr(self, "_mirror_resume_timer", None) is not None:
            return
        delay = max(int(self._mirror_cooldown or 300), 60)
        logger.info(f"回传中断：{delay} 秒后本进程自动续跑（回传断点已保存）")
        def _resume():
            self._mirror_resume_timer = None
            if self._event.is_set():
                return
            try:
                logger.info("=== 回传自动续跑：从断点继续 ===")
                self.__mirror_all()
            except Exception as err:
                logger.warn(f"回传自动续跑异常：{err}")
        t = threading.Timer(delay, _resume)
        t.daemon = True
        self._mirror_resume_timer = t
        t.start()
    @staticmethod
    def __is_full_target_done(target: Path, batch_start: float) -> bool:
        try:
            if target.is_file():
                nfo = target.with_suffix(".nfo")
                return nfo.exists() and nfo.stat().st_mtime >= batch_start
            for p in target.rglob("*.nfo"):
                try:
                    if p.stat().st_mtime >= batch_start:
                        return True
                except OSError:
                    continue
        except Exception:
            pass
        return False
    def __unconfirmed_file(self) -> Path:
        base = str(getattr(settings, "CONFIG_DIR", "") or "/config")
        return Path(base) / "plugins" / "libraryscraperenhance" / "mirror_unconfirmed.json"
    def __load_unconfirmed(self):
        """云端落地未确认清单（持久化）：这些路径下一轮回传强制重传。"""
        try:
            if getattr(self, "_mirror_unconfirmed", None) is None:
                self._mirror_unconfirmed = {}
                p = self.__unconfirmed_file()
                if p.exists():
                    data = json.loads(p.read_text(encoding="utf-8") or "{}")
                    self._mirror_unconfirmed = {
                        str(k): int(v or 1) for k, v in (data or {}).items()}
        except Exception as e:
            logger.debug(f"回传：读取未确认清单失败 {e}")
    def __save_unconfirmed(self):
        try:
            p = self.__unconfirmed_file()
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(self._mirror_unconfirmed or {},
                                    ensure_ascii=False), encoding="utf-8")
        except Exception as e:
            logger.debug(f"回传：保存未确认清单失败 {e}")
    def __cd2_confirm_uploads(self, pending: list) -> None:
        """校验一批已写入挂载的文件是否真实落到 115："""
        if not pending:
            return
        self.__load_unconfirmed()
        stat = self._mirror_stat or {"sent": 0, "skip": 0, "fail": 0}
        self._mirror_stat = stat
        if not self._cd2_link_enabled:
            for _lf, rf, _sz in pending:
                self._mirror_unconfirmed[str(rf)] = \
                    self._mirror_unconfirmed.get(str(rf), 0) + 1
            self.__save_unconfirmed()
            logger.warn(f"回传：CloudDrive2联动未开启，{len(pending)} 个文件无法校验云端落地"
                        "（已记入未确认清单，开启联动后自动复核）")
            return
        self.__cd2_wait_drain()
        cli = self.__cd2_get_client()
        if cli is None:
            for _lf, rf, _sz in pending:
                self._mirror_unconfirmed[str(rf)] = \
                    self._mirror_unconfirmed.get(str(rf), 0) + 1
            self.__save_unconfirmed()
            logger.warn(f"回传：CloudDrive2 连接不可用，{len(pending)} 个文件按未确认处理")
            return
        try:
            terminal, finish = cli.upload_terminal_enums()
            resp = cli.get_upload_file_list(get_all=True)
            ufs = getattr(resp, "uploadFiles", None) or []
            idx = {}
            for uf in ufs:
                dest = str(getattr(uf, "destPath", "") or "").rstrip("/")
                if dest:
                    idx[dest] = uf
        except Exception as e:
            logger.warn(f"回传：核对 CloudDrive2 上传队列异常，{len(pending)} 个文件按未确认处理 -> {e}")
            for _lf, rf, _sz in pending:
                self._mirror_unconfirmed[str(rf)] = \
                    self._mirror_unconfirmed.get(str(rf), 0) + 1
            self.__save_unconfirmed()
            return
        for local_file, remote_file, size in pending:
            key = str(remote_file).rstrip("/")
            uf = idx.get(key)
            ok = False
            bad = False
            # 优先直接读挂载点云端文件：大小一致即视为落地成功。
            # CD2 队列在上传完成后会清掉任务记录，仅靠队列判断会把已成功文件误判为失败。
            try:
                _rp = Path(str(remote_file))
                if _rp.exists() and int(_rp.stat().st_size) == int(size):
                    ok = True
            except Exception:
                pass
            if not ok and uf is not None:
                enum = getattr(uf, "statusEnum", None)
                status = str(getattr(uf, "status", "") or "")
                low = status.lower()
                usize = getattr(uf, "size", None)
                if terminal and finish is not None and enum == finish:
                    ok = usize is None or int(usize) == int(size)
                elif terminal and enum in terminal:
                    bad = True
                if not ok and not bad:
                    bad = any(x in low for x in
                              ("error", "fail", "cancel", "abort", "770004"))
            else:
                bad = True
            if ok:
                stat["sent"] += 1
                self.__mirror_note_ok()
                self._mirror_unconfirmed.pop(key, None)
                logger.info(f"回传已更新（已校验）：{remote_file}（{size} 字节）")
            else:
                tries = self._mirror_unconfirmed.get(key, 0) + 1
                self._mirror_unconfirmed[key] = tries
                stat["fail"] += 1
                self.__mirror_note_fail("云端落地校验未通过")
                if tries <= 8:
                    self.__cd2_reconcile(remote_file)
                    logger.warn(f"回传：云端落地校验未通过（第 {tries} 次），"
                                f"下轮强制重传 {remote_file}"
                                + (f" status={getattr(uf, 'status', '')}" if uf is not None else "（队列无任务）"))
        self.__save_unconfirmed()
    def __mirror_target_is_net(self) -> bool:
        """判断回传目标是不是网盘。"""
        if str(self._mirror_storage or "") != "local":
            return True
        root = str(self._mirror_root_remote or "")
        low = root.lower()
        for mk in ("clouddrive", "cloud", "115open", "/云盘", "阿里云盘", "夸克",
                   "天翼", "onedrive", "googledrive", "google drive", "alist",
                   "webdav", "挂载", "/mnt/cloud", "/mnt/net"):
            if mk in low:
                return True
        try:
            if os.path.ismount(root):
                return True
        except Exception:
            pass
        net_fs = ("fuse", "fuseblk", "davfs", "nfs", "nfs4", "cifs", "smb", "smb3", "sshfs")
        try:
            with open("/proc/mounts", "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
                    parts = line.split()
                    if len(parts) < 3:
                        continue
                    mnt, fstype = parts[1].replace("\\040", " "), parts[2]
                    if root.startswith(mnt) and (
                            fstype.startswith("fuse") or fstype in net_fs):
                        return True
        except Exception:
            return True
        return False
    @staticmethod
    def __mirror_is_limit_err(err) -> bool:
        t = str(err).lower()
        for kw in ("770004", "访问上限", "too many", "rate limit", "ratelimit", "429"):
            if kw in t:
                return True
        return False
    def __mirror_sleep(self, secs: float):
        """可被停止事件打断的等待。"""
        end = time.time() + max(0.0, float(secs))
        while time.time() < end:
            if self._event and self._event.is_set():
                return
            time.sleep(min(1.0, end - time.time()))
    def __cd2_pending_count(self) -> int:
        """CloudDrive2 上传队列里还没传完 115 的任务数（非终态）；查询失败返回 -1。"""
        if not self._cd2_link_enabled:
            return 0
        cli = self.__cd2_get_client()
        if cli is None:
            return -1
        try:
            terminal, finish = cli.upload_terminal_enums()
            resp = cli.get_upload_file_list(get_all=True)
            ufs = getattr(resp, "uploadFiles", None) or []
            n = 0
            for uf in ufs:
                enum = getattr(uf, "statusEnum", None)
                if terminal:
                    if enum not in terminal:
                        n += 1
                    elif finish is not None and enum != finish:
                        pass
                else:
                    low = str(getattr(uf, "status", "") or "").lower()
                    if not any(x in low for x in
                               ("finish", "error", "fail", "cancel", "abort")):
                        n += 1
            return n
        except Exception as e:
            logger.debug(f"CloudDrive2联动：查询待传队列异常 {e}")
            return -1
    def __cd2_wait_drain(self) -> None:
        """批次闸门：每写满一批（mirror_batch）文件后，等 CloudDrive2 把这批全部传完 115"""
        if not self._cd2_link_enabled:
            return
        fails = 0
        _gate_start = time.time()
        while not self._event.is_set() and not getattr(self, "_mirror_abort", False):
            n = self.__cd2_pending_count()
            if n == 0:
                logger.info("CloudDrive2批次闸门：上传队列已清空，本批全部传完网盘，继续下一批")
                return
            if time.time() - _gate_start >= self._cd2_gate_wait:
                logger.warn(
                    f"CloudDrive2批次闸门：等待队列清空超过 {self._cd2_gate_wait} 秒（仍有 {n} 个未确认），"
                    "先继续后续回传，避免被其它上传任务长期卡住"
                )
                return
            if n < 0:
                fails += 1
                if fails >= 20:
                    logger.warn(
                        "CloudDrive2批次闸门：连续 20 次查询上传队列失败，"
                        "疑似 CloudDrive2 异常，暂停在此等待（恢复后自动继续）"
                    )
                    fails = 15
                self.__mirror_sleep(30)
                continue
            fails = 0
            logger.info(f"CloudDrive2批次闸门：队列还有 {n} 个未传完网盘，等清空后再跑下一批")
            self.__mirror_sleep(self._cd2_gate_poll)
    def __mirror_throttle(self, idx: int):
        """写之前限速：冷却期等待 + 每写满一批等 CloudDrive2 队列清空 + 单文件间隔。仅对网盘生效。"""
        if not self._mirror_is_net:
            return
        if self._mirror_until and time.time() < self._mirror_until:
            left = self._mirror_until - time.time()
            logger.info(f"回传：处于限流冷却，等待 {left:.0f} 秒")
            self.__mirror_sleep(min(left, 1800))
        if idx and self._mirror_batch and idx % self._mirror_batch == 0:
            if self._mirror_rest:
                logger.debug(f"回传：已写 {idx} 个，休息 {self._mirror_rest} 秒")
                self.__mirror_sleep(self._mirror_rest)
            self.__cd2_wait_drain()
        if self._mirror_delay:
            self.__mirror_sleep(self._mirror_delay)
    def __net_gate(self):
        """所有网盘调用的统一闸门：读（列目录/查文件）和写一样要限速。"""
        if not self._mirror_is_net:
            return
        if self._mirror_until and time.time() < self._mirror_until:
            left = self._mirror_until - time.time()
            logger.info(f"流控：冷却中，等待 {left:.0f} 秒")
            self.__mirror_sleep(min(left, 1800))
        gap = float(self._mirror_delay or 0)
        if gap:
            wait = self._mirror_last_call + gap - time.time()
            if wait > 0:
                self.__mirror_sleep(wait)
        self._mirror_last_call = time.time()
    def __net_call(self, fn, *args, tag: str = "", **kwargs):
        """调用网盘接口；撞限流就冷却后重试一次，仍失败则抛出给上层。"""
        self.__net_gate()
        try:
            return fn(*args, **kwargs)
        except Exception as err:
            if not self.__mirror_is_limit_err(err):
                raise
            wait = max(int(self._mirror_cooldown or 0), 60)
            logger.warn(f"流控：{tag or '网盘调用'} 撞访问上限，等待 {wait} 秒后重试")
            self._mirror_until = time.time() + wait
            self.__mirror_sleep(wait)
            self.__net_gate()
            return fn(*args, **kwargs)
    def __mirror_note_ok(self):
        self._mirror_fail_streak = 0
    def __mirror_note_fail(self, err=None):
        self._mirror_fail_streak += 1
        threshold = 5
        if self.__mirror_is_limit_err(err):
            threshold = 1
        if self._mirror_fail_streak >= threshold:
            self._mirror_cooldowns += 1
            wait = max(int(self._mirror_cooldown or 0), 60)
            reason = "疑似触及网盘访问上限" if threshold == 1 else \
                f"连续失败 {self._mirror_fail_streak} 次"
            logger.warn(
                f"回传：{reason}，冷却 {wait} 秒后继续"
                f"（本轮第 {self._mirror_cooldowns} 次）"
            )
            self._mirror_fail_streak = 0
            self._mirror_until = time.time() + wait
            if self._mirror_cooldowns >= 3:
                self._mirror_abort = True
                logger.warn("回传：本轮已冷却 3 次仍不稳定，提前结束，剩余文件下一轮继续")
    def __mirror_target(self, local_path: Path) -> Optional[Path]:
        """把本地路径换算成目标存储里的路径：目标根 + 相对源根的子路径。"""
        try:
            lp = local_path.resolve()
        except Exception:
            return None
        remote_roots = self._mirror_roots_remote or []
        if not remote_roots:
            return None
        for i, root in enumerate(self._mirror_roots_local):
            try:
                rel = lp.relative_to(Path(root).resolve())
            except Exception:
                continue
            remote_root = remote_roots[i] if i < len(remote_roots) else remote_roots[-1]
            target = f"{remote_root}/{rel.as_posix()}"
            while "//" in target:
                target = target.replace("//", "/")
            return Path(target)
        return None
    def __mirror_ensure_dir(self, remote_dir: Path):
        """按需逐级确认/创建目标目录，返回目录项；失败返回 None。"""
        cache = self._mirror_dir_cache if isinstance(self._mirror_dir_cache, dict) else {}
        self._mirror_dir_cache = cache
        key = str(remote_dir)
        if key in cache:
            return cache[key]
        chain = StorageChain()
        item = self.__net_call(chain.get_file_item, storage=self._mirror_storage,
                               path=remote_dir, tag="查目标目录")
        if item:
            cache[key] = item
            return item
        cur = ""
        item = None
        for part in [seg for seg in str(remote_dir).split("/") if seg]:
            cur = f"{cur}/{part}"
            item = cache.get(cur) or self.__net_call(
                chain.get_file_item, storage=self._mirror_storage,
                path=Path(cur), tag="查目录层级")
            if item:
                cache[cur] = item
                continue
            parent = cache.get(str(Path(cur).parent)) or self.__net_call(
                chain.get_file_item, storage=self._mirror_storage,
                path=Path(Path(cur).parent), tag="查上级目录")
            if not parent:
                logger.warn(f"回传：目标上级目录不存在，跳过 {cur}")
                return None
            item = self.__net_call(chain.create_folder, parent, part, tag="建目录")
            if not item:
                logger.warn(f"回传：创建目标目录失败 {cur}")
                return None
            cache[cur] = item
        return item
    def __mirror_copy_local(self, src: Path, dst: Path) -> bool:
        """目标存储是本地（含 115 等网盘挂载路径）时直接写文件系统。"""
        self._mirror_last_err = ""
        try:
            size = src.stat().st_size
        except Exception as err:
            logger.warn(f"回传：读取源文件失败 {src} -> {err}")
            self._mirror_last_err = str(err)
            return False
        last_err = None
        for attempt in (1, 2):
            try:
                dst.parent.mkdir(parents=True, exist_ok=True)
                if dst.exists():
                    try:
                        os.truncate(dst, 0)
                    except Exception as terr:
                        logger.debug(f"回传：truncate 失败，退回删除重建 {dst} -> {terr}")
                        try:
                            dst.unlink()
                        except Exception:
                            pass
                with open(src, "rb") as rf, open(dst, "wb") as wf:
                    shutil.copyfileobj(rf, wf, 1024 * 256)
                    wf.flush()
                    try:
                        os.fsync(wf.fileno())
                    except Exception:
                        pass
                try:
                    shutil.copystat(src, dst)
                except Exception:
                    pass
                _ok = False
                _last_size = None
                for _ in range(6):
                    try:
                        _last_size = dst.stat().st_size
                    except Exception:
                        _last_size = None
                    if _last_size == size:
                        _ok = True
                        break
                    time.sleep(0.3)
                if _ok:
                    return True
                last_err = f"大小校验不符（期望 {size}，实际 {_last_size}）"
            except Exception as err:
                last_err = err
                if self.__mirror_is_limit_err(err):
                    break
            if attempt == 1:
                logger.debug(f"回传：本地写入首次失败，重试一次 {dst} -> {last_err}")
                time.sleep(0.5)
        logger.warn(f"回传：本地写入失败 {dst} -> {last_err}")
        self._mirror_last_err = str(last_err)
        return False
    def __mirror_verify(self, chain, remote_file: Path, size: int) -> bool:
        """上传后回查目标大小，确认这次真的写进去了。"""
        try:
            item = self.__net_call(chain.get_file_item, storage=self._mirror_storage,
                                   path=remote_file, tag="校验目标大小")
            if not item:
                return False
            remote_size = getattr(item, "size", None)
            if remote_size is None:
                return False
            return int(remote_size) == int(size)
        except Exception:
            return False
    @staticmethod
    def __same_file_content(src: Path, dst: Path) -> bool:
        """按内容逐块比对两个文件是否完全一致（用于避免无意义覆盖网盘挂载文件）。"""
        try:
            if not dst.exists() or int(dst.stat().st_size) != int(src.stat().st_size):
                return False
            with open(src, "rb") as a, open(dst, "rb") as b:
                while True:
                    ca = a.read(1024 * 256)
                    cb = b.read(1024 * 256)
                    if ca != cb:
                        return False
                    if not ca:
                        return True
        except Exception:
            return False
    def __restore_local_from_remote(self, remote: Path, local: Path) -> bool:
        """把回传目标里的文件（网盘挂载点）复制回本地，不向网盘写入，不产生网盘事件。"""
        tmp = None
        try:
            if not remote.exists() or not remote.is_file():
                return False
            rsize = int(remote.stat().st_size)
            if rsize <= 0:
                return False
            suf = local.suffix.lower()
            if suf in (".jpg", ".jpeg", ".png", ".webp") and not self.__image_content_ok(remote):
                return False
            local.parent.mkdir(parents=True, exist_ok=True)
            tmp = local.with_name(local.name + ".lse-heal")
            with open(remote, "rb") as rf, open(tmp, "wb") as wf:
                shutil.copyfileobj(rf, wf, 1024 * 256)
                wf.flush()
            if int(tmp.stat().st_size) != rsize:
                try:
                    tmp.unlink(missing_ok=True)
                except Exception:
                    pass
                return False
            try:
                shutil.copystat(remote, tmp)
            except Exception:
                pass
            os.replace(tmp, local)
            return True
        except Exception:
            try:
                if tmp is not None:
                    tmp.unlink(missing_ok=True)
            except Exception:
                pass
            return False
    def __local_heal_from_mirror(self):
        """本地自愈：同步程序回放网盘事件删掉本地文件后，从回传目标只读复制回本地。"""
        if not self.__mirror_ready():
            return
        try:
            guard = self.__cms_guard_load()
            dirs = guard.get("dirs") or {}
            now = time.time()
            restored = 0
            dirs_fixed = 0
            touched_dirs = 0
            for dir_key, entry in list(dirs.items()):
                if not isinstance(entry, dict):
                    continue
                uploaded_at = float(entry.get("uploaded_at") or 0)
                if uploaded_at and now - uploaded_at > 172800:
                    continue
                files = entry.get("files") or {}
                if not files:
                    continue
                dpath = Path(dir_key)
                try:
                    if not dpath.is_dir():
                        continue
                except Exception:
                    continue
                touched_dirs += 1
                try:
                    self.__clean_uuid_junk_in_dir(dpath)
                except Exception:
                    pass
                try:
                    rdir = self.__mirror_target(dpath)
                    if rdir is None:
                        continue
                    fixed_here = 0
                    for name in list(files.keys()):
                        fp = dpath / name
                        try:
                            if fp.exists() and int(fp.stat().st_size) > 0:
                                continue
                        except Exception:
                            continue
                        if self.__restore_local_from_remote(rdir / name, fp):
                            restored += 1
                            fixed_here += 1
                            if restored >= 500:
                                break
                    if fixed_here:
                        dirs_fixed += 1
                        try:
                            self.__cms_guard_record_dir(dpath)
                        except Exception:
                            pass
                except Exception as err:
                    logger.warn(f"本地自愈：处理目录失败 {dpath} -> {err}")
                if restored >= 500:
                    break
            if restored:
                self.__cms_guard_save(force=True)
                logger.info(
                    f"本地自愈：从回传目标恢复缺失文件 {restored} 个（{dirs_fixed} 个目录，"
                    f"扫描 {touched_dirs} 个目录）"
                )
        except Exception as err:
            logger.warn(f"本地自愈异常：{err}")
            try:
                logger.warn(f"本地自愈进度：已恢复 {locals().get('restored', 0)} 个文件，"
                            f"扫描到 {locals().get('touched_dirs', 0)} 个目录")
            except Exception:
                pass
    @classmethod
    def __is_uuid_junk(cls, name: str) -> bool:
        """是否为随机长串命名的临时残留文件（图片/NFO）。"""
        try:
            p = Path(name)
            if p.suffix.lower() not in cls._MIRROR_EXTS:
                return False
            return bool(cls._UUID_NAME_RE.match(p.stem))
        except Exception:
            return False

    def __clean_uuid_junk_in_dir(self, dpath: Path, min_age: float = 60.0) -> int:
        """删除目录里的随机长串命名临时残留（本地目录或回传目标目录均可）。"""
        removed = 0
        try:
            if not dpath or not dpath.is_dir():
                return 0
            now = time.time()
            with os.scandir(dpath) as it:
                for e in it:
                    try:
                        if not e.is_file(follow_symlinks=False):
                            continue
                        if not self.__is_uuid_junk(e.name):
                            continue
                        st = e.stat(follow_symlinks=False)
                        if now - float(st.st_mtime) < min_age:
                            continue
                        os.remove(e.path)
                        removed += 1
                        logger.info(f"清理随机名残留：{Path(e.path)}")
                    except Exception as err:
                        logger.debug(f"清理随机名残留失败 {dpath}/{e.name} -> {err}")
        except Exception as err:
            logger.debug(f"清理随机名残留列目录失败 {dpath} -> {err}")
        return removed

    def __uuid_sweep_remote(self, limit: int = 200):
        """轮扫设置的刮削目录，清理回传目标里随机长串命名的临时残留（每次限量，排除清单不管）。"""
        if not self.__mirror_ready() or str(self._mirror_storage) != "local":
            return
        # 只在插件设置的刮削目录范围内清理；排除清单里的目录不管
        keys = []
        try:
            _sp = self._scraper_paths
            roots = [str(x) for x in _sp if x] if isinstance(_sp, (list, tuple)) \
                else [x for x in str(_sp or "").split("\n") if x]
            roots = [x.rstrip("/") for x in roots]
            _ex = self._exclude_paths
            exl = [str(x).rstrip("/") for x in _ex if x] if isinstance(_ex, (list, tuple)) \
                else [x.rstrip("/") for x in str(_ex or "").split("\n") if x]

            def _excluded(k: str) -> bool:
                return any(k == e or k.startswith(e + "/") for e in exl)

            _seen = set()
            for r in roots:
                if not r or _excluded(r):
                    continue
                try:
                    if not Path(r).is_dir():
                        continue
                except Exception:
                    continue
                if r not in _seen:
                    _seen.add(r)
                    keys.append(r)
                for cur, sub, _fs in os.walk(r):
                    sub[:] = [d for d in sorted(sub)
                              if not d.startswith(".")
                              and not _excluded(os.path.join(cur, d).replace("\\", "/"))]
                    for d in sub:
                        p = os.path.join(cur, d).replace("\\", "/")
                        if p in _seen:
                            continue
                        _seen.add(p)
                        keys.append(p)
        except Exception as err:
            logger.debug(f"随机名轮扫：枚举设置目录异常 {err}")
        if not keys:
            try:
                guard = self.__cms_guard_load()
                keys = sorted((guard.get("dirs") or {}).keys())
            except Exception as err:
                logger.debug(f"随机名轮扫：读取保护记录失败 {err}")
                return
        if not keys:
            return
        keys = sorted(set(keys))
        cursor_file = self.__cms_guard_file().with_name("uuid_sweep.json")
        cursor = 0
        try:
            if cursor_file.exists():
                cursor = int(json.loads(cursor_file.read_text(encoding="utf-8") or "{}").get("cursor", 0))
        except Exception:
            cursor = 0
        if cursor < 0 or cursor >= len(keys):
            cursor = 0
        total_removed = 0
        scanned = 0
        idx = cursor
        for _ in range(min(int(limit or 60), len(keys))):
            dpath = Path(keys[idx])
            idx = (idx + 1) % len(keys)
            scanned += 1
            try:
                rdir = self.__mirror_target(dpath)
                if rdir is not None:
                    total_removed += self.__clean_uuid_junk_in_dir(rdir)
            except Exception as err:
                logger.debug(f"随机名轮扫失败 {dpath} -> {err}")
        try:
            cursor_file.write_text(json.dumps({"cursor": idx, "updated_at": time.time()}), encoding="utf-8")
        except Exception:
            pass
        if total_removed:
            logger.info(f"随机名轮扫：清理回传目标残留 {total_removed} 个（本次扫 {scanned} 个目录）")
        else:
            logger.debug(f"随机名轮扫：本次扫 {scanned} 个目录，无残留")

    def __mirror_dir(self, local_dir: Path):
        """目录级回传：把该目录下的 NFO/图片同步到目标存储。"""
        if not self.__mirror_ready() or not local_dir:
            return
        try:
            # 增量改动的目标可能是分集/电影文件本身（.strm），回传按所在目录整体同步
            if local_dir.is_file():
                local_dir = local_dir.parent
            if not local_dir.exists() or not local_dir.is_dir():
                return
            # 验收标记只用于增量重检（补头像/演职数据），不再拦截回传：
            # 小问题不应卡住整个目录的内容上传，标记目录照常回传
            files = [f for f in sorted(local_dir.iterdir())
                     if f.is_file() and self.__is_mirror_file(f)]
        except Exception as err:
            logger.warn(f"回传：读取本地目录失败 {local_dir} -> {err}")
            return
        if not files:
            return
        remote_dir = self.__mirror_target(local_dir)
        if not remote_dir:
            logger.warn(f"回传：{local_dir} 不在源根 {chr(12289).join(self._mirror_roots_local)} 下，跳过")
            return
        try:
            self.__cd2_gate()
        except Exception as err:
            logger.debug(f"CloudDrive2联动门禁异常：{err}")
        stat = self._mirror_stat or {"sent": 0, "skip": 0, "fail": 0}
        is_local_target = str(self._mirror_storage) == "local"
        if is_local_target:
            dir_item = None
        else:
            try:
                dir_item = self.__mirror_ensure_dir(remote_dir)
            except Exception as err:
                logger.warn(f"回传：准备目标目录失败 {remote_dir} -> {err}")
                return
            if not dir_item:
                return
        chain = StorageChain()
        pending = []
        self.__load_unconfirmed()
        remote_index = None
        if not is_local_target and dir_item:
            try:
                _items = self.__net_call(chain.list_files, fileitem=dir_item,
                                         tag="列目标目录") or []
                remote_index = {}
                for _it in _items:
                    _nm = getattr(_it, "name", None) or \
                        Path(str(getattr(_it, "path", "") or "")).name
                    if _nm:
                        remote_index[_nm] = _it
            except Exception as err:
                logger.debug(f"回传：列目标目录失败 {remote_dir} -> {err}")
                remote_index = None
        local_index = None
        if is_local_target:
            try:
                with os.scandir(remote_dir) as _sit:
                    local_index = {}
                    for _se in _sit:
                        try:
                            local_index[_se.name] = _se.stat().st_size
                        except Exception:
                            local_index[_se.name] = None
            except FileNotFoundError:
                local_index = {}
            except Exception as err:
                logger.debug(f"回传：列目标目录失败 {remote_dir} -> {err}")
                local_index = None
        _widx = 0
        for local_file in files:
            if self._event.is_set() or self._mirror_abort:
                for _lf, rf, _sz in pending:
                    self._mirror_unconfirmed[str(rf)] = \
                        self._mirror_unconfirmed.get(str(rf), 0) + 1
                self.__save_unconfirmed()
                return
            if self._mirror_max_files and stat["sent"] >= self._mirror_max_files:
                logger.info(
                    f"回传：本轮写入已达上限 {self._mirror_max_files} 个文件，提前结束本轮"
                    "（下一轮自动接着跑）"
                )
                return
            try:
                size = local_file.stat().st_size
            except Exception:
                continue
            remote_file = remote_dir / local_file.name
            if not self.__safe_mirror_name(local_file.name):
                logger.warn(f"回传：跳过异常文件名（疑似乱码/临时残留），不上传 {local_file}")
                stat["skip"] += 1
                continue
            if is_local_target:
                try:
                    _cur = None
                    if local_index is not None:
                        _cur = local_index.get(local_file.name)
                    elif remote_file.exists():
                        _cur = remote_file.stat().st_size
                    if _cur is None:
                        try:
                            _cur = remote_file.stat().st_size
                        except Exception:
                            _cur = None
                    _force = self._mirror_force or \
                        str(remote_file) in (self._mirror_unconfirmed or {})
                    if _cur is not None and int(_cur) == int(size):
                        if not _force:
                            stat["skip"] += 1
                            continue
                        # 强制模式也要先比对内容：内容一致就不重写。
                        # 通过网盘挂载点覆盖文件会触发网盘「删除+改名」事件，
                        # 同步程序回放这些事件会把本地图片/元数据删掉。
                        if self.__same_file_content(local_file, remote_file):
                            stat["skip"] += 1
                            continue
                    _widx += 1
                    # 每批文件数完全取自插件设置；设为 0 表示不在目录中途确认，等目录结束统一确认
                    _confirm_batch = int(self._mirror_batch or 0)
                    if pending and _confirm_batch > 0 and len(pending) >= _confirm_batch:
                        self.__cd2_confirm_uploads(pending)
                        pending = []
                    self.__mirror_throttle(_widx)
                    if self.__mirror_copy_local(local_file, remote_file):
                        pending.append((local_file, remote_file, size))
                    else:
                        stat["fail"] += 1
                        self.__mirror_note_fail(self._mirror_last_err)
                except Exception as err:
                    logger.warn(f"回传：本地比对失败 {remote_file} -> {err}")
                    stat["fail"] += 1
                    self.__mirror_note_fail(err)
                continue
            existing = None
            if remote_index is not None:
                existing = remote_index.get(local_file.name)
            else:
                try:
                    existing = self.__net_call(chain.get_file_item, storage=self._mirror_storage,
                                               path=remote_file, tag="查目标文件")
                except Exception as err:
                    logger.debug(f"回传：查询目标失败 {remote_file} -> {err}")
            if existing:
                remote_size = getattr(existing, "size", None)
                if not self._mirror_force and remote_size is not None and int(remote_size) == int(size):
                    stat["skip"] += 1
                    continue
            _widx += 1
            self.__mirror_throttle(_widx)
            uploaded = None
            _up_err = None
            try:
                uploaded = self.__net_call(chain.upload_file, fileitem=dir_item,
                                           path=local_file, new_name=local_file.name,
                                           tag="上传覆盖")
            except Exception as err:
                _up_err = err
                logger.debug(f"回传：直接上传异常 {remote_file} -> {err}")
            if uploaded and self.__mirror_verify(chain, remote_file, size):
                stat["sent"] += 1
                self.__mirror_note_ok()
                logger.info(f"回传已更新：{remote_file}（{size} 字节）")
                continue
            if _up_err is not None and self.__mirror_is_limit_err(_up_err):
                self.__cd2_reconcile(remote_file, _up_err)
                stat["fail"] += 1
                self.__mirror_note_fail(_up_err)
                continue
            if existing:
                tmp_name = f"{local_file.name}.lse-new"
                tmp_item = None
                try:
                    stale = self.__net_call(chain.get_file_item, storage=self._mirror_storage,
                                            path=remote_file.with_name(tmp_name), tag="查残留临时文件")
                    if stale:
                        self.__net_call(chain.delete_file, stale, tag="删残留临时文件")
                except Exception as err:
                    logger.debug(f"回传：清理残留临时文件失败 {remote_file} -> {err}")
                try:
                    tmp_item = self.__net_call(chain.upload_file, fileitem=dir_item,
                                               path=local_file, new_name=tmp_name,
                                               tag="上传临时文件")
                except Exception as err:
                    logger.warn(f"回传：临时上传异常 {remote_file} -> {err}")
                if not tmp_item:
                    stat["fail"] += 1
                    self.__mirror_note_fail("临时上传失败")
                    logger.warn(f"回传：临时上传失败，保留目标原文件不动 {remote_file}")
                    continue
                tmp_ok = False
                try:
                    tmp_check = self.__net_call(
                        chain.get_file_item, storage=self._mirror_storage,
                        path=remote_file.with_name(tmp_name), tag="校验临时文件"
                    )
                    tmp_ok = bool(tmp_check) and int(getattr(tmp_check, "size", 0) or 0) == int(size)
                except Exception as err:
                    logger.debug(f"回传：校验临时文件异常 {remote_file} -> {err}")
                if not tmp_ok:
                    try:
                        self.__net_call(chain.delete_file, tmp_item, tag="删无效临时文件")
                    except Exception:
                        pass
                    stat["fail"] += 1
                    self.__mirror_note_fail("临时文件校验不通过")
                    logger.warn(f"回传：临时文件校验不通过，保留目标原文件不动 {remote_file}")
                    continue
                try:
                    self.__net_call(chain.delete_file, existing, tag="删目标旧文件")
                except Exception as err:
                    logger.warn(f"回传：删除目标旧文件失败 {remote_file} -> {err}")
                    stat["fail"] += 1
                    self.__mirror_note_fail(err)
                    continue
                renamed = False
                try:
                    renamed = self.__net_call(chain.rename_file, tmp_item,
                                              local_file.name, tag="改名")
                except Exception as err:
                    logger.warn(f"回传：临时文件改名异常 {remote_file} -> {err}")
                if renamed and self.__mirror_verify(chain, remote_file, size):
                    stat["sent"] += 1
                    self.__mirror_note_ok()
                    logger.info(f"回传已更新（临时名替换）：{remote_file}（{size} 字节）")
                    continue
                try:
                    uploaded = self.__net_call(chain.upload_file, fileitem=dir_item,
                                               path=local_file, new_name=local_file.name,
                                               tag="补传正式名")
                except Exception as err:
                    logger.warn(f"回传：补传正式名异常 {remote_file} -> {err}")
                    uploaded = None
                if uploaded and self.__mirror_verify(chain, remote_file, size):
                    stat["sent"] += 1
                    self.__mirror_note_ok()
                    logger.info(f"回传已更新（补传）：{remote_file}（{size} 字节）")
                    try:
                        self.__net_call(chain.delete_file, tmp_item, tag="清临时文件")
                    except Exception:
                        pass
                    continue
                stat["fail"] += 1
                self.__mirror_note_fail("替换失败")
                logger.warn(f"回传：替换失败，目标存储该文件可能缺失 {remote_file}")
                try:
                    self.__net_call(chain.delete_file, tmp_item, tag="清临时文件")
                except Exception:
                    pass
        if pending:
            self.__cd2_confirm_uploads(pending)
            pending = []
        self._mirror_stat = stat
        try:
            self.__cms_guard_record_dir(local_dir)
        except Exception as err:
            logger.debug(f"CMS防循环记录失败：{local_dir} -> {err}")
        try:
            # 上传后立刻清掉本目录里随机长串命名的临时残留（网盘挂载写入中断留下的旧账）
            self.__clean_uuid_junk_in_dir(local_dir)
            if is_local_target:
                self.__clean_uuid_junk_in_dir(remote_dir)
        except Exception as err:
            logger.debug(f"清理随机名残留异常：{local_dir} -> {err}")
        try:
            self.__cd2_reap_failed()
        except Exception as err:
            logger.debug(f"CloudDrive2联动检测异常：{err}")
    def __mirror_all(self):
        """全量回传：遍历回传目录下所有含 NFO/图片的目录，逐个与目标存储比对同步。"""
        if not self.__mirror_ready():
            logger.warn("回传未启用或配置不完整，跳过全量回传")
            return
        if getattr(self, "_mirror_resume_timer", None) is not None:
            try:
                self._mirror_resume_timer.cancel()
            except Exception:
                pass
            self._mirror_resume_timer = None
        _done = self.__mirror_done_dirs()
        _batch_start = time.time() if not _done else None
        if _done:
            logger.info(f"回传断点续跑：跳过已完成目录 {len(_done)} 个")
        else:
            try:
                p = self.__mirror_progress_file()
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(json.dumps({"active": True, "batch_start": _batch_start or time.time(),
                                         "done": []}), encoding="utf-8")
            except Exception as err:
                logger.debug(f"写入回传断点初始状态失败：{err}")
        if self._cd2_link_enabled:
            try:
                self.__cd2_fix_run_inner()
            except Exception as err:
                logger.warn(f"回传前 CloudDrive2 联动修复异常（不影响本轮回传）：{err}")
        roots = [x for x in (self._mirror_paths or []) if x] or \
                [x for x in str(self._scraper_paths or "").split("\n") if x]
        if not roots:
            logger.warn("未配置回传目录，跳过全量回传")
            return
        exclude = [x.rstrip("/") for x in str(self._exclude_paths or "").split("\n") if x]
        self.__reset_mirror_state()
        self._mirror_is_net = bool(self._mirror_throttle_enabled) and \
            self.__mirror_target_is_net()
        if self._mirror_max_files:
            logger.info(
                f"回传流控：单文件间隔 {self._mirror_delay}s，每 {self._mirror_batch or '∞'} 个休息 "
                f"{self._mirror_rest}s，限流冷却 {self._mirror_cooldown}s，本轮上限 "
                f"{self._mirror_max_files} 个文件"
            )
        total = 0
        started = time.time()
        for root in roots:
            base = Path(str(root).split("#")[0])
            if not base.is_absolute() and self._mirror_root_local:
                base = Path(self._mirror_root_local) / base
            if not base.exists():
                logger.warn(f"回传目录不存在：{base}")
                continue
            for cur, subdirs, filenames in os.walk(base):
                if self._event.is_set() or self._mirror_abort:
                    logger.info("回传已停止")
                    self.__mirror_schedule_resume()
                    return
                subdirs[:] = sorted(
                    d for d in subdirs
                    if not d.startswith(".") and not d.lower().endswith(".trickplay")
                )
                cur_path = Path(cur)
                cur_str = str(cur_path)
                if any(cur_str == e or cur_str.startswith(e + "/") for e in exclude):
                    subdirs[:] = []
                    continue
                if not any(self.__is_mirror_file(cur_path / f) for f in filenames):
                    continue
                if cur_str in _done:
                    continue
                self.__mirror_dir(cur_path)
                self.__mirror_mark_dir(_done, cur_str, _batch_start or time.time())
                total += 1
                st = self._mirror_stat or {}
                if int(st.get("fail", 0)) >= 10 and int(st.get("sent", 0)) == 0:
                    logger.warn("回传：连续失败过多（多半是网盘限流），本轮提前结束，已保存断点")
                    self.__mirror_schedule_resume()
                    return
                if total % 50 == 0:
                    logger.info(f"回传进度：已比对 {total} 个目录，用时 {time.time() - started:.0f} 秒")
        self.__mirror_clear_progress()
        logger.info(f"全量回传结束：共比对 {total} 个目录")
        _ms = self._mirror_stat or {}
        self.__notify(
            "网盘回传完成",
            f"比对 {total} 个目录：上传/覆盖 {_ms.get('sent', 0)}，"
            f"跳过（内容一致）{_ms.get('skip', 0)}，失败 {_ms.get('fail', 0)}",
        )
    def get_service(self) -> List[Dict[str, Any]]:
        """注册独立定时：增量刮削（含校验）/ 回传网盘 / CloudDrive2联动修复。"""
        services = []
        if self._enabled and self._scraper_paths:
            if self._cron_incr:
                services.append({
                    "id": "LibraryScraperEnhanceIncr",
                    "name": "媒体库刮削增强-增量",
                    "trigger": CronTrigger.from_crontab(self._cron_incr),
                    "func": self.__scrape_wrapper,
                    "kwargs": {},
                    "func_kwargs": {"mode": "incr"},
                })
        if self._actor_enhance_enabled and self._cron:
            services.append({
                "id": "LibraryScraperEnhanceActor",
                "name": "媒体库刮削增强-演职人员增强",
                "trigger": CronTrigger.from_crontab(self._cron),
                # 定时也走完整链条：串名修复→增强→备份对账→演员闭环自查（空演员自动补回）
                "func": self.__run_actor_chain,
                "kwargs": {},
                "func_kwargs": {},
            })
        if self._mirror_enabled and self._cron_mirror:
            services.append({
                "id": "LibraryScraperEnhanceMirror",
                "name": "媒体库刮削增强-回传网盘",
                "trigger": CronTrigger.from_crontab(self._cron_mirror),
                "func": self.__scrape_wrapper,
                "kwargs": {},
                "func_kwargs": {"mode": "mirror"},
            })
        if self._cd2_link_enabled:
            services.append({
                "id": "LibraryScraperEnhanceCd2Fix",
                "name": "媒体库刮削增强-CloudDrive2联动修复",
                "trigger": CronTrigger.from_crontab("*/30 * * * *"),
                "func": self.__cd2_fix_run,
                "kwargs": {},
                "func_kwargs": {},
            })
        return services
    @staticmethod
    def __mediaserver_options() -> List[Dict[str, str]]:
        """下拉：动态列出 MP 已配置的媒体服务器。"""
        items: List[Dict[str, str]] = []
        try:
            for name in (MediaServerHelper().get_configs() or {}).keys():
                items.append({"title": str(name), "value": str(name)})
        except Exception as err:
            logger.warn(f"读取媒体服务器列表失败：{err}")
        return items
    @staticmethod
    def __storage_options() -> List[Dict[str, str]]:
        """下拉：动态列出 MP 已注册存储（本地 + CloudDrive/115 等云端），供目录树切换。"""
        items: List[Dict[str, str]] = []
        try:
            from app.application.storage import StorageHelper
            for conf in (StorageHelper.get_storagies() or []):
                sid = getattr(conf, "id", None) or (conf.get("id") if isinstance(conf, dict) else None)
                name = getattr(conf, "name", None) or (conf.get("name") if isinstance(conf, dict) else None)
                if sid:
                    items.append({"title": str(name or sid), "value": str(sid)})
        except Exception as err:
            logger.warn(f"读取存储列表失败：{err}")
        if not any(i["value"] == "local" for i in items):
            items.insert(0, {"title": "本地", "value": "local"})
        return items
    @staticmethod
    def __resolve_emby_server(name: str) -> Tuple[str, str]:
        """按媒体服务器名从 MP 已配置中解析 host / apikey。"""
        try:
            conf = (MediaServerHelper().get_configs() or {}).get(name)
            if not conf:
                return "", ""
            cfg = getattr(conf, "config", None) or {}
            host = cfg.get("host") or cfg.get("url") or cfg.get("address") or ""
            apikey = cfg.get("apikey") or cfg.get("api_key") or cfg.get("token") or ""
            if isinstance(host, str):
                host = host.rstrip("/")
            return str(host or ""), str(apikey or "")
        except Exception as err:
            logger.warn(f"解析媒体服务器 {name} 配置失败：{err}")
            return "", ""
    def get_form(self) -> Tuple[List[dict], Dict[str, Any]]:
        storage_items = self.__storage_options()
        main_source_items = self.__source_options(with_auto=True)
        installed = list(_METADATA_SOURCES.keys())
        movie_items = [
            {"title": _SOURCE_TITLES.get(s, s), "value": s}
            for s in installed if s in _MOVIE_SOURCES
        ]
        music_items = [
            {"title": _SOURCE_TITLES.get(s, s), "value": s}
            for s in installed if s in _MUSIC_SOURCES
        ]
        actor_source_items = [{"title": "跟随主数据源", "value": ""}] + movie_items
        name_source_items = (
            [{"title": "跟随影视演员来源", "value": ""}]
            + [{"title": "优先豆瓣（缺失用TMDB别名）", "value": "Douban"}]
            + [{"title": "优先TMDB别名（缺失用豆瓣）", "value": "TMDB"}]
            + [{"title": "保持Emby默认", "value": "none"}]
        )
        avatar_source_items = (
            [{"title": "跟随影视演员来源", "value": ""}]
            + [{"title": "优先TMDB（拉不到用豆瓣）", "value": "themoviedb"}]
            + [{"title": "优先豆瓣（拉不到用TMDB）", "value": "douban"}]
            + [{"title": "保持Emby默认（不补头像）", "value": "none"}]
        )
        music_artist_items = [{"title": "跟随主数据源", "value": ""}] + music_items
        music_name_source_items = (
            [{"title": "跟随音乐歌手来源", "value": ""}]
            + music_items
            + [{"title": "保持原名", "value": "none"}]
        )
        music_avatar_source_items = (
            [{"title": "跟随音乐歌手来源", "value": ""}]
            + music_items
            + [{"title": "保持默认", "value": "none"}]
        )
        def path_picker(field: str, pick: str, label: str, wide: bool = False,
                        hint_text: str = '', storage_field: str = 'scraper_storage') -> dict:
            path_field = {
                'component': 'VPathField',
                'props': {
                    'model': pick,
                    'label': f'添加{label}',
                    'root': '/',
                    'model:storage': storage_field,
                },
            }
            add_btn = {
                'component': 'VBtn',
                'text': '添加',
                'props': {
                    'color': 'primary',
                    'variant': 'tonal',
                    'block': True,
                    'text': '添加',
                    'prepend-icon': 'mdi-plus',
                    'onClick': (
                        f"(e)=>{{ var a=model.{field}||[]; var p=model.{pick}; "
                        f"if(p && a.indexOf(p)<0){{ a.push(p); model.{field}=a.slice(); }} "
                        f"model.{pick}=''; }}"
                    ),
                },
            }
            selected = {
                'component': 'VSelect',
                'props': {
                    'model': field,
                    'label': f'{label}',
                    'items': f'{{{{{field}}}}}',
                    'multiple': True,
                    'chips': True,
                    'closable-chips': True,
                    **({'hint': hint_text, 'persistent-hint': True} if hint_text else {}),
                    'placeholder': '左侧选好路径点「添加」后显示在这里',
                },
            }
            if wide:
                return {
                    'component': 'VCol',
                    'props': {'cols': 12},
                    'content': [{
                        'component': 'VRow',
                        'content': [
                            {'component': 'VCol', 'props': {'cols': 12, 'md': 5}, 'content': [path_field]},
                            {'component': 'VCol', 'props': {'cols': 12, 'md': 2}, 'content': [add_btn]},
                            {'component': 'VCol', 'props': {'cols': 12, 'md': 5}, 'content': [selected]},
                        ],
                    }],
                }
            return {
                'component': 'VCol',
                'props': {'cols': 12, 'md': 6},
                'content': [path_field, add_btn, selected],
            }
        return [
            {
                'component': 'VForm',
                'content': [
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12},
                                'content': [{
                                    'component': 'VDivider',
                                    'props': {'class': 'mb-1'},
                                    'content': [{
                                        'component': 'span',
                                        'text': '① 运行控制',
                                        'props': {'class': 'text-subtitle-2 font-weight-bold'},
                                    }],
                                }],
                            }
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {'model': 'enabled', 'label': '启用插件'},
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {'model': 'onlyonce', 'label': '立即运行一次'},
                                    }
                                ]
                            },
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSelect',
                                        'props': {
                                            'model': 'run_mode',
                                            'label': '运行时模式',
                                            'items': [
                                                {'title': '全量覆盖', 'value': 'full'},
                                                {'title': '增量刮削（含校验）', 'value': 'incr'},
                                                {'title': '仅回传网盘', 'value': 'mirror'},
                                                {'title': '演员增强', 'value': 'actor'},
                                            ],
                                        }
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VCronField',
                                        'props': {
                                            'model': 'cron_incr',
                                            'label': '增量刮削周期',
                                            'placeholder': '5位cron表达式'
                                        }
                                    }
                                ]
                            },
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12},
                                'content': [{
                                    'component': 'VDivider',
                                    'props': {'class': 'mt-4 mb-1'},
                                    'content': [{
                                        'component': 'span',
                                        'text': '② 刮削设置',
                                        'props': {'class': 'text-subtitle-2 font-weight-bold'},
                                    }],
                                }],
                            }
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSelect',
                                        'props': {
                                            'model': 'scraper_storage',
                                            'label': '资源存储',
                                            'items': storage_items,
                                            'hint': '切换本地/网盘，「添加刮削/排除目录」的目录树跟着变',
                                            'persistent-hint': True,
                                        }
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSelect',
                                        'props': {
                                            'model': 'main_source',
                                            'label': '主数据源',
                                            'items': main_source_items,
                                        }
                                    }
                                ]
                            },
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            path_picker('scraper_paths', 'scraper_paths_pick', '刮削目录', wide=True),
                            path_picker('exclude_paths', 'exclude_paths_pick', '排除目录', wide=True),
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12},
                                'content': [{
                                    'component': 'VDivider',
                                    'props': {'class': 'mt-4 mb-1'},
                                    'content': [{
                                        'component': 'span',
                                        'text': '③ 回传网盘',
                                        'props': {'class': 'text-subtitle-2 font-weight-bold'},
                                    }],
                                }],
                            }
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {
                                            'model': 'mirror_enabled',
                                            'label': '回传网盘',
                                        },
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {
                                            'model': 'mirror_force',
                                            'label': '强制覆盖',
                                        },
                                    }
                                ]
                            },
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSelect',
                                        'props': {
                                            'model': 'mirror_src_storage',
                                            'label': '源存储',
                                            'items': storage_items,
                                            'hint': '切换本地/网盘，「添加源根目录」「添加回传目录」的目录树跟着变',
                                            'persistent-hint': True,
                                        }
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSelect',
                                        'props': {
                                            'model': 'mirror_storage',
                                            'label': '目标存储',
                                            'items': storage_items,
                                            'hint': '切换本地/网盘，「添加目标根目录」的目录树跟着变',
                                            'persistent-hint': True,
                                        }
                                    }
                                ]
                            },
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            path_picker('mirror_roots_local', 'mirror_roots_local_pick', '源根目录', wide=True,
                                        storage_field='mirror_src_storage'),
                            path_picker('mirror_roots_remote', 'mirror_roots_remote_pick', '目标根目录', wide=True,
                                        storage_field='mirror_storage'),
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 3},
                                'content': [
                                    {
                                        'component': 'VTextField',
                                        'props': {
                                            'model': 'mirror_delay',
                                            'label': '写入间隔(秒)',
                                            'type': 'number',
                                            'placeholder': '每个文件写完后等待，默认 0.2',
                                        },
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 3},
                                'content': [
                                    {
                                        'component': 'VTextField',
                                        'props': {
                                            'model': 'mirror_batch',
                                            'label': '每批文件数',
                                            'type': 'number',
                                            'placeholder': '写多少个长休一次，0=不休，默认 50',
                                        },
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 3},
                                'content': [
                                    {
                                        'component': 'VTextField',
                                        'props': {
                                            'model': 'mirror_rest',
                                            'label': '批间休息(秒)',
                                            'type': 'number',
                                            'placeholder': '每批写完后休息多久，默认 5',
                                        },
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 3},
                                'content': [
                                    {
                                        'component': 'VTextField',
                                        'props': {
                                            'model': 'mirror_cooldown',
                                            'label': '限流冷却(秒)',
                                            'type': 'number',
                                            'placeholder': '撞访问上限后停多久，默认 300',
                                        },
                                    }
                                ]
                            },
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 3},
                                'content': [
                                    {
                                        'component': 'VTextField',
                                        'props': {
                                            'model': 'cd2_gate_wait',
                                            'label': '闸门等待(秒)',
                                            'type': 'number',
                                            'placeholder': '等网盘队列清空的超时，默认 10',
                                        },
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 3},
                                'content': [
                                    {
                                        'component': 'VTextField',
                                        'props': {
                                            'model': 'cd2_gate_poll',
                                            'label': '闸门轮询(秒)',
                                            'type': 'number',
                                            'placeholder': '查队列的间隔，默认 5',
                                        },
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 3},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {
                                            'model': 'mirror_throttle',
                                            'label': '网盘流控',
                                        },
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 3},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {
                                            'model': 'cd2_link_enabled',
                                            'label': 'CloudDrive2联动',
                                        },
                                    }
                                ]
                            },
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12},
                                'content': [{
                                    'component': 'VDivider',
                                    'props': {'class': 'mt-4 mb-1'},
                                    'content': [{
                                        'component': 'span',
                                        'text': '④ 数据源',
                                        'props': {'class': 'text-subtitle-2 font-weight-bold'},
                                    }],
                                }],
                            }
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [{
                                    'component': 'VSelect',
                                    'props': {
                                        'model': 'actor_source',
                                        'label': '影视演员来源',
                                        'items': actor_source_items,
                                    }
                                }]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [{
                                    'component': 'VSelect',
                                    'props': {
                                        'model': 'name_source',
                                        'label': '演员名字来源',
                                        'items': name_source_items,
                                    }
                                }]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [{
                                    'component': 'VSelect',
                                    'props': {
                                        'model': 'avatar_source',
                                        'label': '演员头像来源',
                                        'items': avatar_source_items,
                                    }
                                }]
                            }
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [{
                                    'component': 'VSelect',
                                    'props': {
                                        'model': 'music_artist_source',
                                        'label': '音乐歌手来源',
                                        'items': music_artist_items,
                                    }
                                }]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [{
                                    'component': 'VSelect',
                                    'props': {
                                        'model': 'music_name_source',
                                        'label': '音乐歌手名字来源',
                                        'items': music_name_source_items,
                                    }
                                }]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [{
                                    'component': 'VSelect',
                                    'props': {
                                        'model': 'music_avatar_source',
                                        'label': '音乐歌手头像来源',
                                        'items': music_avatar_source_items,
                                    }
                                }]
                            }
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12},
                                'content': [{
                                    'component': 'VDivider',
                                    'props': {'class': 'mt-4 mb-1'},
                                    'content': [{
                                        'component': 'span',
                                        'text': '⑤ Emby 与演员增强',
                                        'props': {'class': 'text-subtitle-2 font-weight-bold'},
                                    }],
                                }],
                            }
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {'model': 'emby_refresh', 'label': '刮削后触发Emby刷新'},
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSelect',
                                        'props': {
                                            'model': 'emby_server',
                                            'label': 'Emby服务器',
                                            'items': self.__mediaserver_options(),
                                            'hint': '选中后自动读取地址和API Key，无需手填',
                                            'persistent-hint': True,
                                            'clearable': True,
                                        }
                                    }
                                ]
                            }
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {'model': 'actor_enhance_enabled', 'label': '启用Emby演职人员增强'},
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [{
                                    'component': 'VSwitch',
                                    'props': {'model': 'clearcache', 'label': '清除演职人员缓存'},
                                }]
                            },
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [{
                                    'component': 'VSelect',
                                    'props': {
                                        'model': 'mediaservers',
                                        'label': '媒体服务器',
                                        'multiple': True,
                                        'items': self.__mediaserver_options(),
                                    }
                                }]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [{
                                    'component': 'VTextField',
                                    'props': {'model': 'num', 'label': '定时增强扫描天数', 'type': 'number'},
                                }]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [{
                                    'component': 'VTextField',
                                    'props': {'model': 'cron', 'label': '演职人员增强定时'},
                                }]
                            }
                        ]
                    },
                ]
            }
        ], {
            "enabled": False,
            "onlyonce": False,
            "run_mode": "full",
            "cron_incr": "0 4 * * *",
            "cron_verify": "",
            "scraper_paths": [],
            "exclude_paths": [],
            "scraper_paths_pick": "",
            "exclude_paths_pick": "",
            "scraper_storage": "local",
            "mirror_enabled": False,
            "mirror_force": True,
            "mirror_storage": "",
            "mirror_src_storage": "local",
            "mirror_root_local": "",
            "mirror_root_remote": "",
            "mirror_roots_local": (self._mirror_roots_local or []),
            "mirror_roots_local_pick": "",
            "mirror_roots_remote": (self._mirror_roots_remote or []),
            "mirror_roots_remote_pick": "",
            "mirror_paths": [],
            "mirror_paths_pick": "",
            "cron_mirror": "",
            "mirror_delay": 0.2,
            "mirror_batch": 50,
            "mirror_rest": 5,
            "mirror_cooldown": 300,
            "mirror_max_files": 0,
            "mirror_throttle": True,
            "cd2_link_enabled": True,
            "cd2_gate_wait": 10,
            "cd2_gate_poll": 5,
            "main_source": "",
            "actor_source": "Douban",
            "music_artist_source": "DoubanMusic",
            "music_name_source": "",
            "music_avatar_source": "",
            "emby_refresh": True,
            "emby_server": "",
            "emby_host": "",
            "emby_apikey": "",
            "actor_enhance_enabled": False,
            "name_source": "Douban",
            "avatar_source": "themoviedb",
            "mediaservers": [],
            "num": 7,
            "cron": "",
            "clearcache": False,
        }
    def get_page(self) -> List[dict]:
        """本插件不提供详情页面。"""
        pass
    def __emby_headers(self) -> dict:
        return {"X-Emby-Token": self._emby_apikey}
    _EMBY_LOG_CANDIDATES = (
        "/vol1/1000/emby/config/logs/embyserver.txt",
        "/config/logs/embyserver.txt",
    )
    def __emby_log_offset(self):
        """定位 Emby 服务端日志并记下当前偏移，用于等待异步刷新任务真正落地"""
        for log_path in self._EMBY_LOG_CANDIDATES:
            try:
                if os.path.exists(log_path):
                    return log_path, os.path.getsize(log_path)
            except OSError:
                continue
        return None, 0
    def __emby_wait_refresh_done(self, item_ids: List[str], log_path: Optional[str],
                                 offset: int, timeout: float = 25.0) -> None:
        """等待 Emby 异步刷新完成；日志不可用时退回固定等待避免刷新与写回抢跑。"""
        pending = {str(i) for i in item_ids if i}
        if not pending:
            return
        if not log_path:
            time.sleep(min(2.0 + 0.3 * len(pending), 8.0))
            return
        deadline = time.time() + timeout
        while pending and time.time() < deadline:
            time.sleep(1.0)
            try:
                with open(log_path, "r", encoding="utf-8", errors="replace") as fp:
                    fp.seek(offset)
                    chunk = fp.read()
            except OSError:
                time.sleep(min(2.0 + 0.3 * len(pending), 8.0))
                return
            for found in re.finditer(r"RefreshItem Complete:\s*(\d+)", chunk):
                pending.discard(found.group(1))
        if pending:
            logger.warning(f"等待 Emby 刷新完成超时（剩余 {len(pending)} 条），继续后续写回")
    def __emby_refresh_library(self, force: bool = False):
        if not force and not self._emby_refresh:
            return
        if not self._emby_host or not self._emby_apikey:
            return
        try:
            url = f"{self._emby_host}/Library/Refresh"
            resp = RequestUtils(headers=self.__emby_headers()).post(url)
            if resp and resp.status_code == 204:
                logger.info("已触发 Emby 全库刷新")
            else:
                logger.warn(f"Emby 刷新返回异常：{getattr(resp, 'status_code', None)}")
        except Exception as err:
            logger.warn(f"触发 Emby 刷新失败：{err}")
    def __emby_refresh_paths(self, paths: List[str], replace_all: bool = True,
                             enhance: bool = True, force: bool = False):
        """按路径精确刷新 Emby。replace_all=False 只让前端重新加载、不覆盖元数据（演员增强后用）。"""
        if not paths or not self._emby_host or not self._emby_apikey:
            return
        if not force and not self._emby_refresh:
            return
        headers = self.__emby_headers()
        # 用与刮削阶段相同的并发度；Emby 刷新是纯网络请求，并发不触碰本地文件/网盘上传
        _workers = max(1, min(int(getattr(self, "_scrape_workers", 4) or 4), 8))
        _state_lock = threading.Lock()
        success = 0
        missing = 0
        refreshed: List[tuple] = []
        _log_path, _log_off = self.__emby_log_offset()

        # 阶段一：并发查条目 + 投递刷新请求（网络 I/O，可并发）
        def _refresh_one(path):
            _ok = 0
            _miss = 0
            _got = []
            try:
                from urllib.parse import quote
                enc = quote(str(path), safe="/")
                find_url = f"{self._emby_host}/Items?Path={enc}&Recursive=true&api_key={self._emby_apikey}"
                resp = RequestUtils(headers=headers).get_res(find_url)
                items = (resp.json() or {}).get("Items") if resp and resp.status_code == 200 else None
                if not items:
                    return _ok, 1, _got
                for item in items:
                    iid = item.get("Id")
                    if not iid:
                        continue
                    _ra = "true" if replace_all else "false"
                    refresh_url = (
                        f"{self._emby_host}/Items/{iid}/Refresh?Recursive=true"
                        "&MetadataRefreshMode=FullRefresh&ImageRefreshMode=FullRefresh"
                        f"&ReplaceAllMetadata={_ra}&ReplaceAllImages={_ra}&api_key={self._emby_apikey}"
                    )
                    r = RequestUtils(headers=headers).post(refresh_url)
                    if r and r.status_code in (200, 204):
                        _ok += 1
                        _got.append((path, item))
                        logger.info(f"已刷新 Emby 条目：{path}（{item.get('Name')}）")
            except Exception as err:
                logger.warn(f"刷新 Emby 条目失败：{path} -> {err}")
            return _ok, _miss, _got

        if paths and not self._event.is_set():
            with ThreadPoolExecutor(max_workers=_workers) as _pool:
                _futures = [_pool.submit(_refresh_one, p) for p in paths]
                for _future in as_completed(_futures):
                    try:
                        _ok, _miss, _got = _future.result()
                        with _state_lock:
                            success += _ok
                            missing += _miss
                            refreshed.extend(_got)
                    except Exception as _err:
                        logger.warn(f"并发刷新单项异常：{_err}")
        # Emby 的 Refresh 是异步队列：FullRefresh 落地时会把 LockedFields 清空（已实测），
        # 且 Strm Assistant 等插件会在刷新阶段用在线元数据改写演职人员；刷新落地时间
        # 可能晚于插件写回。这里等刷新落地后再由插件重建中文演职人员并复核 Cast 锁定，
        # 不依赖单独演员增强全库重跑，也不允许外部刷新把中文名单冲掉。
        if enhance and refreshed:
            # 等 Emby 异步刷新队列全部落地后再写回：刷新落地会清空 LockedFields，
            # 落地前写回会被清锁甚至被在线源覆盖。超时没等到也会继续写回并复核锁定。
            self.__emby_wait_refresh_done(
                [it.get("Id") for _, it in refreshed], _log_path, _log_off)
            services = list((self.service_infos() or {}).values())
            svc = services[0] if services else None
            if svc:
                # 阶段三：并发写回中文演职人员并复核锁定（纯 Emby 网络请求，可并发）。
                # 强制重写标志整批统一开一次，避免各线程各自改标志造成竞态。
                _prev_force = getattr(self, "_force_people_rewrite", False)
                self._force_people_rewrite = True

                def _writeback_one(entry):
                    _p, _it = entry
                    try:
                        self._handle_media(svc, _it)
                        self._ensure_cast_locked(svc, _it.get("Id"), settle=1.0, tries=3)
                    except Exception as err2:
                        logger.warn(f"刮削后演职人员直写失败：{_p} -> {err2}")

                try:
                    with ThreadPoolExecutor(max_workers=_workers) as _pool:
                        _futures = [_pool.submit(_writeback_one, e) for e in refreshed]
                        for _future in as_completed(_futures):
                            try:
                                _future.result()
                            except Exception as _err:
                                logger.warn(f"并发演职人员写回异常：{_err}")
                finally:
                    self._force_people_rewrite = _prev_force
        logger.info(f"Emby 精确刷新完成：成功 {success} 条，未找到 {missing} 条")
        if missing and replace_all:
            self.__emby_refresh_library()
    @classmethod
    def __try_enter_mode(cls, mode: str) -> bool:
        """抢占互斥运行槽：任一模式已在跑（含演员增强段）则拒绝其它模式进入。"""
        if cls._running_mode:
            elapsed = time.time() - (cls._running_since or time.time())
            if elapsed > cls._MODE_STALE_HOURS * 3600:
                logger.error(
                    f"互斥槽僵死自愈：任务「{cls._running_mode}」占用已 {elapsed/3600:.1f} 小时，"
                    f"超过 {cls._MODE_STALE_HOURS} 小时阈值，强制回收以放行「{mode}」"
                )
                cls._running_mode = None
                cls._running_since = 0.0
            else:
                logger.warn(
                    f"已有任务在运行（{cls._running_mode}），本次「{mode}」跳过，"
                    f"等当前任务跑完再由定时/手动触发"
                )
                return False
        cls._running_mode = mode
        cls._running_since = time.time()
        return True
    @classmethod
    def __leave_mode(cls, mode: str) -> None:
        if cls._running_mode == mode:
            cls._running_mode = None
            cls._running_since = 0.0
    def __scrape_wrapper(self, mode: str = "incr"):
        """刮削入口：刮削 -> 按改动条目精确刷新 Emby。各模式互斥，同时只跑一个。"""
        if not self.__try_enter_mode(mode):
            return
        try:
            self.__scrape_wrapper_inner(mode)
        finally:
            self.__leave_mode(mode)
    def __scrape_wrapper_inner(self, mode: str = "incr"):
        """刮削入口：刮削 -> 按改动条目精确刷新 Emby。"""
        self._scraped_paths = []
        self._year_fix_count = 0
        self._tmdb_img_cache = {}
        self._mirror_stat = {"sent": 0, "skip": 0, "fail": 0}
        self._mirror_dir_cache = {}
        self.__reset_mirror_state()
        self._all_once_ran = bool(mode == "incr" and self.__accept_all_once())
        try:
            if mode == "mirror":
                self.__mirror_all()
            else:
                self.__scrape_library(mode)
        finally:
            if getattr(self, "_all_once_ran", False):
                try:
                    self.__accept_all_once_file().unlink(missing_ok=True)
                    logger.info("本轮全部验收完成：一次性开关已关闭，后续恢复正常增量")
                except Exception:
                    pass
            try:
                self.__cms_guard_save(force=True)
            except Exception:
                pass
            _ms = self._mirror_stat or {}
            if _ms.get("sent") or _ms.get("fail"):
                logger.info(
                    f"回传网盘完成：上传/覆盖 {_ms.get('sent', 0)} 个，"
                    f"跳过（内容一致）{_ms.get('skip', 0)} 个，失败 {_ms.get('fail', 0)} 个"
                )
            if getattr(self, "_year_fix_count", 0):
                logger.warn(
                    f"本次共自动纠正 {self._year_fix_count} 部「年份错配」媒体"
                    f"（已重写 NFO/图片并刷新 Emby，无需人工处理）"
                )
            # 演员增强已并入刮削流程：刮削期已本地化演员写 NFO，精确刷新时逐条直写 Emby
            # 演职人员（重建名单/中文名/角色/排序/头像/锁定 Cast），不再串跑全库演员增强。
            _do_refresh = self._emby_refresh or self._actor_enhance_enabled
            try:
                if self._scraped_paths:
                    self.__emby_refresh_paths(list(dict.fromkeys(self._scraped_paths)), force=_do_refresh)
                elif mode == "full":
                    self.__emby_refresh_library(force=_do_refresh)
                else:
                    logger.info("本次无刮削改动，跳过 Emby 刷新")
            except Exception as err:
                logger.warn(f"Emby 刷新编排异常：{err}")
            if mode != "mirror":
                self.__notify(
                    "媒体库刮削完成",
                    f"模式：{self._MODE_NAMES.get(mode, mode)}，本次处理 {len(getattr(self, '_scraped_paths', []) or [])} 个目录"
                    + (f"，自动纠正年份错配 {self._year_fix_count} 部"
                       if getattr(self, "_year_fix_count", 0) else ""),
                )
            if mode != "mirror" and not self._event.is_set():
                if mode == "full":
                    # 全量刮削会把 Emby 演员的中文信息/头像/简介冲掉：完成时必须跑完整演员链
                    # （串名修复 → 全库增强 → 空演员回滚备份 → 自查补名+完整增强），再回传网盘
                    try:
                        self.__name_repair_run(chained=True)
                    except Exception as err:
                        logger.warn(f"全量后串名修复异常：{err}")
                    try:
                        self._actor_enhance_run(full_library=True, chained=True)
                    except Exception as err:
                        logger.warn(f"全量后演员增强异常：{err}")
                    try:
                        self.__restore_empty_cast_from_backup()
                    except Exception as err:
                        logger.warn(f"全量后空演员回滚异常：{err}")
                    try:
                        self.__audit_emby_cast()
                    except Exception as err:
                        logger.warn(f"全量演员闭环自查异常：{err}")
                    logger.info("=== 全量刮削完成，开始全量分批回传网盘 ===")
                    try:
                        self.__mirror_all()
                    except Exception as err:
                        logger.warn(f"全量回传编排异常：{err}")
                else:
                    _paths = list(dict.fromkeys(getattr(self, "_scraped_paths", []) or []))
                    if _paths:
                        logger.info(
                            f"=== 刮削完成，开始分批回传网盘（本次改动 {len(_paths)} 个目录） ==="
                        )
                        for _p in _paths:
                            if self._event.is_set():
                                logger.info("回传已停止")
                                break
                            try:
                                self.__mirror_dir(Path(_p))
                            except Exception as err:
                                logger.warn(f"回传异常：{_p} -> {err}")
    def __scrape_library(self, mode: str = "incr"):
        """开始刮削媒体库"""
        paths = [p for p in str(self._scraper_paths or "").split("\n") if p]
        if not paths:
            return
        exclude_paths = [x for x in str(self._exclude_paths or "").split("\n") if x]
        scraper_paths = []
        music_album_dirs: List[Path] = []
        for path in paths:
            if not path:
                continue
            mtype = None
            if str(path).count("#") == 1:
                mtype = next(
                    (mediaType for mediaType in MediaType.__members__.values() if
                     mediaType.value == str(str(path).split("#")[1])),
                    None)
                path = str(path).split("#")[0]
            scraper_path = Path(path)
            if not scraper_path.exists():
                logger.warning(f"媒体库刮削路径不存在：{path}")
                continue
            logger.info(f"开始检索目录：{path} {getattr(mtype, 'value', '') or ''} ...")
            # 电视剧根目录本身也是刮削目标：只逐集刮削时 tvshow.nfo/季海报永远不会更新，
            # 会导致 tvshow.nfo 里演员/角色仍是英文旧数据。
            try:
                if scraper_path.is_dir():
                    _is_show_dir = (scraper_path / "tvshow.nfo").exists() or any(
                        _c.is_dir() and re.match(r"^season\s*\d+$", _c.name, re.I)
                        for _c in scraper_path.iterdir()
                    )
                    if _is_show_dir:
                        _tv_type = mtype or MediaType.TV
                        _tv_item = (scraper_path, _tv_type,
                                    LibraryScraperEnhance._target_dir, None, None)
                        if not self.__contains_scrape_item(scraper_paths, _tv_item):
                            logger.info(f"发现刮削目标：{scraper_path}｜{_tv_type.value}｜目录")
                            scraper_paths.append(_tv_item)
            except Exception as err:
                logger.debug(f"电视剧目录目标检测失败 {scraper_path}：{err}")
            audio_exts = self.__audio_exts()
            files = SystemUtils.list_files(scraper_path, settings.RMT_MEDIAEXT)
            for file_path in files:
                if self._event.is_set():
                    logger.info("媒体库刮削增强服务停止")
                    return
                if file_path.suffix.lower() in audio_exts:
                    continue
                if self.__is_music_path(file_path=file_path, scraper_path=scraper_path):
                    music_album = file_path.parent
                    if music_album not in music_album_dirs:
                        music_album_dirs.append(music_album)
                    continue
                if self.__is_trickplay_path(file_path):
                    continue
                exclude_flag = False
                for exclude_path in exclude_paths:
                    try:
                        if exclude_path and file_path.is_relative_to(Path(exclude_path)):
                            exclude_flag = True
                            break
                    except Exception:
                        continue
                if exclude_flag:
                    logger.debug(f"{file_path} 在排除目录中，跳过 ...")
                    continue
                if mtype and not self.__match_forced_type_path(
                        file_path=file_path,
                        scraper_path=scraper_path,
                        mtype=mtype
                ):
                    logger.debug(f"{file_path} 不属于强制指定的{mtype.value}目录，跳过 ...")
                    continue
                file_meta = MetaInfoPath(file_path)
                file_mtype = mtype
                if not file_mtype:
                    file_mtype = file_meta.type
                    if file_mtype == MediaType.UNKNOWN:
                        file_mtype = self.__infer_type_from_path(file_path=file_path, scraper_path=scraper_path)
                scraper_item = self.__get_scrape_item(
                    file_path=file_path,
                    scraper_path=scraper_path,
                    mtype=file_mtype,
                    media_source=file_meta.media_source,
                    media_id=file_meta.media_id,
                )
                if scraper_item and not self.__contains_scrape_item(scraper_paths, scraper_item):
                    _mt = getattr(scraper_item[1], "value", "") or ""
                    _tt = {"dir": "目录", "file": "文件"}.get(str(scraper_item[2]), "")
                    logger.info(f"发现刮削目标：{scraper_item[0]}｜{_mt}｜{_tt}")
                    scraper_paths.append(scraper_item)
        if scraper_paths:
            _batch_start = self.__full_batch_start(mode)
            _done_cnt = 0
            _pending = []
            for item in scraper_paths:
                if _batch_start is not None and self.__is_full_target_done(item[0], _batch_start):
                    _done_cnt += 1
                    continue
                _pending.append(item)
            _workers = max(1, min(int(getattr(self, "_scrape_workers", 4) or 4), 8))
            logger.info(f"并发刮削启动：{_workers} 个线程，本批 {len(_pending)} 个目标")

            def _scrape_one(item):
                if self._event.is_set():
                    return
                _mt = getattr(item[1], "value", "") or ""
                logger.info(f"开始刮削目标：{item[0]}｜{_mt} ...")
                self.__scrape_path(
                    path=item[0],
                    mtype=item[1],
                    target_type=item[2],
                    media_source=item[3],
                    media_id=item[4],
                    mode=mode,
                )

            if _pending and not self._event.is_set():
                with ThreadPoolExecutor(max_workers=_workers) as _pool:
                    _futures = [_pool.submit(_scrape_one, _it) for _it in _pending]
                    for _future in as_completed(_futures):
                        try:
                            _future.result()
                        except Exception as _err:
                            logger.warn(f"并发刮削单项异常：{_err}")
            if _batch_start is not None:
                logger.info(f"全量断点：本批次跳过已完成目标 {_done_cnt} 个")
                if not self._event.is_set():
                    self.__clear_full_progress()
                else:
                    logger.info("全量被停止：保留断点状态，下次 full 自动续跑")
        else:
            logger.info("未发现需要刮削的目录")
        self.__scrape_music(mode=mode, album_dirs=music_album_dirs,
                            exclude_paths=exclude_paths)
    def __audio_exts(self) -> Tuple[str, ...]:
        """读取MP的音频扩展名设置；异常时用常见格式兜底。"""
        try:
            exts = getattr(settings, "RMT_AUDIOEXT", None)
            if exts:
                return tuple(exts)
        except Exception:
            pass
        return (".mp3", ".flac", ".m4a", ".aac", ".wav", ".ape", ".ogg", ".wma", ".dsf", ".dff")
    @staticmethod
    def __is_music_path(file_path: Path, scraper_path: Path) -> bool:
        """判断文件是否位于音乐分类目录（相对路径任一层含音乐关键词）。"""
        try:
            rel_parts = file_path.relative_to(scraper_path).parts
        except ValueError:
            rel_parts = file_path.parts
        return any(any(kw in str(part).lower() for kw in _MUSIC_DIR_KEYWORDS)
                   for part in rel_parts[:-1])
    def __scrape_music(self, mode: str, album_dirs: Optional[List[Path]] = None,
                       exclude_paths: Optional[List[str]] = None):
        """刮削音乐专辑目录：主遍历分流的音乐目录 + 真实音频文件兜底扫描。"""
        audio_exts = self.__audio_exts()
        found: List[Path] = list(album_dirs or [])
        for path in [p for p in str(self._scraper_paths or "").split("\n") if p]:
            base = Path(path.split("#")[0])
            if not base.exists():
                continue
            try:
                audio_files = SystemUtils.list_files(base, audio_exts)
            except Exception as err:
                logger.warn(f"音乐目录扫描失败 {path}：{err}")
                continue
            for audio_file in audio_files:
                if self._event.is_set():
                    return
                if self.__is_excluded(audio_file, exclude_paths or []):
                    continue
                if audio_file.parent not in found:
                    found.append(audio_file.parent)
        album_dirs_final: List[Path] = []
        for d in found:
            if self.__is_excluded(d, exclude_paths or []):
                continue
            if d not in album_dirs_final:
                album_dirs_final.append(d)
        if not album_dirs_final:
            return
        logger.info(f"发现音乐专辑目录 {len(album_dirs_final)} 个，开始刮削 ...")
        for album_dir in album_dirs_final:
            if self._event.is_set():
                logger.info("媒体库刮削增强服务停止")
                return
            try:
                self.__scrape_music_album(path=album_dir, mode=mode)
            except Exception as err:
                logger.warn(f"音乐专辑刮削失败 {album_dir}：{err}")
    def __is_excluded(self, file_path: Path, exclude_paths: List[str]) -> bool:
        for exclude_path in exclude_paths:
            try:
                if exclude_path and file_path.is_relative_to(Path(exclude_path)):
                    return True
            except Exception:
                continue
        return False
    def __music_nfo_ok(self, album_dir: Path) -> Tuple[bool, bool, bool]:
        """检查专辑目录内 nfo 是否存在/内容正常/含艺术家。返回 (存在, 有身份或内容正常, 有艺术家)。"""
        nfo_files = list(album_dir.glob("*.nfo"))
        if not nfo_files:
            return False, False, False
        for nfo_path in nfo_files:
            try:
                reader = NfoReader(nfo_path)
                has_identity = False
                for xpath in (
                    "musicbrainzid", "uniqueid[@type='MusicBrainz']", "uniqueid[@type='musicbrainz']",
                    "doubanid", "uniqueid[@type='Douban']", "uniqueid[@type='douban']",
                ):
                    value = reader.get_element_value(xpath)
                    if value and str(value).strip().casefold() not in {"none", "null", "nil", "undefined", "nan", ""}:
                        has_identity = True
                        break
                has_artist = False
                for xpath in ("albumartist", "artist", "artist/name"):
                    value = reader.get_element_value(xpath)
                    if value and str(value).strip():
                        has_artist = True
                        break
                return True, has_identity or True, has_artist
            except Exception:
                continue
        return True, False, False
    @staticmethod
    def __has_cjk(text: str) -> bool:
        """含中日韩汉字（用于优先取中文名）。"""
        return bool(text) and bool(re.search(r"[\u4e00-\u9fff]", str(text)))
    @staticmethod
    def __same_artist_name(a: str, b: str) -> bool:
        """歌手名归一比对：允许标点/空格差异与中英文别名包含关系。"""
        if not a or not b:
            return False
        pattern = r"[\s\-\_'\.()\[\]（）·]+"
        na = re.sub(pattern, "", str(a)).casefold()
        nb = re.sub(pattern, "", str(b)).casefold()
        return bool(na) and bool(nb) and (na == nb or na in nb or nb in na)
    def __music_effective_source(self, explicit: str) -> str:
        """显式选了源就用它；'跟随歌手来源'时取音乐歌手来源；none=不动。"""
        if explicit == "none":
            return "none"
        if explicit:
            return explicit
        return self._music_artist_source if self._music_artist_source in _MUSIC_SOURCES else ""
    def __music_artist_candidates(self, name: str):
        """按歌手名查 MusicBrainz 艺人候选（含别名与官方图）。"""
        try:
            from app.chain.musicbrainz import MusicBrainzChain
            return MusicBrainzChain().search_music_artist_aliases(name) or []
        except Exception as err:
            logger.warn(f"音乐歌手候选查询失败（{name}）：{err}")
            return []
    def __apply_music_name_source(self, mediainfo):
        """按音乐歌手名字来源，替换艺术家署名为中文别名。"""
        src = self.__music_effective_source(self._music_name_source)
        if src in ("", "none"):
            return
        names: List[str] = []
        for n in (list(mediainfo.artists or []) + [mediainfo.artist, mediainfo.album_artist]):
            if n and n not in names:
                names.append(n)
        if not names:
            return
        mapping = {}
        for name in names:
            chosen = None
            if src in ("DoubanMusic", "TheAudioDB"):
                pool = list(mediainfo.names or []) + list(mediainfo.artist_aliases or [])
                chosen = next((a for a in pool if a and self.__has_cjk(a)), None)
            elif src == "MusicBrainz":
                for cand in self.__music_artist_candidates(name):
                    pool = [getattr(cand, "name", None)] + list(getattr(cand, "aliases", None) or [])
                    if not any(self.__same_artist_name(name, p) for p in pool if p):
                        continue
                    chosen = next((a for a in pool if a and self.__has_cjk(a)), None)
                    if chosen:
                        break
            if chosen and chosen != name:
                mapping[name] = chosen
        if not mapping:
            return
        mediainfo.artists = [mapping.get(n, n) for n in (mediainfo.artists or [])]
        if mediainfo.artist:
            mediainfo.artist = mapping.get(mediainfo.artist, mediainfo.artist)
        if mediainfo.album_artist:
            mediainfo.album_artist = mapping.get(mediainfo.album_artist, mediainfo.album_artist)
        logger.info(f"音乐歌手名字来源 {src}：替换 {len(mapping)} 个名字")
    def __apply_music_avatar_source(self, mediainfo):
        """按音乐歌手头像来源，用艺人官方图补 Emby 人物头像。"""
        src = self.__music_effective_source(self._music_avatar_source)
        if src in ("", "none", "DoubanMusic"):
            return
        names: List[str] = []
        for n in (list(mediainfo.artists or []) + [mediainfo.artist, mediainfo.album_artist]):
            if n and n not in names:
                names.append(n)
        if not names:
            return
        services = self.service_infos() or {}
        if not services:
            logger.debug("音乐歌手头像来源：未配置媒体服务器，跳过")
            return
        mediaserver = next(iter(services.values()))
        changed = 0
        for name in names:
            try:
                url = None
                for cand in self.__music_artist_candidates(name):
                    pool = [getattr(cand, "name", None)] + list(getattr(cand, "aliases", None) or [])
                    if any(self.__same_artist_name(name, p) for p in pool if p):
                        url = getattr(cand, "image_url", None)
                        if url:
                            break
                if not url:
                    continue
                from urllib.parse import quote
                search_url = (
                    f"[HOST]/emby/Users/[USER]/Items?SearchTerm={quote(str(name))}"
                    f"&IncludeItemTypes=Person&Recursive=true&Limit=20&api_key=[APIKEY]"
                )
                res = mediaserver.instance.get_data(url=search_url)
                items = res.json().get("Items", []) if res and res.status_code == 200 else []
                person = next((it for it in items
                               if self.__same_artist_name(it.get("Name"), name)), None)
                if not person:
                    continue
                tag = self._download_and_set_avatar(
                    mediaserver, {"Id": person.get("Id"), "Name": person.get("Name")},
                    url, None, str(mediainfo.album or mediainfo.title or name), "MusicBrainz")
                if tag:
                    changed += 1
            except Exception as err:
                logger.warn(f"音乐歌手头像写入失败（{name}）：{err}")
        if changed:
            logger.info(f"音乐歌手头像来源 MusicBrainz：更新 {changed} 个")
    def __scrape_music_album(self, path: Path, mode: str = "incr"):
        """刮削一个音乐专辑目录（识别 → MusicInfo → scrape_metadata）。"""
        nfo_exists, nfo_ok, nfo_has_artist = self.__music_nfo_ok(path)
        if mode in ("full", "verify"):
            overwrite_this = nfo_exists and (not nfo_ok or not nfo_has_artist)
        else:
            overwrite_this = not nfo_exists
            if nfo_exists:
                logger.debug(f"音乐专辑已有元数据，跳过：{path}")
                return
        album_name = path.name
        artist_name = path.parent.name if path.parent and path.parent.name else ""
        contextual_meta = MetaMusic(
            org_string=f"{artist_name} {album_name}" if artist_name else album_name,
            title=album_name,
            album=album_name,
            artists=[artist_name] if artist_name else [],
            album_artist=artist_name or None,
        )
        music_src_name = self._music_artist_source or (
            self._main_source if self._main_source in _MUSIC_SOURCES else "")
        media_source = None
        if music_src_name:
            try:
                media_source = MediaSource(music_src_name)
            except Exception:
                media_source = None
        mediainfo = None
        try:
            _, identified = MediaChain().recognize_music_by_path(
                path=path, media_source=media_source, contextual_meta=contextual_meta)
            mediainfo = identified
        except Exception as err:
            logger.warn(f"音乐识别异常：{path} -> {err}")
        if not mediainfo:
            logger.warn(f"未识别到音乐信息：{path}")
            return
        try:
            self.__apply_music_name_source(mediainfo)
        except Exception as err:
            logger.warn(f"音乐歌手名字来源处理失败：{err}")
        audio_exts = self.__audio_exts()
        audio_files = []
        try:
            for audio_file in SystemUtils.list_files(path, audio_exts):
                audio_files.append(schemas.FileItem(
                    storage="local", type="file", path=str(audio_file),
                    name=audio_file.name, basename=audio_file.stem,
                    extension=audio_file.suffix[1:],
                    modify_time=audio_file.stat().st_mtime,
                ))
        except Exception as err:
            logger.warn(f"音乐音频文件收集失败：{err}")
        item_path = str(path).replace("\\", "/") + "/"
        music_chain = _LibraryScrapingEnhanceChain()
        music_chain.scrape_music_metadata(
            fileitem=schemas.FileItem(
                storage="local", type="dir", path=item_path,
                name=path.name, basename=path.stem,
                modify_time=path.stat().st_mtime,
            ),
            mediainfo=mediainfo,
            audio_files=audio_files or None,
            overwrite=overwrite_this,
        )
        try:
            self.__apply_music_avatar_source(mediainfo)
        except Exception as err:
            logger.warn(f"音乐歌手头像来源处理失败：{err}")
        if overwrite_this and hasattr(self, "_scraped_paths"):
            with self._scrape_state_lock:
                self.__acceptance_clear_dir(path)
                self._scraped_paths.append(str(path))
        logger.info(f"{path} 音乐刮削完成（覆盖={overwrite_this}）")
    @staticmethod
    def __is_trickplay_path(path: Path) -> bool:
        """按目录路径分量排除 Jellyfin 预览缓存及其子目录，保留同名媒体文件。"""
        return any(parent.name.lower().endswith(".trickplay") for parent in path.parents) or (
            path.name.lower().endswith(".trickplay") and path.is_dir()
        )
    @staticmethod
    def __get_scrape_item(
            file_path: Path,
            scraper_path: Path,
            mtype: MediaType,
            media_source: Optional[MediaSource] = None,
            media_id: Optional[str] = None,
    ) -> Optional[Tuple[Path, MediaType, str, Optional[MediaSource], Optional[str]]]:
        """根据扫描根目录和重命名格式，计算真正需要刮削的媒体目录。"""
        if not file_path or not scraper_path or not mtype:
            return None
        if LibraryScraperEnhance.__is_trickplay_path(file_path):
            return None
        rename_format = settings.TV_RENAME_FORMAT if mtype == MediaType.TV else settings.MOVIE_RENAME_FORMAT
        rename_format_level = len(rename_format.strip("/").split("/")) - 1
        try:
            relative_path = file_path.relative_to(scraper_path)
        except ValueError:
            relative_path = Path(file_path.name)
        if rename_format_level >= 1:
            relative_parts = Path(relative_path).parts
            if len(relative_parts) > rename_format_level:
                media_path = scraper_path.joinpath(*relative_parts[:-rename_format_level])
                # 一级分类目录不是作品目录：防止整个分类被误识别成一部剧刮削并写错元数据
                if media_path.parent == scraper_path:
                    try:
                        _children = list(media_path.iterdir())
                        _direct_media = any(
                            c.is_file() and c.suffix.lower() in (
                                ".strm", ".mp4", ".mkv", ".iso", ".ts",
                                ".avi", ".mov", ".wmv", ".rmvb")
                            for c in _children
                        )
                        _season_dir = any(
                            c.is_dir() and re.match(r"^season\s*\d+$", c.name, re.I)
                            for c in _children
                        )
                    except OSError:
                        _direct_media = _season_dir = False
                    if not _direct_media and not _season_dir:
                        return file_path, mtype, LibraryScraperEnhance._target_file, media_source, media_id
                return media_path, mtype, LibraryScraperEnhance._target_dir, media_source, media_id
        return file_path, mtype, LibraryScraperEnhance._target_file, media_source, media_id
    @staticmethod
    def __contains_scrape_item(
            scraper_paths: List[Tuple[Path, MediaType, str, Optional[MediaSource], Optional[str]]],
            scraper_item: Tuple[Path, MediaType, str, Optional[MediaSource], Optional[str]],
    ) -> bool:
        """同一目标只刮削一次。"""
        return any(item[:3] == scraper_item[:3] for item in scraper_paths)
    @staticmethod
    def __match_forced_type_path(file_path: Path, scraper_path: Path, mtype: MediaType) -> bool:
        """强制指定媒体类型时，只处理匹配类型的目录。"""
        if mtype not in (MediaType.MOVIE, MediaType.TV):
            return True
        try:
            relative_parts = file_path.relative_to(scraper_path).parts
        except ValueError:
            return True
        media_type_parts = {MediaType.MOVIE.value, MediaType.TV.value}.intersection(relative_parts)
        return not media_type_parts or mtype.value in media_type_parts
    @staticmethod
    def __infer_type_from_path(file_path: Path, scraper_path: Path) -> MediaType:
        """文件名无法识别类型时，按目录结构推断媒体类型。"""
        try:
            parts = [str(p).lower() for p in file_path.relative_to(scraper_path).parts[:-1]]
        except ValueError:
            parts = [str(p).lower() for p in file_path.parts[:-1]]
        layer_text = "/".join(parts)
        if any(w in layer_text for w in ("电视剧", "连续剧", "剧集", "剧", "tv", "series")):
            return MediaType.TV
        if any(w in layer_text for w in ("电影", "影片", "movie", "film")):
            return MediaType.MOVIE
        if any(re.match(r"season\s*\d+", p) for p in parts):
            return MediaType.TV
        return MediaType.MOVIE
    def __scrape_path(
            self,
            path: Path,
            mtype: MediaType,
            target_type: str = _target_dir,
            media_source: Optional[MediaSource] = None,
            media_id: Optional[str] = None,
            mode: str = "incr",
    ):
        """刮削一个媒体目录或媒体文件。"""
        if self.__is_trickplay_path(path):
            return
        media_source, media_id = resolve_media_identity(
            media_source=media_source,
            media_id=media_id,
        )
        media_source, media_id = self.__normalize_media_identity(media_source, media_id)
        nfo_candidates = []
        if target_type == self._target_file:
            nfo_candidates.append(path.with_suffix(".nfo"))
        elif mtype == MediaType.MOVIE:
            nfo_candidates.extend((path / "movie.nfo", path / (path.stem + ".nfo")))
        else:
            nfo_candidates.append(path / "tvshow.nfo")
        nfo_exists = False
        nfo_has_identity = False
        nfo_content_ok = True
        nfo_has_actors = False
        nfo_actor_latin = False
        nfo_actor_incomplete = False
        # 旧版 NFO 的演员常见两种异常：英文姓名/角色；或只有零星客串（如分集仅
        # 1 个 guest star、缺整部剧主演）。没有插件中文完整标记且人数低于阈值按
        # 异常处理，补齐中文完整演员并写入标记；打过标记的正常 NFO 不再重复处理。
        _actor_min = 3 if (target_type == self._target_file and mtype == MediaType.TV) else 5
        for nfo_path in nfo_candidates:
            if not nfo_path.exists():
                continue
            nfo_exists = True
            nfo_source, nfo_media_id, nfo_ok = self.__check_nfo_quality(nfo_path)
            nfo_content_ok = nfo_content_ok and nfo_ok
            _ai = self.__nfo_actor_info(nfo_path)
            if _ai.get("has"):
                nfo_has_actors = True
                if _ai.get("latin"):
                    nfo_actor_latin = True
                if not _ai.get("marker") and int(_ai.get("count") or 0) < _actor_min:
                    nfo_actor_incomplete = True
            if nfo_source:
                media_source, media_id = nfo_source, nfo_media_id
                nfo_has_identity = True
        nfo_actor_bad = nfo_has_actors and (nfo_actor_latin or nfo_actor_incomplete)
        nfo_problem = (not nfo_has_identity or not nfo_content_ok
                       or not nfo_has_actors or nfo_actor_bad)
        _img_was_ok = True
        if target_type == self._target_file:
            if mtype == MediaType.MOVIE:
                # 电影图片在所在目录（poster/fanart 等），不存在同茎 jpg
                _img_was_ok = any(
                    (path.parent / f"{_n}{_e}").exists()
                    for _n in ("poster", "fanart")
                    for _e in (".jpg", ".jpeg", ".png", ".webp")
                )
            else:
                _img_was_ok = any(
                    path.with_suffix(ext).exists()
                    for ext in (".jpg", ".jpeg", ".png", ".webp")
                )
        if mode == "full":
            overwrite_this = True
        else:
            overwrite_this = nfo_exists and nfo_problem
        year_fix = False
        # CMS 回写保护触发时：本地强制修复并照常回传/刷新，同目录 1 小时内第 3 次起 block 彻底跳过
        _cms_repair = False
        if target_type == self._target_dir and nfo_has_identity \
                and mtype != MediaType.MUSIC:
            if self.__nfo_year_conflict(path, mtype, media_source, media_id):
                year_fix = True
                overwrite_this = True
                with self._scrape_state_lock:
                    self._year_fix_count = getattr(self, "_year_fix_count", 0) + 1
                logger.warn(
                    f"⚠ 库内年份错配，自动重建：{path.name}"
                )
        if mode in ("incr", "verify") and not year_fix:
            if target_type == self._target_dir:
                _missing_media = nfo_problem
                if not _missing_media:
                    _missing_media = any(
                        not any((path / f"{_n}{_e}").exists()
                                for _e in (".jpg", ".jpeg", ".png", ".webp"))
                        for _n in ("poster", "fanart")
                    )
                if not _missing_media and mtype == MediaType.TV:
                    try:
                        for _sub in path.iterdir():
                            _sm = re.match(r"^season\s*(\d+)$", _sub.name, re.I) if _sub.is_dir() else None
                            if not _sm:
                                continue
                            _sn = int(_sm.group(1))
                            if any(path.glob(f"season{_sn:02d}-poster.*")) or \
                                    any(path.glob(f"season{_sn}-poster.*")):
                                continue
                            # 季海报也可能只存在于季目录内（poster.jpg / seasonNN-poster.*），
                            # 根目录没有 seasonNN-poster 不算缺图，否则每轮增量都会误判缺图
                            if _sub.is_dir() and (
                                    any(_sub.glob("poster.*"))
                                    or any(_sub.glob(f"season{_sn:02d}-poster.*"))
                                    or any(_sub.glob(f"season{_sn}-poster.*"))):
                                continue
                            _missing_media = True
                            break
                    except OSError:
                        pass
                if mode != "full":
                    _cms_action = self.__cms_guard_action(path, target_type)
                    if _cms_action == "block":
                        return
                    _cms_repair = _cms_action == "repair"
                if not _missing_media and not _cms_repair:
                    if mode == "incr" and (self.__dir_is_marked(path) or self.__accept_all_once()):
                        logger.info(f"目录在验收标记中，增量重新检测：{path.name}")
                    else:
                        return
                _snap_before = self.__dir_snapshot(path)
                self.__scrape_missing_files(
                    path=path, mtype=mtype, mode=mode,
                    include_bad=True, directory_target=True,
                    media_source=media_source, media_id=media_id,
                    replace_actors=nfo_actor_bad,
                    force_repair=_cms_repair,
                )
                _did_change = _snap_before != self.__dir_snapshot(path)
                if _did_change and hasattr(self, "_scraped_paths"):
                    # 只有真的写入了文件（补图/补NFO/修复）才刷新 Emby 并回传；
                    # 源站确实没有的图（如缺根目录季海报）不能每轮都算改动造成空转
                    with self._scrape_state_lock:
                        self.__acceptance_clear_dir(path)
                    self._scraped_paths.append(str(path))
                if _cms_repair:
                    # 本地修复后刷新指纹，下次增量不再把本次修复当成 CMS 覆盖
                    self.__cms_guard_record_dir(path)
                    self.__cms_guard_save(force=True)
                return
            for _ext in self._IMG_CONTENT_EXTS:
                _img = path.with_suffix(_ext)
                if _img.exists() and not self.__image_content_ok(_img):
                    try:
                        _img.unlink(missing_ok=True)
                        logger.warn(f"图片内容校验失败，已删除待重下：{_img.name}（{path.stem}）")
                    except OSError as err:
                        logger.warn(f"删除损坏图片失败：{_img} -> {err}")
            img_ok = any(
                path.with_suffix(ext).exists()
                for ext in (".jpg", ".jpeg", ".png", ".webp")
            )
            if not img_ok and target_type == self._target_file:
                if mtype == MediaType.MOVIE:
                    # 电影图片保存在目录内（poster/fanart），不看同茎图片
                    img_ok = any(
                        (path.parent / f"{_n}{_e}").exists()
                        for _n in ("poster", "fanart")
                        for _e in (".jpg", ".jpeg", ".png", ".webp")
                    )
                elif mtype == MediaType.TV and self.__noimg_is_marked(path):
                    # 远端确实没有分集图（TMDb 404）且已标记过：按图片齐全对待，
                    # 增量直接跳过，不再每轮反复请求 TMDb 404
                    img_ok = True
            if nfo_exists and img_ok:
                if nfo_content_ok and nfo_has_identity and nfo_has_actors and not nfo_actor_bad:
                    if mode == "incr" and (self.__dir_is_marked(path) or self.__accept_all_once()):
                        logger.info(f"目录在验收标记中，增量重新检测：{path}")
                    else:
                        logger.info(f"{'增量' if mode == 'incr' else '校验'}模式：NFO/图片齐全且中文演员完整，跳过：{path}")
                        return
            if mode != "full":
                _cms_action = self.__cms_guard_action(path, target_type)
                if _cms_action == "block":
                    return
                _cms_repair = _cms_action == "repair"
        if nfo_has_identity and not year_fix:
            logger.info(f"读取到本地 NFO 媒体身份：{media_source.value}:{media_id}")
            mediainfo = self.chain.recognize_media(
                media_source=media_source,
                media_id=str(media_id),
                mtype=mtype,
            )
            if not mediainfo and target_type == self._target_file \
                    and mtype == MediaType.TV:
                series_nfo = self.__find_series_nfo(path)
                if series_nfo:
                    s_source, s_id, s_ok = self.__check_nfo_quality(series_nfo)
                    if s_ok and s_source and s_id:
                        logger.info(f"单集身份识别失败，回退剧集 NFO：{s_source.value}:{s_id}")
                        mediainfo = self.chain.recognize_media(
                            media_source=s_source,
                            media_id=str(s_id),
                            mtype=MediaType.TV,
                        )
            if mediainfo and mtype != MediaType.MUSIC:
                _py = self.__path_year(path)
                if self.__year_mismatch(_py, getattr(mediainfo, "year", None)):
                    logger.warn(
                        f"NFO 身份年份不符：目录 {_py} vs NFO 指向 "
                        f"{getattr(mediainfo, 'title', '')}({getattr(mediainfo, 'year', None)})，"
                        f"改为重新识别"
                    )
                    meta = MetaInfoPath(path)
                    meta.type = mtype
                    mediainfo = self.__recognize_with_source(meta)
                    if mediainfo:
                        overwrite_this = True
                        year_fix = True
        else:
            meta = MetaInfoPath(path)
            meta.type = mtype
            mediainfo = self.__recognize_with_source(meta)
        if not mediainfo:
            if target_type == self._target_dir:
                self.__scrape_child_files(path=path, mtype=mtype, mode=mode)
                return
            logger.warn(f"未识别到媒体信息：{path}")
            return
        if not settings.SCRAP_FOLLOW_TMDB:
            transfer_history = TransferHistoryOper().get_by_media_identity(
                media_source=mediainfo.media_source,
                media_id=mediainfo.media_id,
                mtype=mediainfo.type.value,
            )
            if transfer_history:
                mediainfo.title = transfer_history.title
        self.__merge_actors(path=path, mtype=mtype, mediainfo=mediainfo)
        self.__localize_mediainfo_actors(mediainfo)
        self.chain.obtain_images(mediainfo)
        self.__prefer_zh_images(mediainfo)
        chain = _LibraryScrapingEnhanceChain()
        if mode in ("incr", "verify") and not year_fix:
            chain.missing_only = True
        item_path = str(path).replace("\\", "/")
        if target_type == self._target_dir:
            item_path = f"{item_path}/"
        # 增量/校验只有「缺失或有问题」才重写：占位/空白/坏 XML NFO 必须允许覆盖，
        # 已正常的 NFO 一律不动（missing_only 策略 + overwrite=False）。
        if _cms_repair:
            # 只有 NFO 确实缺失/损坏/演员异常才强制覆盖重写；NFO 正常只是图/附属文件
            # 被外部覆盖时按补缺策略重下缺失内容，避免覆盖掉正常中文 NFO
            _force_overwrite = bool(
                not nfo_exists or not nfo_content_ok or not nfo_has_identity
                or nfo_actor_bad or overwrite_this
            )
        else:
            _force_overwrite = overwrite_this if (
                mode not in ("incr", "verify")
                or year_fix
                or not nfo_content_ok
                or (nfo_exists and not nfo_has_identity)
            ) else False
        # 英文演员/演员不全/新写的 NFO：整块替换旧演员块（不重写其余元数据）
        chain.replace_actor_blocks = bool((nfo_actor_bad or not nfo_exists) and not _force_overwrite)
        chain.scrape_metadata(
            fileitem=schemas.FileItem(
                storage="local",
                type=target_type,
                path=item_path,
                name=path.name,
                basename=path.stem,
                extension=path.suffix[1:] if target_type == self._target_file else None,
                modify_time=path.stat().st_mtime,
            ),
            mediainfo=mediainfo,
            overwrite=_force_overwrite,
        )
        if target_type == self._target_file and mode in ("incr", "verify"):
            # 分集文件只有「确实写入了 NFO/演员或补到了图」才算改动；
            # 远端无图导致没补到图时不能再算改动，否则每轮都会刷新 Emby/回传空转
            _img_now_ok = any(
                path.with_suffix(ext).exists()
                for ext in (".jpg", ".jpeg", ".png", ".webp")
            )
            if mtype == MediaType.TV and not _img_now_ok:
                # 记下「远端确实没有分集图」，下一轮增量直接跳过，不再反复 404 空转
                self.__noimg_mark(path)
            _changed = (bool(overwrite_this) or _force_overwrite or nfo_actor_bad
                        or not nfo_exists or not nfo_content_ok or not nfo_has_identity
                        or (not _img_was_ok and _img_now_ok) or _cms_repair)
        else:
            _changed = bool(overwrite_this) or (
                mode in ("incr", "verify")
                and (target_type != self._target_dir or nfo_problem)
            ) or _force_overwrite or _cms_repair
        if _changed and hasattr(self, "_scraped_paths"):
            with self._scrape_state_lock:
                self.__acceptance_clear_dir(path)
                self._scraped_paths.append(str(path))
        if _cms_repair:
            _rep_dir = path if target_type == self._target_dir else path.parent
            self.__cms_guard_record_dir(_rep_dir)
            self.__cms_guard_save(force=True)
        logger.info(f"{path} 刮削完成（覆盖={_force_overwrite}）")
        if mode == "full" and target_type == self._target_dir and mtype == MediaType.TV:
            try:
                self.__ensure_tv_images(path, mediainfo, chain)
            except Exception as err:
                logger.warn(f"全量剧集补图异常：{path.name} -> {err}")
    def __ensure_tv_images(self, path: Path, mediainfo, chain):
        """全量覆盖式补齐剧集的季海报 + 单集缩略图。"""
        if not mediainfo or getattr(mediainfo, "type", None) != MediaType.TV:
            return
        import tempfile
        storage = StorageChain()
        def _write_img(dir_fi, data: bytes, content_type: str, target_name: str, tag: str) -> bool:
            suffix = ".png" if "png" in content_type else ".jpg"
            name = target_name if target_name.lower().endswith((".jpg", ".png")) else target_name + suffix
            tmp = None
            try:
                with tempfile.NamedTemporaryFile(delete=False, suffix=suffix) as tf:
                    tf.write(data)
                    tf.flush()
                    tmp = Path(tf.name)
                tmp.chmod(0o644)
                ok = self.__net_call(storage.upload_file, fileitem=dir_fi,
                                     path=tmp, new_name=name, tag=tag)
                return bool(ok)
            except Exception as err:
                logger.warn(f"{tag}写入异常：{name} -> {err}")
                return False
            finally:
                if tmp and tmp.exists():
                    try:
                        tmp.unlink()
                    except Exception:
                        pass
        def _dir_fi(p: Path):
            return schemas.FileItem(
                storage="local", type="dir",
                path=str(p).replace("\\", "/") + "/",
                name=p.name, basename=p.stem, modify_time=p.stat().st_mtime,
            )
        fb: Optional[Dict[str, Dict[int, str]]] = None  # TMDB 兜底图，首次缺图时懒加载
        for sub in sorted(path.iterdir()):
            if self._event.is_set():
                return
            if not sub.is_dir():
                continue
            sm = re.match(r"^season\s*(\d+)$", sub.name, re.I)
            if not sm:
                continue
            snum = int(sm.group(1))
            try:
                season_imgs = chain.metadata_img(mediainfo=mediainfo, season=snum)
            except Exception:
                season_imgs = {}
            img_url = None
            for key, val in (season_imgs or {}).items():
                km = re.match(r"^season0*(\d+)-poster(?:\.[a-z0-9]+)?$", str(key).lower())
                if km and int(km.group(1)) == snum and val:
                    img_url = val
                    break
            if not img_url:
                if fb is None:
                    fb = self._get_tmdb_fallback_images(mediainfo, self.__path_year(path), path)
                img_url = fb.get("posters", {}).get(snum)
            if not img_url:
                continue
            try:
                res = RequestUtils(timeout=30).get_res(str(img_url))
                if not res or res.status_code != 200 or not res.content:
                    logger.warn(f"全量季海报下载失败：{mediainfo.title} 第{snum}季")
                    continue
                ct = (res.headers.get("Content-Type") or "").split(";")[0].strip()
                if _write_img(_dir_fi(path), res.content, ct,
                              f"season{snum:02d}-poster", "全量季海报"):
                    logger.info(f"全量季海报已覆盖：{mediainfo.title} 第{snum}季")
            except Exception as err:
                logger.warn(f"全量季海报异常：{sub.name} -> {err}")
        media_exts = set(getattr(settings, "RMT_MEDIAEXT", None) or
                         {".strm", ".mp4", ".mkv", ".avi", ".mov", ".ts"})
        for sub in sorted(path.rglob("*")):
            if self._event.is_set():
                return
            if not sub.is_file() or sub.suffix.lower() not in media_exts:
                continue
            if self.__is_trickplay_path(sub):
                continue
            em = re.search(r"[Ss](\d{1,2})[Ee](\d{1,3})", sub.name)
            if not em:
                continue
            snum, epnum = int(em.group(1)), int(em.group(2))
            try:
                ep_imgs = chain.metadata_img(mediainfo=mediainfo, season=snum, episode=epnum)
            except Exception:
                ep_imgs = {}
            img_url = None
            stem_l = sub.stem.lower()
            for key, val in (ep_imgs or {}).items():
                kl = str(key).lower()
                if val and (kl.startswith("episode-thumb") or
                            kl == stem_l or kl == stem_l + "-thumb" or
                            Path(kl).stem == stem_l):
                    img_url = val
                    break
            if not img_url:
                if fb is None:
                    fb = self._get_tmdb_fallback_images(mediainfo, self.__path_year(path), path)
                img_url = fb.get("stills", {}).get(epnum)
            if not img_url:
                # 资料库兜底都没有：从视频抽帧补图，不保留网盘旧图
                frame, ct = self.__frame_from_video(sub)
                if frame and _write_img(_dir_fi(sub.parent), frame, ct, sub.stem, "全量分集缩略图"):
                    self.__frame_image_mark(sub.parent, sub.stem)
                    logger.info(f"全量分集缩略图已抽帧覆盖：{sub.name}")
                continue
            try:
                res = RequestUtils(timeout=30).get_res(str(img_url))
                if not res or res.status_code != 200 or not res.content:
                    logger.debug(f"全量分集缩略图无图：{sub.name}")
                    continue
                ct = (res.headers.get("Content-Type") or "").split(";")[0].strip()
                if _write_img(_dir_fi(sub.parent), res.content, ct, sub.stem, "全量分集缩略图"):
                    logger.info(f"全量分集缩略图已覆盖：{sub.name}")
            except Exception as err:
                logger.warn(f"全量分集缩略图异常：{sub.name} -> {err}")
    def _get_douban_aka_variants(self, title: str, year: Optional[str]) -> List[str]:
        """取豆瓣条目「又名」作为搜索候选（含外文名），供 TMDB 兜底搜索。"""
        out: List[str] = []
        try:
            s = self._doubanapi.search(title) or {}
            did = ""
            for it in (s.get("items") or []):
                t = it.get("target") or {}
                if year and str(t.get("year")) != str(year):
                    continue
                if self.sequence_matcher(t.get("title") or "", title) >= 0.8:
                    did = t.get("id")
                    break
            if not did:
                return out
            detail = self._doubanapi.tv_detail(did) or {}
            akas = [str(a).strip() for a in (detail.get("aka") or [])
                    if str(a).strip() and str(a).strip() != title]
            latin = [a for a in akas if re.search(r"[A-Za-z]", a)]
            others = [a for a in akas if a not in latin]
            out = (latin + others)[:6]
            if out:
                logger.info(f"<{title}> 取豆瓣又名候选：{out}")
        except Exception as err:
            logger.debug(f"豆瓣又名候选读取失败：{title} -> {err}")
        return out

    VIDEO_EXTS = {".mkv", ".mp4", ".avi", ".ts", ".mov", ".wmv", ".flv", ".m2ts"}

    def __frame_from_video(self, sub: Path) -> Tuple[bytes, str]:
        """资料库无分集图时，从视频抽一帧画面当分集图。
        支持本地视频与网盘直链，直接从管道取字节，不在 NAS 落临时文件。"""
        try:
            src = ""
            if sub.suffix.lower() == ".strm":
                text = (sub.read_text(encoding="utf-8", errors="ignore").strip()
                        .splitlines() or [""])[0].strip()
                if text.startswith("http"):
                    src = text
                elif text.startswith("/"):
                    p = Path(text)
                    if (p.suffix.lower() in self.VIDEO_EXTS and p.exists()
                            and p.stat().st_size >= 10 * 1024 * 1024):
                        src = str(p)
                if not src:
                    return b"", ""
            elif sub.suffix.lower() in self.VIDEO_EXTS and sub.exists() \
                    and sub.stat().st_size >= 10 * 1024 * 1024:
                src = str(sub)
            else:
                return b"", ""
            r = None
            for seek in ("300", "60"):
                try:
                    r = subprocess.run(
                        ["ffmpeg", "-loglevel", "error", "-ss", seek, "-i", src,
                         "-frames:v", "1", "-vf", "scale=640:-1", "-q:v", "3",
                         "-f", "mjpeg", "pipe:1"],
                        capture_output=True, timeout=180)
                except subprocess.TimeoutExpired:
                    continue
                if r.returncode == 0 and r.stdout:
                    logger.info(f"分集无图已从视频抽帧补图：{sub.stem}")
                    return r.stdout, "image/jpeg"
            logger.debug(f"分集抽帧失败：{sub.stem} -> {r.stderr[-100:] if r else ''}")
        except FileNotFoundError:
            logger.debug("未找到 ffmpeg，跳过分集抽帧")
        except Exception as err:
            logger.debug(f"分集抽帧异常：{sub.stem} -> {err}")
        return b"", ""
    def _get_tmdb_fallback_images(self, mediainfo, year: Optional[str],
                                  path: Optional[Path] = None) -> Dict[str, Dict[int, str]]:
        """TMDB 直连兜底：识别不到 TMDB 条目（如 IMDb 映射缺失的合并季剧集）时，
        用去季标记的标题搜索 TMDB、按年份匹配季，取回分集剧照与季海报。
        返回 {"stills": {集号: URL}, "posters": {季号: URL}}。"""
        out: Dict[str, Dict[int, str]] = {"stills": {}, "posters": {}}
        title = (getattr(mediainfo, "name", None) or getattr(mediainfo, "title", None) or "").strip()
        if not title or not getattr(settings, "TMDB_API_KEY", None):
            return out
        # 标题候选：识别名 -> 截断「-」后的中文名 -> 目录名（去年份），每个再派生去季/去数字变体
        variants = [title]
        if "-" in title:
            variants.append(title.split("-")[0].strip())
        if path is not None:
            dn = re.sub(r"[\s]*[(（].*?[)）]\s*$", "", Path(path).name).strip()
            if dn:
                variants.append(dn)
        qtitles: List[str] = []
        for v in variants:
            v1 = re.sub(r"[\s]*(第[一二三四五六七八九十百\d]+季|season\s*\d+|[ⅠⅡⅢⅣⅤⅥⅦⅧⅨⅩ]+)$",
                        "", v, flags=re.I).strip() or v
            v2 = re.sub(r"[\s]*\d+$", "", v1).strip() or v1
            qtitles.extend([v, v1, v2])
        qtitles = [q for q in dict.fromkeys(qtitles) if q]
        cache_key = f"{qtitles[0]}:{year or ''}"
        cached = self._tmdb_img_cache.get(cache_key)
        if cached is not None:
            return cached
        self._tmdb_img_cache[cache_key] = out
        try:
            from urllib.parse import quote
            ru = RequestUtils(timeout=15, headers={"Accept": "application/json"})
            def _get(url: str) -> dict:
                res = ru.get_res(url)
                return res.json() if res and res.status_code == 200 else {}
            def _resolve(qtitle: str) -> bool:
                search = _get(f"https://api.themoviedb.org/3/search/tv"
                              f"?api_key={settings.TMDB_API_KEY}&language=zh-CN&query={quote(qtitle)}")
                for cand in (search.get("results") or [])[:5]:
                    tid = cand.get("id")
                    if not tid:
                        continue
                    # 相似度同时对照查询词与原始标题：又名（外文名）查询时，
                    # 返回条目的中文名与查询词不相近，但与原始标题相近，需放行
                    cand_names = [str(cand.get("name") or ""), str(cand.get("original_name") or "")]
                    if not any(self.sequence_matcher(n, ref) >= 0.7
                               for n in cand_names for ref in (qtitle, title)):
                        continue
                    detail = _get(f"https://api.themoviedb.org/3/tv/{tid}"
                                  f"?api_key={settings.TMDB_API_KEY}&language=zh-CN")
                    # 按年份匹配季：优先完全同年，其次相差 1 年内取最接近的季
                    snum, best = None, 2
                    for s in (detail.get("seasons") or []):
                        sy = str(s.get("air_date") or "")[:4]
                        if not (sy.isdigit() and (s.get("episode_count") or 0) > 0):
                            continue
                        diff = abs(int(sy) - y) if y else 0
                        if diff < best:
                            snum, best = s.get("season_number"), diff
                    if snum is None:
                        continue
                    season_data = _get(f"https://api.themoviedb.org/3/tv/{tid}/season/{snum}"
                                       f"?api_key={settings.TMDB_API_KEY}&language=zh-CN")
                    for ep in (season_data.get("episodes") or []):
                        still = ep.get("still_path")
                        if ep.get("episode_number") is not None and still:
                            out["stills"][ep["episode_number"]] = f"https://image.tmdb.org/t/p/original{still}"
                    poster = season_data.get("poster_path")
                    if poster:
                        out["posters"][snum] = f"https://image.tmdb.org/t/p/original{poster}"
                    if out["stills"]:
                        logger.info(f"<{title}> TMDB 直连兜底解析成功：条目 {tid} 第{snum}季，"
                                    f"{len(out['stills'])} 集剧照")
                        return True
                return False
            def _try_variants(qlist: List[str]) -> bool:
                for qtitle in qlist:
                    if _resolve(qtitle):
                        return True
                return False
            # 先用现有候选搜，全部失败再取豆瓣「又名」（含外文名）搜
            y = int(year) if year and str(year).isdigit() else None
            if not _try_variants(qtitles):
                _try_variants(self._get_douban_aka_variants(title, year))
            if not out["stills"]:
                logger.debug(f"<{title}> TMDB 直连兜底未解析到分集图")
        except Exception as err:
            logger.warning(f"<{title}> TMDB 直连兜底异常：{err}")
        self._tmdb_img_cache[cache_key] = out
        return out
    @staticmethod
    def __path_year(path: Path) -> Optional[str]:
        """从目录/文件名中提取年份（优先取 (YYYY) 形式，其次独立的 4 位年份）。"""
        try:
            text = path.name if path.is_dir() else path.stem
        except Exception:
            text = str(path)
        m = re.search(r'[(（]\s*(19|20)\d{2}\s*[)）]', text)
        if m:
            return m.group(0).strip('()（） ')
        m = re.search(r'\b(19|20)\d{2}\b', text)
        if m:
            return m.group(0)
        return None
    @staticmethod
    def __year_mismatch(meta_year, info_year) -> bool:
        """判断识别结果年份是否与目录/文件名年份明显不符（相差 >1 年视为不符）。"""
        if not meta_year or not info_year:
            return False
        try:
            return abs(int(meta_year) - int(info_year)) > 1
        except (ValueError, TypeError):
            return False
    def __nfo_year_conflict(self, path: Path, mtype: MediaType,
                            media_source, media_id) -> bool:
        """判断库内已有 NFO 身份指向的版本年份是否与目录年份不符。"""
        if mtype == MediaType.MUSIC or not (media_source and media_id):
            return False
        # 剧集按季分开显示：目录年份就是该季首播年，属于用户维护的展示结构。
        # 资料库用整剧 ID 只会指向首季年份，强制纠正会破坏分季结构并让网盘镜像不同步。
        # 因此剧集一律以目录年份为准，不做年份强制纠正；电影场景保留该纠正。
        if mtype == MediaType.TV:
            return False
        meta_year = self.__path_year(path)
        if not meta_year:
            return False
        try:
            mi = self.chain.recognize_media(
                media_source=media_source, media_id=str(media_id), mtype=mtype)
        except Exception as err:
            logger.debug(f"年份体检识别异常：{path.name} -> {err}")
            return False
        if not mi:
            return False
        if self.__year_mismatch(meta_year, getattr(mi, "year", None)):
            logger.info(
                f"年份体检不符：{path.name}（目录 {meta_year}）"
                f" vs NFO {getattr(mi, 'title', '')}"
                f"({getattr(mi, 'year', None)})"
            )
            return True
        return False
    def __recognize_retry(self, meta, media_source=None, tag=""):
        """识别重试包装：TMDB 短时限流会返回 "resource you requested could not be found"，"""
        def _call(src=None):
            if src is not None:
                return self.chain.recognize_media(meta=meta, media_source=src)
            return self.chain.recognize_media(meta=meta)
        err = None
        delays = (5, 10, 20)
        for attempt in range(len(delays) + 1):
            try:
                result = _call(media_source)
                if result:
                    return result
                return None
            except Exception as ex:
                err = ex
                msg = str(ex).lower()
                limited = any(k in msg for k in (
                    "resource you requested", "could not be found", "770004",
                    "访问上限", "too many", "rate limit", "ratelimit", "429", "timeout", "timed out",
                ))
                if limited and attempt < len(delays):
                    wait = delays[attempt]
                    logger.debug(
                        f"识别限流/超时，第 {attempt+1} 次重试前冷却 {wait}s："
                        f"{tag or getattr(meta,'name','')}"
                    )
                    self.__mirror_sleep(wait)
                    continue
                break
        if err:
            logger.debug(f"识别最终失败：{tag or getattr(meta,'name','')} -> {err}")
        return None
    def __recognize_with_source(self, meta):
        """按配置主数据源识别，并做年份校验："""
        meta_year = getattr(meta, "year", None)
        title = getattr(meta, "name", None) or getattr(meta, "title", None) or ""
        tried: List[Any] = []
        def _check(mi, src_name):
            if not mi:
                return False
            info_year = getattr(mi, "year", None)
            if self.__year_mismatch(meta_year, info_year):
                logger.warn(
                    f"识别年份不符：{title}（目录年份 {meta_year}）→ {src_name} 返回 "
                    f"{getattr(mi, 'title', '')}({info_year})，换源重试"
                )
                tried.append((src_name, getattr(mi, "title", ""), info_year))
                return False
            return True
        if self._main_source:
            src = self.__source_enum(self._main_source)
            if src:
                try:
                    mediainfo = self.__recognize_retry(meta, src, tag=self._main_source)
                    if _check(mediainfo, self._main_source):
                        return mediainfo
                    if not mediainfo:
                        logger.info(f"主数据源 {self._main_source} 未识别到，回落自动识别")
                except Exception as err:
                    logger.warn(f"指定数据源识别异常，回落自动识别：{err}")
        try:
            mediainfo = self.__recognize_retry(meta, tag="自动")
            if _check(mediainfo, "自动"):
                return mediainfo
        except Exception as err:
            logger.warn(f"自动识别异常：{err}")
        for name in ("TMDB", "Douban", "Bangumi", "AniList"):
            if self._main_source == name:
                continue
            src = self.__source_enum(name)
            if not src:
                continue
            try:
                mediainfo = self.__recognize_retry(meta, src, tag=name)
                if _check(mediainfo, name):
                    logger.info(f"年份校验通过：{title} 由 {name} 源识别为 "
                                f"{getattr(mediainfo, 'title', '')}({getattr(mediainfo, 'year', None)})")
                    return mediainfo
            except Exception as err:
                logger.debug(f"{name} 源识别异常：{err}")
                continue
        if tried:
            logger.warning(
                f"⚠ 识别年份全部不符（目录年份 {meta_year}）：{title}；"
                f"已尝试 {[t[0] for t in tried]}，跳过刮削以避免写入错误版本"
            )
        return None
    def __merge_actors(self, path: Path, mtype: MediaType, mediainfo):
        """演员来源：按配置的数据源替换NFO演职员（影视专用；音乐走歌手来源）。"""
        if mtype == MediaType.MUSIC:
            return
        if not self._actor_source or self._actor_source == self._main_source:
            return
        if getattr(mediainfo, "media_source", None) == self.__source_enum(self._actor_source):
            return
        actor_src = self.__source_enum(self._actor_source)
        if not actor_src:
            return
        try:
            meta = MetaInfoPath(path)
            meta.type = mtype
            meta.name = mediainfo.title or meta.name
            actor_media = self.chain.recognize_media(meta=meta, media_source=actor_src)
            if actor_media and getattr(actor_media, "actors", None):
                mediainfo.actors = actor_media.actors
                logger.info(f"演员已合并 {self._actor_source} 信息：{mediainfo.title}（{len(actor_media.actors)}人）")
            else:
                logger.info(f"{self._actor_source} 未匹配到演员信息，保留主源演员：{mediainfo.title}")
        except Exception as err:
            logger.warn(f"演员合并失败，保留主源演员：{err}")
    @staticmethod
    def __set_actor_field(actor, field: str, value: str) -> None:
        """给 mediainfo.actors 的条目写字段（兼容 dict / pydantic 对象、只读模型）。"""
        try:
            if isinstance(actor, dict):
                actor[field] = value
            else:
                setattr(actor, field, value)
        except Exception:
            try:
                object.__setattr__(actor, field, value)
            except Exception:
                pass
    def __localize_mediainfo_actors(self, mediainfo) -> None:
        """刮削期演员中文化：把 mediainfo.actors 里的英文姓名/角色名就地换成中文，"""
        actors = getattr(mediainfo, "actors", None) or []
        if not actors:
            return
        mtype = getattr(mediainfo, "type", None)
        title = str(getattr(mediainfo, "title", "") or "").strip()
        year = getattr(mediainfo, "year", None)
        douban_peoples: Dict[str, dict] = {}
        if title and mtype in (MediaType.MOVIE, MediaType.TV):
            # v3：旧版缓存可能只含主演不含配角，加版本号让旧缓存全部失效
            cache_key = f"scrapedouban:v3:{getattr(mtype, 'value', mtype)}:{title}:{year or ''}"
            cached = self._cache_get(cache_key)
            if isinstance(cached, dict):
                douban_peoples = cached
            else:
                try:
                    fake_info = {
                        "Name": title,
                        "PremiereDate": f"{year}-01-01" if year else "",
                        "ProviderIds": {},
                    }
                    _dinfo = self._get_douban_info(mtype, fake_info, None) or {}
                    bp: Dict[str, dict] = {}
                    _cnt = 0
                    for person in (_dinfo.get("actors") or []) + (_dinfo.get("directors") or []):
                        pname = person.get("name")
                        if not pname:
                            continue
                        bp.setdefault(pname, person)
                        _cnt += 1
                        if person.get("latin_name"):
                            bp.setdefault(person["latin_name"], person)
                    # 自带接口为主；返回人数少于 total 说明接口截断了数据，用移动端接口补齐缺失演员
                    _total = _dinfo.get("total")
                    if not bp or (isinstance(_total, int) and _total > _cnt):
                        mobile = self._get_douban_mobile_celebrities(title, str(year or ""), mtype)
                        if mobile:
                            for _n, _p in mobile.items():
                                bp.setdefault(_n, _p)
                    douban_peoples = bp
                    if bp:
                        self._cache.set(cache_key, bp, None, self._region)
                except Exception as err:
                    logger.warning(f"刮削演员中文化取豆瓣演职表失败：{title} -> {err}")
                    douban_peoples = {}
        pending: List[tuple] = []
        to_translate: List[str] = []
        for actor in actors:
            is_dict = isinstance(actor, dict)
            if is_dict:
                actor_name = str(actor.get("name") or "").strip()
                role_field = "character" if actor.get("character") not in (None, "") else "role"
                raw_pid = actor.get("id")
            else:
                actor_name = str(getattr(actor, "name", "") or "").strip()
                role_field = "character" if getattr(actor, "character", None) not in (None, "") else "role"
                raw_pid = getattr(actor, "id", None)
            # 优先级：TMDb 中文别名第一 → 豆瓣演职表第二 → LLM 兜底
            tmdb_pid = str(raw_pid).strip() if raw_pid not in (None, "") else ""
            if not tmdb_pid.isdigit():
                tmdb_pid = ""
            aliases: List[str] = []
            if tmdb_pid:
                try:
                    aliases = self._get_person_aliases(tmdb_pid)
                except Exception:
                    aliases = []
            cn_alias = (self._pick_zh_alias(aliases, actor_name)
                        if re.search(r"[A-Za-z]{2,}", actor_name) else None)
            matched = None
            for cand in [actor_name, cn_alias] + list(aliases):
                if cand and douban_peoples.get(cand):
                    matched = douban_peoples.get(cand)
                    break
            for field, prefix in (("name", "namecn"), (role_field, "rolecn")):
                val = actor.get(field) if is_dict else getattr(actor, field, None)
                text = str(val or "").strip()
                if not text:
                    continue
                if field == "name" and cn_alias and cn_alias != text:
                    self.__set_actor_field(actor, field, cn_alias)
                    self._cache.set(f"{prefix}:{text}", cn_alias, None, self._region)
                    continue
                if matched:
                    cn = str(
                        matched.get("name") if field == "name"
                        else self._clean_role(matched.get("character")) or ""
                    ).strip()
                    if cn and StringUtils.is_chinese(cn):
                        if field == "name":
                            # 姓名：已是中文时不动，避免简繁/别名来回改
                            if not StringUtils.is_chinese(text) and cn != text:
                                self.__set_actor_field(actor, field, cn)
                                self._cache.set(f"{prefix}:{text}", cn, None, self._region)
                                continue
                        else:
                            # 角色名：全量统一覆盖（不管当前值同不同），增量同名跳过、不同覆盖
                            if self._run_mode == "full" or cn != text:
                                self.__set_actor_field(actor, field, cn)
                                self._cache.set(f"{prefix}:{text}", cn, None, self._region)
                                continue
                if not re.search(r"[A-Za-z]{2,}", text):
                    continue
                cached_cn = self._cache_get(f"{prefix}:{text}")
                if cached_cn and StringUtils.is_chinese(cached_cn) \
                        and not self._has_latin_words(cached_cn):
                    if prefix == "rolecn":
                        cached_cn = self._clean_role(cached_cn)
                    self.__set_actor_field(actor, field, cached_cn)
                    continue
                pending.append((actor, field, text, prefix))
                if text not in to_translate:
                    to_translate.append(text)
        if not pending:
            return
        translated = self._llm_translate_batch(to_translate)
        if not translated:
            return
        for actor, field, text, prefix in pending:
            cn = (translated.get(text) or "").strip().strip("。 ")
            if prefix == "rolecn":
                cn = self._clean_role(cn)
            if not cn or cn == text or not StringUtils.is_chinese(cn) \
                    or self._has_latin_words(cn):
                continue
            self.__set_actor_field(actor, field, cn)
            self._cache.set(f"{prefix}:{text}", cn, None, self._region)
            logger.info(f"刮削演员 <{text}> 用 LLM 翻译为 <{cn}>")
    def __prefer_zh_images(self, mediainfo):
        """TMDB 图片优先中文：MP 原生逻辑海报/logo 已按语言优先，但背景图未按语言选择。"""
        if not TmdbApi or not mediainfo:
            return
        try:
            if not getattr(mediainfo, "tmdb_id", None):
                return
            tmdb = TmdbApi()
            if mediainfo.type == MediaType.MOVIE:
                images = tmdb.get_movie_images(
                    mediainfo.tmdb_id, original_language=mediainfo.original_language)
            else:
                images = tmdb.get_tv_images(
                    mediainfo.tmdb_id, original_language=mediainfo.original_language)
            if not images:
                return
            if isinstance(images, list):
                images = images[0]
            work_is_zh = self.__tmdb_work_is_zh(
                tmdb, mediainfo.tmdb_id, mediainfo.type != MediaType.MOVIE)
            def zh_best(items, min_width=0):
                """复用 pick_zh_image：强信号(语言+中文地区)优先，作品是中文作品时
                再放宽到空字段图。实测 iso_639_1 不可靠（默杀 46 张全标 zh 含英文版），
                地区才是官方中文海报强信号。"""
                item = LibraryScraperEnhance.pick_zh_image(items, min_width)
                if not item and work_is_zh:
                    item = LibraryScraperEnhance.pick_zh_image(
                        items, min_width, allow_unknown=True)
                return item
            def full_url(file_path):
                return f"https://{settings.TMDB_IMAGE_DOMAIN}/t/p/original{file_path}"
            for attr, key, min_w in (("poster_path", "posters", 0),
                                     ("backdrop_path", "backdrops", 0),
                                     ("logo_path", "logos", 0)):
                item = zh_best(images.get(key), min_w)
                if not item:
                    continue
                file_path = item.get("file_path")
                if file_path and getattr(mediainfo, attr, None) != full_url(file_path):
                    setattr(mediainfo, attr, full_url(file_path))
                    if attr == "logo_path":
                        iso = str(item.get("iso_639_1") or "").strip().lower()
                        region = str(item.get("iso_3166_1") or "").strip().upper()
                        mediainfo.logo_language = f"{iso}-{region}" if iso and region else (iso or None)
                    logger.info(f"图片已优先选择中文版：{mediainfo.title}（{key}）")
        except Exception as err:
            logger.warn(f"图片中文优先处理失败，保持原结果：{err}")
    @staticmethod
    def pick_zh_image(items, min_width=0, allow_unknown=False):
        """从 TMDB 图片候选里挑中文图，按 信号强度 > 投票数 > 分辨率 > 均分 排序。"""
        zh_regions = ("CN", "HK", "TW", "MO", "SG", "MY")
        best, best_score = None, None
        for item in (items or []):
            iso = str(item.get("iso_639_1") or "").strip().lower()
            region = str(item.get("iso_3166_1") or "").strip().upper()
            if iso and iso not in ("zh", "cn"):
                continue
            if region and region not in zh_regions:
                continue
            if iso in ("zh", "cn") and region in zh_regions:
                tier = 2
            elif allow_unknown and (iso in ("zh", "cn") or region in zh_regions
                                    or (not iso and not region)):
                tier = 1
            else:
                continue
            width = int(item.get("width") or 0)
            if min_width and width and width < min_width:
                continue
            score = (tier, int(item.get("vote_count") or 0), width,
                     float(item.get("vote_average") or 0))
            if best_score is None or score > best_score:
                best, best_score = item, score
        return best
    def __tmdb_work_is_zh(self, tmdb, tmdb_id, is_tv: bool) -> bool:
        """用 TMDB 作品本身的 original_language / origin_country 判断是否为中文作品。"""
        if not tmdb_id or not str(tmdb_id).strip().isdigit():
            return False
        try:
            info = tmdb.get_info(MediaType.TV if is_tv else MediaType.MOVIE,
                                 int(tmdb_id))
            if hasattr(info, "model_dump"):
                info = info.model_dump()
            info = info or {}
            lang = str(info.get("original_language") or "").strip().lower()
            if lang in ("zh", "cn"):
                return True
            for c in (info.get("origin_country") or []):
                if str(c).strip().upper() in ("CN", "HK", "TW", "MO", "SG", "MY"):
                    return True
        except Exception as err:
            logger.debug(f"TMDB 作品语言判断失败 id={tmdb_id}: {err}")
        return False
    def __poster_fix_run(self):
        """海报中文修复模式：遍历媒体库目录，用新规则（zh+中文地区+高清）重选海报/背景，"""
        paths = [p for p in str(self._scraper_paths or "").split("\n") if p]
        exclude_paths = [x for x in str(self._exclude_paths or "").split("\n") if x]
        if TmdbApi is None:
            logger.warn("海报修复：TmdbApi 不可用，跳过")
            return
        tmdb = TmdbApi()
        fixed = skipped = 0
        changed_dirs: List[str] = []
        for root in paths:
            root_path = Path(root.split("#")[0]) if str(root).count("#") == 1 else Path(root)
            if not root_path.exists():
                continue
            if any(str(root_path).startswith(x.rstrip("/")) for x in exclude_paths):
                continue
            logger.info(f"海报修复：开始扫描 {root_path}")
            try:
                dirs = SystemUtils.list_files(root_path, [".nfo"])
            except Exception as err:
                logger.warn(f"海报修复：扫描失败 {root_path} -> {err}")
                continue
            media_dirs = []
            for nfo in dirs:
                d = nfo.parent
                if d in media_dirs:
                    continue
                if any(str(d).startswith(x.rstrip("/")) for x in exclude_paths):
                    continue
                media_dirs.append(d)
            for d in media_dirs:
                if self._event.is_set():
                    logger.info("海报修复已停止")
                    return
                try:
                    changed = self.__fix_dir_posters(tmdb, d)
                    if changed:
                        fixed += 1
                        changed_dirs.append(str(d))
                    else:
                        skipped += 1
                except Exception as err:
                    logger.warn(f"海报修复单目录异常，跳过：{d} -> {err}")
                    skipped += 1
        logger.info(f"海报中文修复完成：覆盖 {fixed} 个目录，保持原样 {skipped} 个")
        # 联动 Emby：本地图片改完后强制刷新这些条目，让 Emby 立刻显示中文图（否则仍读旧缓存）
        if changed_dirs and not self._event.is_set():
            logger.info(f"海报修复：联动 Emby 强制刷新 {len(changed_dirs)} 个改动目录")
            self.__emby_refresh_paths(changed_dirs, replace_all=True, enhance=False, force=True)
    def __fix_dir_posters(self, tmdb, d: Path) -> bool:
        """对单个媒体目录按新规则重选并覆盖海报/背景，返回是否有改动。"""
        nfo = next(iter(sorted(d.glob("*.nfo"))), None)
        if not nfo:
            return False
        reader = None
        try:
            reader = NfoReader(nfo)
        except Exception:
            pass
        tmdb_id = None
        imdb_id = None
        if reader:
            try:
                for xp in ("uniqueid[@type='tmdb']", "uniqueid[@type='Tmdb']", "tmdbid"):
                    tmdb_id = reader.get_element_value(xp)
                    if tmdb_id:
                        break
                for xp in ("uniqueid[@type='imdb']", "imdbid"):
                    imdb_id = reader.get_element_value(xp)
                    if imdb_id:
                        break
            except Exception:
                pass
        if not tmdb_id or not str(tmdb_id).strip().isdigit():
            tmdb_id = self.__tmdb_id_from_imdb(str(imdb_id or "").strip())
        try:
            head = nfo.read_text(encoding="utf-8", errors="replace")[:2000]
        except Exception:
            head = ""
        is_tv = ("<tvshow" in head) or bool(d.glob("season*"))
        title = d.name
        changed = False
        imgs = {}
        if tmdb_id and str(tmdb_id).strip().isdigit():
            try:
                imgs = (tmdb.get_tv_images(int(tmdb_id)) if is_tv
                        else tmdb.get_movie_images(int(tmdb_id)))
            except Exception:
                imgs = {}
        if hasattr(imgs, "model_dump"):
            imgs = imgs.model_dump()
        if isinstance(imgs, list):
            imgs = imgs[0] if imgs else {}
        imgs = imgs or {}
        poster = self.pick_zh_image(imgs.get("posters"), min_width=0)
        backdrop = self.pick_zh_image(imgs.get("backdrops"), min_width=0)
        if (not poster or not backdrop) and not self._event.is_set():
            if self.__tmdb_work_is_zh(tmdb, tmdb_id, is_tv):
                if not poster:
                    poster = self.pick_zh_image(imgs.get("posters"), min_width=0,
                                                allow_unknown=True)
                if not backdrop:
                    backdrop = self.pick_zh_image(imgs.get("backdrops"), min_width=0,
                                                  allow_unknown=True)
        if poster and poster.get("file_path"):
            url = f"https://{settings.TMDB_IMAGE_DOMAIN}/t/p/original{poster['file_path']}"
            if self.__overwrite_image(d / "poster.jpg", url, title, "poster"):
                changed = True
        if backdrop and backdrop.get("file_path"):
            url = f"https://{settings.TMDB_IMAGE_DOMAIN}/t/p/original{backdrop['file_path']}"
            for fn in ("backdrop.jpg", "fanart.jpg"):
                if self.__overwrite_image(d / fn, url, title, fn):
                    changed = True
        # 标志图中文优先：资料库有中文版才覆盖，没有保持原图
        logo = self.pick_zh_image(imgs.get("logos"), min_width=0)
        if logo and logo.get("file_path"):
            url = f"https://{settings.TMDB_IMAGE_DOMAIN}/t/p/original{logo['file_path']}"
            for fn in ("logo.png", "clearart.png"):
                f = d / fn
                if f.is_file() and self.__overwrite_image(f, url, title, fn):
                    changed = True
        if (not poster or not backdrop) and not self._event.is_set():
            douban = self.__douban_images(title, imdb_id, is_tv)
            if douban:
                if not poster and douban.get("poster_url"):
                    if self.__overwrite_image(d / "poster.jpg", douban["poster_url"],
                                              title, "poster(豆瓣)", douban=True):
                        changed = True
                if not backdrop and douban.get("backdrop_url"):
                    for fn in ("backdrop.jpg", "fanart.jpg"):
                        if self.__overwrite_image(d / fn, douban["backdrop_url"],
                                                  title, fn + "(豆瓣)", douban=True):
                            changed = True
        return changed
    def __douban_images(self, title: str, imdb_id: Optional[str],
                        is_tv: bool) -> Optional[Dict[str, str]]:
        """TMDB 无中文图时按片名查豆瓣海报/剧照，返回 {'poster_url','backdrop_url'}。"""
        api = self._doubanapi
        if not api:
            return None
        year = ""
        m = re.search(r"\((\d{4})\)", title)
        if m:
            year = m.group(1)
        clean_title = re.sub(r"\s*\(\d{4}.*?\)\s*$", "", title).strip()
        douban_id = None
        try:
            result = api.search(clean_title)
            best = None
            for item in (result or {}).get("items") or []:
                target = item.get("target") or {}
                t = target.get("title") or ""
                score = self.sequence_matcher(t, clean_title)
                if score < 0.8:
                    continue
                type_name = str(item.get("type_name") or "")
                want = "电视剧" if is_tv else "电影"
                if want in type_name:
                    score += 0.01
                if year and str(target.get("year") or "")[:4] == year:
                    score += 0.01
                if best is None or score > best[0]:
                    best = (score, str(target.get("id") or ""))
            if best and best[1]:
                douban_id = best[1]
        except Exception as err:
            logger.debug(f"海报豆瓣兜底：搜索失败 {title} -> {err}")
        if not douban_id:
            return None
        out: Dict[str, str] = {}
        try:
            detail = (api.tv_detail(douban_id) if is_tv
                      else api.movie_detail(douban_id))
            if detail:
                pic = detail.get("pic") or {}
                url = (detail.get("cover_url") or pic.get("large")
                       or pic.get("normal"))
                if url:
                    out["poster_url"] = url
        except Exception as err:
            logger.debug(f"海报豆瓣兜底：详情失败 {title} -> {err}")
        try:
            photos = (api.tv_photos(douban_id) if is_tv
                      else api.movie_photos(douban_id))
            items = (photos or {}).get("photos") or []
            if items:
                img = (items[0].get("image") or {})
                large = (img.get("large") or {})
                url = large.get("url") if isinstance(large, dict) else None
                if not url and isinstance(img, dict):
                    url = img.get("url")
                if url:
                    out["backdrop_url"] = url
        except Exception as err:
            logger.debug(f"海报豆瓣兜底：剧照失败 {title} -> {err}")
        if out:
            logger.info(f"海报豆瓣兜底命中：{title} -> 豆瓣 {douban_id}")
        return out or None
    def __tmdb_id_from_imdb(self, imdb_id: str) -> Optional[int]:
        """imdb 编号反查 TMDB 编号（NFO 无 tmdbid 时的兜底）"""
        if not imdb_id or not imdb_id.lower().startswith("tt"):
            return None
        api_key = getattr(settings, "TMDB_API_KEY", None)
        if not api_key:
            logger.warn("海报修复：TMDB_API_KEY 未配置，imdb 兜底不可用")
            return None
        try:
            url = (f"https://api.themoviedb.org/3/find/{imdb_id}"
                   f"?external_source=imdb_id&api_key={api_key}&language=zh-CN")
            res = RequestUtils(timeout=30).get_res(url)
            if not res or res.status_code != 200:
                logger.warn(f"海报修复：imdb 反查失败 {imdb_id}")
                return None
            data = res.json() or {}
            for key in ("movie_results", "tv_results"):
                items = data.get(key) or []
                if items and items[0].get("id"):
                    logger.info(f"海报修复：{imdb_id} 反查到 TMDB 编号 {items[0]['id']}")
                    return int(items[0]["id"])
            logger.warn(f"海报修复：imdb 反查无结果 {imdb_id}")
        except Exception as err:
            logger.warn(f"海报修复：imdb 反查异常 {imdb_id} -> {err}")
        return None
    def __overwrite_image(self, target: Path, url: str, title: str, label: str,
                          douban: bool = False) -> bool:
        """下载中文海报覆盖本地图片文件；下载失败或写入失败保持原文件不动。"""
        import tempfile
        try:
            referer = "https://movie.douban.com/" if (douban or "doubanio.com" in url) else None
            res = (RequestUtils(timeout=60, referer=referer).get_res(url)
                   if referer else RequestUtils(timeout=60).get_res(url))
            if not res or res.status_code != 200 or not res.content:
                logger.warn(f"海报修复下载失败：{title} {label}")
                return False
            data = res.content
            ctype = (res.headers.get("Content-Type") or "").split(";")[0].strip()
            suffix = ".png" if "png" in ctype else ".jpg"
            if "webp" in ctype or str(url).lower().endswith(".webp"):
                try:
                    from PIL import Image
                    import io as _io
                    _im = Image.open(_io.BytesIO(data)).convert("RGB")
                    _buf = _io.BytesIO()
                    _im.save(_buf, format="JPEG", quality=92)
                    data = _buf.getvalue()
                    suffix = ".jpg"
                except Exception as ew:
                    logger.warn(f"海报修复 webp 转换失败：{title} {label} -> {ew}")
                    return False
            tmp = None
            try:
                target.parent.mkdir(parents=True, exist_ok=True)
                final = target if suffix == ".jpg" else target.with_suffix(suffix)
                with tempfile.NamedTemporaryFile(delete=False, suffix=suffix,
                                                 dir=str(target.parent)) as tf:
                    tf.write(data)
                    tmp = Path(tf.name)
                tmp.replace(final)
                final.chmod(0o644)
                logger.info(f"海报修复：已覆盖 {title} -> {final.name}")
                return True
            finally:
                if tmp and tmp.exists():
                    try:
                        tmp.unlink()
                    except Exception:
                        pass
        except Exception as err:
            logger.warn(f"海报修复异常：{title} {label} -> {err}")
            return False
    def __name_repair_run(self, chained: bool = False):
        """串名修复模式：清理被别名兜底误改的人物实体与条目演职人员，之后由演员增强重建。"""
        if not chained and not self.__try_enter_mode("namerepair"):
            return
        try:
            self.__name_repair_impl()
        except Exception as err:
            logger.error(f"串名修复异常中止：{err}\n{traceback.format_exc()}")
        finally:
            if not chained:
                self.__leave_mode("namerepair")
    def __name_repair_log_data(self) -> Tuple[set, set]:
        """
        解析插件日志（含轮转文件），返回 (受影响作品名集合, 改名事件涉及的人名集合)
        """
        works: set = set()
        names: set = set()
        base = Path("/config/logs/plugins")
        if not base.exists():
            logger.warn("串名修复：找不到插件日志目录 /config/logs/plugins，将全库扫描")
            return works, names
        ren_re = re.compile(r"人员 <(.+?)> 实体改名为 <(.+?)>")
        ctx_re = re.compile(r"<(.+?)> (?:媒体|单集|季|系列|人员|演员)")
        cur = None
        for f in sorted(base.glob("libraryscraperenhance.log*")):
            try:
                text = f.read_text(encoding="utf-8", errors="replace")
            except Exception:
                continue
            for line in text.splitlines():
                m = ctx_re.search(line)
                if m and ("媒体元信息" in line or "演职" in line):
                    cur = m.group(1)
                m = ren_re.search(line)
                if m:
                    names.add(m.group(1).strip())
                    names.add(m.group(2).strip())
                    if cur:
                        works.add(re.split(r"[-–]", cur)[0].strip())
        logger.info(f"串名修复：日志解析到受影响作品 {len(works)} 部、改名涉及人名 {len(names)} 个")
        return works, names
    def __emby_api(self, mediaserver: ServiceInfo, url: str,
                   method: str = "get", data: Optional[str] = None):
        """对 Emby 发起原始请求；url 支持 [HOST]/[USER]/[APIKEY] 占位符"""
        host = (getattr(mediaserver.instance, "_host", None) or "").rstrip("/")
        apikey = getattr(mediaserver.instance, "_apikey", None)
        user = getattr(mediaserver.instance, "user", None)
        if not host or not apikey:
            logger.warn("串名修复：Emby 实例缺少 host/apikey，无法执行")
            return None
        url = (url.replace("[HOST]", host).replace("[APIKEY]", apikey)
                  .replace("[USER]", user or ""))
        if "api_key=" not in url and "X-Emby-Token" not in url:
            url = f"{url}{'&' if '?' in url else '?'}api_key={apikey}"
        try:
            import requests as _rq
            res = _rq.request(method.upper(), url, data=data,
                              headers={"Content-Type": "application/json"}, timeout=60)
            if res is not None and res.status_code >= 400:
                logger.warn(f"串名修复：Emby 返回 {res.status_code} -> {url[:120]}")
            return res
        except Exception as err:
            logger.warn(f"串名修复：Emby 请求失败 {method.upper()} {url[:120]} -> {err}")
            return None
    def __name_repair_impl(self):
        services = self.service_infos() or {}
        mediaserver = None
        for _, service in services.items():
            if (service.type or "").lower() == "emby":
                mediaserver = service
                break
        if mediaserver is None:
            logger.warn("串名修复：未找到 Emby 媒体服务器，跳过")
            return
        works, ren_names = self.__name_repair_log_data()
        persons = []
        start = 0
        while True:
            res = self.__emby_api(mediaserver,
                "[HOST]/emby/Persons?Recursive=true&Fields=ProviderIds"
                f"&StartIndex={start}&Limit=1000&EnableTotalRecordCount=true")
            if not res or res.status_code != 200:
                logger.warn("串名修复：获取人物实体失败，中止")
                return
            j = res.json() or {}
            items = j.get("Items") or []
            persons.extend(items)
            if not items or len(persons) >= (j.get("TotalRecordCount") or 0):
                break
            start += 1000
        logger.info(f"串名修复：人物实体共 {len(persons)} 个")
        def _norm(nm):
            return self._normalize_person_name(nm or "")
        def _tid(p):
            pr = p.get("ProviderIds") or {}
            return str(pr.get("Tmdb") or pr.get("tmdb") or "")
        by_tid: dict = {}
        by_name: dict = {}
        for p in persons:
            if _tid(p):
                by_tid.setdefault(_tid(p), []).append(p)
            by_name.setdefault(_norm(p.get("Name")), []).append(p)
        corrupt_ids: list = []
        for group in by_tid.values():
            if len(group) > 1 and any(p.get("Name") in ren_names for p in group):
                corrupt_ids += [p["Id"] for p in group]
        for nm, group in by_name.items():
            if nm and len(group) > 1 and any(p.get("Name") in ren_names for p in group):
                corrupt_ids += [p["Id"] for p in group if p["Id"] not in corrupt_ids]
        corrupt_ids = list(dict.fromkeys(corrupt_ids))
        logger.info(f"串名修复：判定损坏实体 {len(corrupt_ids)} 个")
        if self._event.is_set():
            logger.info("串名修复已停止")
            return
        target_items = []
        for wtype in ("Series", "Movie"):
            start = 0
            while True:
                res = self.__emby_api(mediaserver,
                    "[HOST]/emby/Items?Recursive=true&IncludeItemTypes=" + wtype
                    + f"&Fields=ProviderIds&StartIndex={start}&Limit=1000&EnableTotalRecordCount=true")
                j = (res.json() or {}) if res and res.status_code == 200 else {}
                items = j.get("Items") or []
                for it in items:
                    if it.get("Name") in works:
                        target_items.append(it)
                if not items or start + 1000 >= (j.get("TotalRecordCount") or 0):
                    break
                start += 1000
        logger.info(f"串名修复：命中受影响作品 {len(target_items)} 个")
        cleared = 0
        # 闭环备份：清空前存下每个条目的原始演员，重建后对账，空的用备份回滚，杜绝中断丢演员
        backup_key = f"namerepair_backup:{mediaserver.name}"
        backup = self._cache_get(backup_key, {}) or {}
        changed_backup = False
        for it in target_items:
            if self._event.is_set():
                logger.info("串名修复已停止")
                break
            wid = it.get("Id")
            sub_ids = [wid]
            if it.get("Type") == "Series":
                res = self.__emby_api(mediaserver,
                    f"[HOST]/emby/Shows/{wid}/Seasons?UserId=[USER]&Fields=People&Limit=500")
                if res and res.status_code == 200:
                    sub_ids += [s["Id"] for s in (res.json() or {}).get("Items") or []]
                res = self.__emby_api(mediaserver,
                    f"[HOST]/emby/Shows/{wid}/Episodes?UserId=[USER]&Fields=People&Limit=5000")
                if res and res.status_code == 200:
                    sub_ids += [e["Id"] for e in (res.json() or {}).get("Items") or []]
            for iid in sub_ids:
                if self._event.is_set():
                    break
                info_res = self.__emby_api(mediaserver,
                    "[HOST]/emby/Users/[USER]/Items/" + str(iid)
                    + "?Fields=ChannelMappingInfo&ExcludeFields=Chapters,MediaSources,MediaStreams,Subviews")
                if not info_res or info_res.status_code != 200:
                    continue
                info = info_res.json()
                if not info.get("People"):
                    continue
                # 只在首次备份：已是空的条目不覆盖已有备份，避免二次清空把备份写成空
                if str(iid) not in backup:
                    backup[str(iid)] = info.get("People")
                    changed_backup = True
                info["People"] = []
                upd = self.__emby_api(mediaserver,
                    f"[HOST]/emby/Items/{iid}?reqformat=json&api_key=[APIKEY]",
                    method="post", data=json.dumps(info))
                if upd and upd.status_code in (200, 204):
                    cleared += 1
                else:
                    logger.warn(f"串名修复：清空演职人员失败 <{info.get('Name')}> ({iid})")
        if changed_backup:
            self._cache.set(backup_key, backup, None, self._region)
        logger.info(f"串名修复：已清空演职人员条目 {cleared} 个")
        deleted = 0
        for pid in corrupt_ids:
            if self._event.is_set():
                logger.info("串名修复已停止")
                break
            res = self.__emby_api(mediaserver,
                f"[HOST]/emby/Items/{pid}?api_key=[APIKEY]", method="delete")
            if res and res.status_code in (200, 204):
                deleted += 1
            else:
                logger.warn(f"串名修复：删除实体失败 {pid}（HTTP {getattr(res, 'status_code', None)}）")
        logger.info(
            f"串名修复完成：清空 {cleared} 个条目演职人员，删除损坏实体 {deleted}/{len(corrupt_ids)}。"
            f"请随后触发演员增强重建。"
        )
    @staticmethod
    def __check_nfo_quality(nfo_path: Path) -> Tuple[Optional[MediaSource], Optional[str], bool]:
        """检查 NFO 质量。"""
        try:
            reader = NfoReader(nfo_path)
            source_xpaths = {
                MediaSource.TMDB: (
                    "uniqueid[@type='Tmdb']",
                    "uniqueid[@type='tmdb']",
                    "uniqueid[@type='TMDB']",
                    "tmdbid",
                ),
                MediaSource.IMDb: (
                    "uniqueid[@type='Imdb']",
                    "uniqueid[@type='imdb']",
                    "uniqueid[@type='IMDB']",
                    "imdbid",
                ),
                MediaSource.TVDB: (
                    "uniqueid[@type='Tvdb']",
                    "uniqueid[@type='tvdb']",
                    "uniqueid[@type='TVDB']",
                    "tvdbid",
                ),
                MediaSource.Douban: (
                    "uniqueid[@type='Douban']",
                    "uniqueid[@type='douban']",
                    "doubanid",
                ),
            }
            for source, xpaths in source_xpaths.items():
                for xpath in xpaths:
                    media_source, media_id = resolve_media_identity(
                        media_source=source,
                        media_id=reader.get_element_value(xpath),
                    )
                    media_source, media_id = LibraryScraperEnhance.__normalize_media_identity(
                        media_source, media_id)
                    if media_source:
                        return media_source, media_id, True
            return None, None, True
        except Exception as err:
            logger.warn(f"NFO 质量检查失败（视为空白/坏文件）：{nfo_path} -> {err}")
            return None, None, False
    @staticmethod
    def __find_series_nfo(file_path: Path) -> Optional[Path]:
        """从单集文件向上查找所属剧集的 tvshow.nfo（最多回溯 5 层）。"""
        cur = file_path.parent
        for _ in range(5):
            if cur is None or str(cur) in ("/", "."):
                break
            candidate = cur / "tvshow.nfo"
            if candidate.exists():
                return candidate
            cur = cur.parent
        return None
    _IMG_CONTENT_EXTS = (".jpg", ".jpeg", ".png", ".webp")
    @staticmethod
    def __image_content_ok(img_path: Path) -> bool:
        """图片内容校验：大小合理 + 文件头匹配扩展名 + PIL 结构验证。"""
        try:
            if img_path.stat().st_size < 1024:
                return False
            with open(img_path, "rb") as f:
                head = f.read(16)
        except OSError:
            return False
        ok_magic = (
            head[:2] == bytes((0xFF, 0xD8))
            or head[:4] == bytes((0x89, 0x50, 0x4E, 0x47))
            or (head[:4] == b"RIFF" and head[8:12] == b"WEBP")
            or head[:4] == b"GIF8"
        )
        if not ok_magic:
            return False
        try:
            from PIL import Image
            with Image.open(img_path) as im:
                im.verify()
            return True
        except Exception:
            return False
    def __purge_bad_images(self, directory: Path, recursive: bool = False) -> int:
        """删除目录内内容损坏的图片；删除后由补缺(MISSINGONLY)自动重新下载。"""
        purged = 0
        dirs = [directory]
        if recursive:
            try:
                dirs.extend([d for d in directory.rglob("*") if d.is_dir()])
            except OSError:
                pass
        for d in dirs:
            try:
                candidates = [
                    p for p in d.iterdir()
                    if p.is_file()
                    and p.suffix.lower() in self._IMG_CONTENT_EXTS
                    and not self.__is_trickplay_path(p)
                ]
            except OSError:
                continue
            for p in candidates:
                if not self.__image_content_ok(p):
                    try:
                        p.unlink(missing_ok=True)
                        purged += 1
                        logger.warn(f"图片内容校验失败，已删除待重下：{p}")
                    except OSError as err:
                        logger.warn(f"删除损坏图片失败：{p} -> {err}")
        if purged:
            logger.info(f"图片内容校验：{directory.name} 清理损坏图片 {purged} 张，将由补缺重新下载（中文优先）")
        return purged
    def __scrape_missing_files(
            self, path: Path, mtype: MediaType, mode: str = "incr",
            include_bad: bool = False, directory_target: bool = False,
            media_source=None, media_id=None, replace_actors: bool = False,
            force_repair: bool = False,
    ):
        """增量/校验补缺：只补缺失项，已有 NFO/图片一律不动。"""
        if directory_target:
            mediainfo = None
            if media_source and media_id:
                mediainfo = self.chain.recognize_media(
                    media_source=media_source, media_id=str(media_id), mtype=mtype)
                if mediainfo and mtype != MediaType.MUSIC:
                    _py = self.__path_year(path)
                    if self.__year_mismatch(_py, getattr(mediainfo, "year", None)):
                        logger.warn(
                            f"目录补图：NFO 年份不符（目录 {_py} vs "
                            f"{getattr(mediainfo, 'year', None)}），改按名称重新识别"
                        )
                        mediainfo = None
            if not mediainfo:
                meta = MetaInfoPath(path)
                meta.type = mtype
                mediainfo = self.__recognize_with_source(meta)
            if not mediainfo:
                logger.warn(f"目录补图：无法识别媒体信息：{path}")
                return
            self.__purge_bad_images(path, recursive=True)
            self.chain.obtain_images(mediainfo)
            self.__prefer_zh_images(mediainfo)
            self.__localize_mediainfo_actors(mediainfo)
            def _dir_fi(p: Path) -> schemas.FileItem:
                return schemas.FileItem(
                    storage="local", type="dir",
                    path=str(p).replace("\\", "/") + "/",
                    name=p.name, basename=p.stem,
                    modify_time=p.stat().st_mtime,
                )
            root_fi = _dir_fi(path)
            chain = _LibraryScrapingEnhanceChain()
            # 仅当检测到 CMS 外部覆盖时：本地强制重写恢复效果，但不列入回传路径
            chain.missing_only = not force_repair
            chain.replace_actor_blocks = bool(replace_actors or force_repair)
            chain.scrape_metadata(
                fileitem=root_fi,
                mediainfo=mediainfo,
                overwrite=force_repair,
                recursive=False,
            )
            if mtype == MediaType.TV:
                import tempfile
                for sub in sorted(path.iterdir()):
                    if self._event.is_set():
                        return
                    if not sub.is_dir():
                        continue
                    sm = re.match(r"^season\s*(\d+)$", sub.name, re.I)
                    if not sm:
                        continue
                    snum = int(sm.group(1))
                    if any(path.glob(f"season{snum:02d}-poster.*")) or \
                            any(path.glob(f"season{snum}-poster.*")):
                        continue
                    if any(sub.glob("poster.*")) or \
                            any(sub.glob(f"season{snum:02d}-poster.*")) or \
                            any(sub.glob(f"season{snum}-poster.*")):
                        continue
                    try:
                        season_imgs = chain.metadata_img(mediainfo=mediainfo, season=snum)
                    except Exception:
                        season_imgs = {}
                    img_url = None
                    for key, val in (season_imgs or {}).items():
                        km = re.match(r"^season0*(\d+)-poster(?:\.[a-z0-9]+)?$", str(key).lower())
                        if km and int(km.group(1)) == snum and val:
                            img_url = val
                            break
                    if not img_url:
                        continue
                    content_type = ""
                    try:
                        res = RequestUtils(timeout=30).get_res(str(img_url))
                        if not res or res.status_code != 200 or not res.content:
                            logger.warn(f"季海报下载失败：{mediainfo.title} 第{snum}季")
                            continue
                        content_type = (res.headers.get("Content-Type") or "").split(";")[0].strip()
                        data = res.content
                    except Exception as err:
                        logger.warn(f"季海报下载异常：{sub.name} -> {err}")
                        continue
                    suffix = ".png" if "png" in content_type else ".jpg"
                    target_name = f"season{snum:02d}-poster{suffix}"
                    tmp = None
                    try:
                        with tempfile.NamedTemporaryFile(delete=False, suffix=suffix) as tf:
                            tf.write(data)
                            tf.flush()
                            tmp = Path(tf.name)
                        tmp.chmod(0o644)
                        storage = StorageChain()
                        root_fi2 = _dir_fi(path)
                        uploaded = self.__net_call(storage.upload_file, fileitem=root_fi2,
                                                   path=tmp, new_name=target_name,
                                                   tag="上传季海报")
                        if uploaded:
                            logger.info(f"已补季海报：{mediainfo.title} 第{snum}季 -> {target_name}")
                        else:
                            logger.warn(f"季海报写入失败：{target_name}")
                    except Exception as err:
                        logger.warn(f"季海报写入异常：{target_name} -> {err}")
                    finally:
                        if tmp and tmp.exists():
                            try:
                                tmp.unlink()
                            except Exception:
                                pass
            return
        media_exts = set(getattr(settings, "RMT_MEDIAEXT", None) or
                         {".strm", ".mp4", ".mkv", ".avi", ".mov", ".ts"})
        for child in sorted(path.rglob("*")):
            if self._event.is_set():
                logger.info("媒体库刮削增强服务停止")
                return
            if not child.is_file() or child.suffix.lower() not in media_exts:
                continue
            if self.__is_trickplay_path(child):
                continue
            if self.__is_music_path(file_path=child, scraper_path=path):
                continue
            nfo = child.with_suffix(".nfo")
            img_file = next((child.with_suffix(ext) for ext in (".jpg", ".jpeg", ".png", ".webp")
                             if child.with_suffix(ext).exists()), None)
            # 抽帧临时图不算齐全：未完结剧集后续补了官方剧照时，增量要能升级替换
            frame_pending = bool(img_file and self.__frame_image_pending(img_file))
            img_missing = img_file is None or frame_pending
            if nfo.exists():
                if not img_missing and not include_bad:
                    continue
                nfo_source, _, nfo_ok = self.__check_nfo_quality(nfo)
                _nfo_good = bool(nfo_ok and nfo_source)
                if not img_missing and _nfo_good:
                    continue
                # 远端确实没有分集图（如 TMDb 分集 404）：NFO 正常且标记过的分集
                # 不再反复重刮，避免增量每轮都空转整部剧（抽帧待升级的除外）
                if img_missing and _nfo_good and mode in ("incr", "verify") \
                        and self.__noimg_is_marked(child) and not frame_pending:
                    continue
            child_meta = MetaInfoPath(child)
            child_mtype = mtype or child_meta.type
            if child_mtype == MediaType.UNKNOWN:
                child_mtype = self.__infer_type_from_path(file_path=child, scraper_path=path)
            self.__scrape_path(
                path=child,
                mtype=child_mtype,
                target_type=self._target_file,
                media_source=child_meta.media_source,
                media_id=child_meta.media_id,
                mode=mode,
            )
            if img_missing and mode in ("incr", "verify") and not any(
                    child.with_suffix(ext).exists()
                    for ext in (".jpg", ".jpeg", ".png", ".webp")):
                self.__noimg_mark(child)
    def __scrape_child_files(self, path: Path, mtype: MediaType, mode: str = "incr"):
        """分类目录无法作为单个媒体识别时，继续按目录内的媒体文件逐个刮削。"""
        child_files = SystemUtils.list_files(path, settings.RMT_MEDIAEXT)
        if not child_files:
            logger.warn(f"未识别到媒体信息：{path}")
            return
        logger.info(f"{path} 可能是分类目录，开始刮削目录内媒体文件 ...")
        for child_file in child_files:
            if self._event.is_set():
                logger.info("媒体库刮削增强服务停止")
                return
            if self.__is_trickplay_path(child_file):
                continue
            child_mtype = mtype
            child_meta = MetaInfoPath(child_file)
            if not child_mtype:
                child_mtype = child_meta.type
            self.__scrape_path(
                path=child_file,
                mtype=child_mtype,
                target_type=self._target_file,
                media_source=child_meta.media_source,
                media_id=child_meta.media_id,
                mode=mode,
            )
    @staticmethod
    def __nfo_actor_info(nfo_path: Path) -> dict:
        """解析 NFO 演员块：是否含演员、人数、是否残留英文姓名/角色、是否插件写入标记。"""
        info = {"has": False, "count": 0, "latin": False, "marker": False}
        try:
            text = nfo_path.read_text(encoding="utf-8", errors="ignore")
        except Exception:
            return info
        blocks = re.findall(r"<actor\b[^>]*>(.*?)</actor>", text, re.S | re.I)
        info["count"] = len(blocks)
        info["has"] = bool(blocks)
        info["marker"] = "lse-actors-zh" in text
        latin_re = re.compile(r"[A-Za-z]{2,}")
        zh_re = re.compile(r"[\u4e00-\u9fff]")
        for block in blocks:
            for tag in ("name", "role"):
                m = re.search(rf"<{tag}[^>]*>(.*?)</{tag}>", block, re.S | re.I)
                if not m:
                    continue
                val = re.sub(r"<[^>]+>", "", m.group(1))
                # 仅整段没有中文且含英文才算残留英文（避免「CNN 记者」这类合理译名反复重刮）
                if latin_re.search(val) and not zh_re.search(val):
                    info["latin"] = True
                    return info
        return info
    @staticmethod
    def __normalize_media_identity(
            media_source: Optional[MediaSource],
            media_id: Optional[str],
    ) -> Tuple[Optional[MediaSource], Optional[str]]:
        """过滤 NFO 中的空值、占位文本和非法媒体 ID。"""
        if not media_source or not media_id:
            return None, None
        normalized_id = str(media_id).strip()
        if normalized_id.casefold() in {"none", "null", "nil", "undefined", "nan"}:
            return None, None
        if media_source == MediaSource.TMDB:
            try:
                if int(normalized_id) <= 0:
                    return None, None
            except ValueError:
                return None, None
        return media_source, normalized_id
    @property
    def _region(self) -> str:
        """插件专属缓存区，与插件配置项前缀保持一致"""
        return self.plugin_config_prefix.rstrip("_")
    def _cache_get(self, key: str, default: Any = None) -> Any:
        """读缓存，未命中或条目刚好过期时返回默认值"""
        value = self._cache.get(key, self._region)
        return default if value is None else value
    @eventmanager.register(EventType.WebhookMessage)
    def hook(self, event: Event):
        """
        监听媒体入库事件
        """
        if not self._enabled:
            return
        event_info: WebhookEventInfo = event.event_data
        if not event_info:
            return
        if "emby" != event_info.channel:
            return
        if "library.new" != event_info.event:
            return
        mediaserver: ServiceInfo = (self.service_infos() or {}).get(event_info.server_name)
        if not mediaserver:
            return
        media = (event_info.json_object or {}).get("Item")
        if not media:
            logger.warning(f"媒体服务器 {event_info.server_name} 的入库事件缺少 Item 数据，跳过处理")
            return
        self._queue.put((mediaserver, media))
    def _start_hook_consumer(self) -> None:
        """启动 webhook 事件的常驻消费线程"""
        self._queue = queue.Queue()
        self._stop_event = threading.Event()
        self._consumer = threading.Thread(
            target=self.handle_hook,
            daemon=True,
            name="EmbyActorEnhance-consumer",
        )
        self._consumer.start()
    def handle_hook(self):
        """处理媒体入库事件"""
        logger.info("媒体入库事件 webhook 处理启动")
        while not self._stop_event.is_set():
            try:
                item = self._queue.get(timeout=1)
            except queue.Empty:
                continue
            if item is None:
                break
            mediaserver, media = item
            try:
                self._handle_media(mediaserver, media)
            except Exception as err:
                logger.error(f"处理媒体入库事件失败：{err}", exc_info=True)
        logger.info("媒体入库事件 webhook 处理停止")
    def __direct_emby_service(self):
        """未勾选媒体服务器时，用已配置的 emby_host + emby_apikey 直连构造 ServiceInfo。"""
        if not (self._emby_host and self._emby_apikey):
            return None
        try:
            from app.modules.emby.emby import Emby
            instance = Emby(host=self._emby_host, apikey=self._emby_apikey)
            if not instance or instance.is_inactive():
                logger.warning("Emby 直连未找到可用用户，跳过")
                return None
            name = self._emby_server or "EMBY"
            logger.info(f"媒体服务器 {name}：使用已配置的 Emby 地址/API Key 直连")
            return name, ServiceInfo(name=name, instance=instance, type="emby")
        except Exception as err:
            logger.warning(f"Emby 直连失败：{err}")
            return None
    def service_infos(self) -> Optional[Dict[str, ServiceInfo]]:
        """服务信息：优先勾选的媒体服务器；未勾选时按 emby_server 名取实例，"""
        services: Dict[str, ServiceInfo] = {}
        if self._mediaservers:
            services = MediaServerHelper().get_services(name_filters=self._mediaservers) or {}
        elif self._emby_server:
            services = MediaServerHelper().get_services(name_filters=[self._emby_server]) or {}
        active_services = {}
        for service_name, service_info in services.items():
            try:
                inst = service_info.instance
                incomplete = not (
                    getattr(inst, "_host", None)
                    and getattr(inst, "_apikey", None)
                    and getattr(inst, "user", None)
                )
                inactive = incomplete or (inst.is_inactive() if inst else True)
            except Exception:
                inactive = True
            if inactive:
                logger.warning(f"媒体服务器 {service_name} 实例不完整或未连接，改用直连兜底")
            else:
                active_services[service_name] = service_info
        if not active_services:
            direct = self.__direct_emby_service()
            if direct:
                active_services = {direct[0]: direct[1]}
        if not active_services:
            logger.warning("尚未配置媒体服务器，请检查配置")
            return {}
        return active_services
    def _handle_media(self, mediaserver: ServiceInfo, media: dict):
        item_type = media.get("Type")
        media_type = {"Movie": MediaType.MOVIE, "Episode": MediaType.TV,
                      "Series": MediaType.TV, "Season": MediaType.TV}.get(item_type)
        if not media_type:
            logger.info(f"<{media.get('Name')}> 条目类型 {item_type} 无需演职人员增强，跳过处理")
            return
        if item_type == "Series":
            series_id, season_id = media.get("Id"), None
        elif item_type == "Season":
            series_id, season_id = media.get("SeriesId"), media.get("Id")
        else:
            series_id = media.get("SeriesId") if media_type == MediaType.TV else media.get("Id")
            season_id = media.get("SeasonId", None)
        if not series_id:
            logger.warning(f"<{media.get('Name')}> 未获取到媒体条目 ID，跳过处理")
            return
        series_name = (media.get("SeriesName") or media.get("Name")) if media_type == MediaType.TV else media.get("Name")
        if item_type == "Season":
            season_name = media.get("SeasonName") or media.get("Name")
            media_name = f"{series_name}-{season_name}"
        elif item_type == "Series":
            media_name = str(series_name)
        else:
            season_name = media.get("SeasonName", None)
            media_name = f"{series_name}-{season_name}-{media.get('Name')}" if media_type == MediaType.TV else f"{series_name}"
        _auto_refreshed = False
        if item_type in ("Movie", "Episode"):
            _auto_refreshed = self._auto_refresh_item(mediaserver, media, media_type)
        cached_series = cached_season = None
        if item_type == "Episode":
            cached_series, cached_season = self._update_episode_credits(
                mediaserver, media, series_id, season_id)
        key = f"{mediaserver.name}:handled_medias"
        _force_rewrite = getattr(self, "_actor_full", False) or getattr(self, "_force_people_rewrite", False)
        if not _force_rewrite:
            handled_medias = self._cache_get(key, [])
            if (season_id or series_id) in handled_medias:
                logger.info(f"<{media_name}> 媒体演职人员信息已更新，跳过更新")
                return
        series_info = cached_series or self._get_item_info(mediaserver, series_id)
        if not series_info:
            logger.warning(f"<{series_name}> 获取系列元信息失败，请检查配置")
            return
        season_info = None
        if media_type == MediaType.TV and season_id:
            season_info = cached_season or self._get_item_info(mediaserver, season_id)
            if not season_info:
                logger.warning(f"<{series_name}-{season_name}> 获取季元信息失败，请检查配置")
                return
            season_info = self._update_season_credits(mediaserver, series_info, season_info)
            if not season_info:
                return
        if not self._update_chinese_role(mediaserver, media_type, series_info, season_info):
            return
        if media_type == MediaType.TV and season_info:
            series_info = self._update_tv_credits(mediaserver, series_info, season_info)
        self._remember_handled(key, season_id or series_id)
        self._ensure_cast_locked(
            mediaserver, media.get("Id"),
            settle=1.0 if _auto_refreshed else 0.0,
            tries=3 if _auto_refreshed else 1,
        )
        # 闭环验收：名单/中文名/头像/简介四项全过才算合格，不合格登记目录并拦截回传
        try:
            self.__verify_item_acceptance(
                mediaserver, media, media_type, series_info, season_info)
        except Exception as err:
            logger.warn(f"<{media.get('Name')}> 闭环验收异常（不阻断流程）：{err}")
        if not _force_rewrite:
            time.sleep(0.5)
    @staticmethod
    def _parse_item_date(value: Optional[str]) -> Optional[datetime]:
        """解析 Emby 条目的入库时间，无法解析时返回 None"""
        if not value:
            return None
        try:
            item_date = isoparse(value)
        except (TypeError, ValueError, OverflowError) as err:
            logger.warning(f"解析入库时间 {value} 失败：{err}")
            return None
        if item_date.tzinfo is None:
            item_date = item_date.replace(tzinfo=pytz.utc)
        return item_date
    def _get_latest_medias(self, mediaserver: ServiceInfo):
        """获取最新媒体数据：分页拉取，避免全量单次请求超时返回空（曾致 3054 条目演员被清空后未重建）。"""
        try:
            days = int(self._num)
        except (TypeError, ValueError):
            days = 3
            logger.warning(f"最新入库天数配置无效（{self._num}），按 {days} 天处理")
        exclude = [x for x in str(getattr(self, "_exclude_paths", "") or "").split("\n") if x]
        update_date = datetime.now(tz=pytz.utc) - timedelta(days=days)
        medias = []
        page_size, start, max_total = 1000, 0, 100000
        fields = "DateCreated,Overview,PrimaryImageAspectRatio,ProductionYear,Path"
        while start < max_total:
            url = (f"[HOST]/emby/Users/[USER]/Items?Limit={page_size}&StartIndex={start}"
                   f"&api_key=[APIKEY]&SortBy=DateCreated,SortName&SortOrder=Descending"
                   f"&IncludeItemTypes=Episode,Movie&Recursive=true&Fields={fields}")
            res = self.__emby_api(mediaserver, url)
            if not (res and res.status_code == 200):
                logger.warn(f"演员增强：媒体数据第 {start} 条起分页获取失败，已取 {len(medias)} 条")
                break
            items = res.json().get("Items", []) or []
            if not items:
                break
            stop = False
            for item in items:
                item_date = self._parse_item_date(item.get("DateCreated"))
                if item_date is None:
                    logger.warning(f"<{item.get('Name')}> 缺少可用的入库时间，跳过该条")
                    continue
                item_path = item.get("Path")
                if item_path and any(str(item_path).startswith(x.rstrip("/")) for x in exclude):
                    logger.debug(f"<{item.get('Name')}> 位于排除目录，演员增强跳过：{item_path}")
                    continue
                if item_date > update_date:
                    medias.append(item)
                else:
                    stop = True
                    break
            if stop:
                break
            start += len(items)
            if len(items) < page_size:
                break
        return medias
    def _get_item_info(self, mediaserver: ServiceInfo, item_id: int):
        """
        获取单个项目详情
        """
        url = f"[HOST]/emby/Users/[USER]/Items/{item_id}?X-Emby-Token=[APIKEY]&Fields=ChannelMappingInfo&ExcludeFields=Chapters,MediaSources,MediaStreams,Subviews"
        res = mediaserver.instance.get_data(url=url)
        if res and res.status_code == 200:
            return res.json()
        return None
    @staticmethod
    def _get_tmdb_provider_id(item_info: dict) -> Optional[str]:
        """读取条目的 TMDB ProviderId"""
        provider_ids = item_info.get("ProviderIds")
        if not isinstance(provider_ids, dict):
            return None
        return provider_ids.get("Tmdb")
    @staticmethod
    def _set_tmdb_provider_id(item_info: dict, tmdb_id: Optional[str]) -> None:
        """
        写入条目的 TMDB ProviderId，ProviderIds 缺失或非法时按空字典补建
        """
        provider_ids = item_info.get("ProviderIds")
        if not isinstance(provider_ids, dict):
            provider_ids = {}
            item_info["ProviderIds"] = provider_ids
        provider_ids["Tmdb"] = tmdb_id
    @staticmethod
    def _lock_cast_field(item_info: dict) -> None:
        """把 Cast 加入条目的锁定字段"""
        locked_fields = item_info.get("LockedFields")
        if not isinstance(locked_fields, list):
            locked_fields = []
            item_info["LockedFields"] = locked_fields
        if "Cast" not in locked_fields:
            locked_fields.append("Cast")
    def _ensure_cast_locked(self, mediaserver: ServiceInfo, item_id,
                            settle: float = 0.0, tries: int = 2) -> bool:
        """复核条目 Cast 锁定并补写"""
        if not mediaserver or not item_id:
            return False
        locked = False
        rounds = max(1, tries)
        for attempt in range(rounds):
            info = self._get_item_info(mediaserver, item_id)
            if not info:
                return locked
            fields = info.get("LockedFields")
            if isinstance(fields, list) and "Cast" in fields:
                locked = True
            else:
                self._lock_cast_field(info)
                if self._update_item_info(mediaserver, item_id, info):
                    logger.info(f"<{info.get('Name')}> 演职人员 Cast 锁定已补写")
                    locked = True
            if attempt + 1 < rounds and settle:
                time.sleep(settle)
        return locked
    @staticmethod
    def _merge_people_roles(peoples: List[dict]) -> List[dict]:
        """按「名称 + 类型」合并演职人员，同一人物的多个角色用「 / 」拼接并去重"""
        owners: Dict[Tuple[str, str], dict] = {}
        roles: Dict[Tuple[str, str], List[str]] = {}
        for people in peoples:
            name = people.get("Name") or f"#{people.get('Id')}"
            key = (name, people.get("Type") or "")
            if key not in owners:
                owners[key] = people
                roles[key] = []
            bucket = roles[key]
            for role in (people.get("Role") or "").split("/"):
                role = role.strip()
                if role and role not in bucket:
                    bucket.append(role)
        merged = []
        for key, people in owners.items():
            if key[1] in LibraryScraperEnhance._ROLE_PERSON_TYPES and roles[key]:
                people["Role"] = " / ".join(roles[key])
            else:
                people.pop("Role", None)
            merged.append(people)
        return merged
    @staticmethod
    def _sort_peoples_for_display(peoples: List[dict]) -> List[dict]:
        """稳定排序：导演排到队首，其余类型保持数据源原顺序。"""
        return sorted(peoples, key=lambda p: 0 if p.get("Type") == "Director" else 1)
    def _get_tmdb_credits(
        self,
        media_type: MediaType,
        series_info: dict,
        season_info: Optional[dict] = None,
        episode_info: Optional[dict] = None,
    ) -> dict:
        """取当前作品的 TMDb credits 原始对象（cast + crew），供重建名单与锚定 ID 共用。"""
        tmdb_id = self._get_tmdb_provider_id(series_info)
        if not tmdb_id:
            return {}
        try:
            if media_type == MediaType.TV and season_info and episode_info:
                # 分集只写本集实际出场的人（TMDb 本集 credits）。
                # 不再合并全剧主演：那样每一集都被塞进整份剧集名单，
                # 单集页全是没出演本集的人。全剧/整季完整名单看系列页/季页。
                credits = self._tmdbapi.episode_obj.credits(
                    tv_id=int(tmdb_id),
                    season_num=season_info.get("IndexNumber"),
                    episode_num=episode_info.get("IndexNumber"),
                )
                if not (credits.get("cast") or credits.get("crew")):
                    credits = {}
            elif media_type == MediaType.TV and season_info:
                credits = self._tmdbapi.season_obj.credits(
                    tv_id=int(tmdb_id),
                    season_num=season_info.get("IndexNumber"),
                )
            elif media_type == MediaType.TV:
                credits = self._tmdbapi.tv.credits(tv_id=int(tmdb_id))
            else:
                credits = self._tmdbapi.movie.credits(movie_id=int(tmdb_id))
        except Exception as err:
            logger.warning(f"获取 TMDb 演职人员信息失败：{err}")
            return {}
        return credits or {}

    @staticmethod
    def _merge_credits(*sources: Optional[dict]) -> dict:
        """合并多份 TMDb credits（cast/crew），按人物 TMDb ID 去重，先出现的优先。"""
        merged: Dict[str, list] = {"cast": [], "crew": []}
        seen: Dict[str, set] = {"cast": set(), "crew": set()}
        for credits in sources:
            for group in ("cast", "crew"):
                for person in (credits or {}).get(group) or []:
                    pid = person.get("id")
                    key = str(pid) if pid else (person.get("name") or "")
                    if not key or key in seen[group]:
                        continue
                    seen[group].add(key)
                    merged[group].append(person)
        return merged

    def _load_tmdb_casts(
        self,
        media_type: MediaType,
        series_info: dict,
        season_info: Optional[dict] = None,
        episode_info: Optional[dict] = None,
    ) -> Dict[str, str]:
        """从当前作品的 TMDb credits 建立「人物名称 -> TMDb 人物 ID」映射"""
        credits = self._get_tmdb_credits(media_type, series_info, season_info, episode_info)
        casts: Dict[str, str] = {}
        for group in (credits.get("cast"), credits.get("crew")):
            for person in group or []:
                name, person_id = person.get("name"), person.get("id")
                if name and person_id:
                    casts.setdefault(name, str(person_id))
        return casts
    def _get_person_aliases(self, person_id: str) -> List[str]:
        """取 TMDb 人物的别名列表，按人物 ID 缓存"""
        key = f"person_aliases:{person_id}"
        cached = self._cache_get(key)
        if cached is not None:
            return cached
        detail = self._tmdbapi.get_person_detail(person_id)
        aliases = (detail or {}).get("also_known_as") or []
        self._cache.set(key, aliases, None, self._region)
        return aliases
    def _resolve_tmdb_id_by_name(self, name: Optional[str], casts: Optional[Dict[str, str]]) -> Optional[str]:
        """把 Emby 里的人名（常为中文译名，如「马国明」）解析成当前作品 credits 里的 TMDb ID。"""
        if not name or not casts:
            return None
        cur = self._normalize_person_name(name)
        for nm, pid in casts.items():
            if nm == name or str(pid) == str(name):
                return pid
            nnm = self._normalize_person_name(nm)
            if cur and (nnm == cur or cur in nnm or nnm in cur):
                return pid
        if self._tmdbapi is None:
            return None
        for nm, pid in casts.items():
            try:
                aliases = self._get_person_aliases(str(pid)) or []
            except Exception:
                aliases = []
            for alias in aliases:
                an = self._normalize_person_name(alias)
                if cur and an and (an == cur or cur in an or an in cur):
                    return pid
        return None
    def _prepare_person_entity(
        self,
        mediaserver: ServiceInfo,
        person_id: Optional[str],
        person_name: Optional[str],
        new_name: Optional[str],
        tmdb_casts: Dict[str, str],
        people_info: Optional[dict] = None,
    ) -> Optional[str]:
        """改条目之前先把人物实体调整到位"""
        if not person_id:
            return None
        if people_info is None:
            people_info = self._get_item_info(mediaserver, person_id)
        if not people_info:
            logger.warning(f"人员 <{person_name}> 人物实体获取失败，改名后条目可能与其脱钩")
            return None
        changed = False
        if new_name and new_name != people_info.get("Name"):
            logger.info(f"人员 <{person_name}> 实体改名为 <{new_name}>，条目将沿用同一人物实体")
            people_info["Name"] = new_name
            changed = True
        tmdb_id = self._get_tmdb_provider_id(people_info)
        resolved = self._resolve_tmdb_id_by_name(person_name, tmdb_casts) \
            or self._resolve_tmdb_id_by_name(new_name, tmdb_casts)
        if not tmdb_id:
            if resolved:
                self._set_tmdb_provider_id(people_info, resolved)
                tmdb_id = resolved
                changed = True
            else:
                logger.warning(f"人员 <{person_name}> 不在当前作品的 TMDb 演职人员中，无法补写 TMDb ID")
        elif resolved and str(resolved) != str(tmdb_id):
            logger.info(
                f"人员 <{person_name}> 实体 TMDB 编号 {tmdb_id} 与本剧 credits {resolved} 不符，"
                f"纠正为 {resolved}（避免同名串图/错简介）"
            )
            self._set_tmdb_provider_id(people_info, resolved)
            tmdb_id = resolved
            changed = True
            try:
                people_info.pop("ImageTags", None)
            except Exception:
                pass
        if changed and not self._update_item_info(mediaserver, person_id, people_info):
            logger.warning(f"人员 <{person_name}> 人物实体更新失败")
            return None
        return tmdb_id
    @staticmethod
    def _douban_avatar_url(douban_actor: dict) -> Optional[str]:
        """取豆瓣演员的头像地址"""
        avatar = douban_actor.get("avatar")
        if not isinstance(avatar, dict):
            return None
        url = avatar.get("large") or avatar.get("normal")
        if not url:
            return None
        return url.replace("format/webp", "format/jpg")
    # 完整繁简对照：4704 个繁体/异体单字 -> 简体（源自开放繁简转换词表，零外部依赖，覆盖全部常用字）
    _T2S_TRAD = (
        "「」『』㑮㑯㑳㑶㒓㒺㓂㓄㓨㔋㕁㕑㕘㕥㖮㗲㗿㘉㘓㘔㘚㘭㛝㜄㜏㜐㜗㜢㜷㝛㝠㞞㟺㠀㠏㠣㠯㠶㡌㢗㢘㢝㤙㥦㥮㦎㦛㦞㨗㨪㨻㨿㩋㩗㩜㩦"
        "㩳㩵㪎㪚㪟㬉㬪㯤㯭㰙㱃㳒㴱㵗㵾㶆㷍㷿㸇㹽㺏㺜㻶㼝㽞㿖㿗㿜㿧䀉䀹䁪䁻䂎䃮䅐䅳䆉䈰䉑䉙䉬䉲䉶䊀䊭䊷䊺䋃䋔䋙䋚䋦䋹䋻䋼䋿䌈䌋䌖"
        "䌝䌟䌥䌰䍤䍦䍽䎙䎱䓣䕤䕳䖅䗅䗬䗿䘏䘑䘚䙔䙡䙱䚩䛄䛐䛡䛳䜀䜖䝔䝭䝻䝼䞈䞋䞓䟃䟆䟐䠀䠆䠱䠶䡐䡩䡵䢨䤤䥄䥇䥑䥕䥗䥥䥩䥯䥱䦘䦛䦟"
        "䦯䦳䧢䪊䪏䪗䪘䪴䪾䫀䫂䫟䫴䫶䫻䫾䬃䬓䬘䬝䬞䬧䭀䭃䭑䭔䭾䭿䮄䮝䮞䮠䮫䮰䮳䮾䯀䯤䰟䰾䱀䱁䱙䱧䱬䱰䱷䱸䱽䲁䲅䲖䲘䲰䳘䳜䳢䳤䳧䳫"
        "䴉䴋䴬䴱䴴䴽䵳䵴䶊䶕䶲丟丣並乗乹乾亁亂亙亝亞亱亷亾佇佈佔併來侖侶侷俁係俓俔俠俥俬俻倀倆倈倉個倐們倖倣倫倲倸偉偑側偵偽傌傑"
        "傖傘備傚傢傭傯傳傴債傷傾僂僅僉僊働僑僕僞僤僥僨僱價儀儁儂億儈儉儌儎儐儔儕儘償儣優儭儲儷儸儺儻儼兇兌兎兒兗兠內兩冄冊冐冑冪"
        "冺凈凍凙凜凢凱凴別刦刧刪刼剄則剉剋剎剏剗剙剛剝剮剳剴創剷剹剾劃劄劇劉劊劌劍劏劑劒劚効勁勅勌勑動務勛勝勞勢勣勦勩勱勳勵勸勻"
        "匟匭匯匱匲匳區協卹卻卽厀厙厠厤厭厰厲厴參叄叢吒吚吳吶呂呌呪咊咼員哯哶唄唓唕唘唚唸啎問啑啓啗啞啟啢啣喎喚喪喫喬單喲嗁嗆嗇嗊"
        "嗎嗚嗩嗰嗶嗹嘆嘍嘑嘓嘔嘖嘗嘜嘠嘩嘪嘮嘯嘰嘳嘵嘷嘸嘺嘽噁噅噉噓噚噝噞噠噥噦噯噲噴噸噹嚀嚇嚌嚐嚕嚙嚛嚥嚦嚧嚨嚮嚲嚳嚴嚶嚽囀囁"
        "囂囃囅囈囉囌囑囒囓囙囪圅圇國圍園圓圖團圞坿垜垻埡埨埬埰執堅堊堖堚堝堯報場塊塋塏塒塗塚塟塢塤塲塵塸塹塿墊墖墜墠墮墰墲墳墶墻"
        "墾壇壈壋壎壓壗壘壙壚壜壞壟壠壢壣壩壪壯壺壻壼壽夘夠夢夥夾奐奧奩奪奬奮奼妝妬妳妷姉姍姙姦姪姸娙娛婁婡婣婦婬婭媈媍媧媯媰媼媽"
        "媿嫋嫗嫰嫵嫺嫻嫿嬀嬃嬇嬈嬋嬌嬙嬝嬡嬣嬤嬦嬪嬭嬰嬸嬻嬾孃孄孆孇孋孌孎孫學孻孼孾孿宂宮寀寃寑寠寢實寧審寫寬寳寵寶尅將專尋對導"
        "尒尙尟尠尷屆屍屓屛屜屢層屨屩屬屭岅岡峝峯峴島峽崍崑崗崙崢崬嵐嵗嵼嵽嵾嶁嶃嶄嶇嶈嶔嶗嶘嶠嶢嶧嶨嶮嶸嶹嶺嶼嶽巊巋巒巔巖巗巘巠"
        "巰巵巹帀帋帥師帬帳帶幀幃幇幑幓幗幘幙幚幝幟幣幩幫幬幹幾庫庻庽廁廂廄廈廎廐廕廚廝廞廟廠廡廢廣廧廩廬廳廵廹廻弒弔弳張強彃彄彆"
        "彈彌彎彔彙彞彠彥彫彲彿徃後徑從徠徧復徵徹徿怱怳恆恠恡恥悅悞悤悵悶悽惏惡惥惱惲惷惻愛愜愨愴愷愻愽愾慄態慍慘慙慚慟慣慤慪慫慮"
        "慳慴慶慺慼慽慾憂憇憊憍憐憑憒憖憚憢憤憫憮憲憶憸憹懀懇應懌懍懎懞懟懣懤懧懨懲懶懷懸懺懼懾戀戇戔戞戧戩戰戱戲戶戹扞抝拋拚挩挱"
        "挵挾捄捨捫捱捲掃掄掆掗掙掚掛採掽揀揑揚換揫揮揯揷揹搆搇搉損搖搗搤搥搨搯搵搶搾摃摋摐摑摜摟摯摳摶摺摻撈撊撏撐撓撝撟撡撣撥撦"
        "撧撫撲撳撻撾撿擁擄擇擊擋擓擔擕據擟擠擣擥擧擫擬擯擰擱擲擴擷擺擻擼擽擾攄攆攋攏攔攖攙攛攜攝攢攣攤攩攪攬攷敂敍敎敓敗敘敵數敺"
        "斂斃斅斆斕斬斷斸於旂旣旤旹旾昇昬時晉晛晝暈暉暐暘暢暫暱曄曆曇曉曊曏曖曠曡曥曨曬書會朞朢朥朧朮朶東杴枱枴柵柺査栁栞栢栰桒桮"
        "桱桺桿梔梖梘梜條梟梲棄棊棖棗棟棡棧棲棶椏椗椲椶椷椾楇楊楓楥楨業極榘榦榪榮榲榿構槍槓槕槤槧槨槫槮槳槶槼樁樂樅樑樓標樞樠樢樣"
        "樤樧樫樳樸樹樺樿橈橋橜機橢橫橯檁檉檔檜檟檢檣檭檮檯檳檵檸檻櫃櫅櫈櫍櫓櫚櫛櫝櫞櫟櫠櫥櫧櫨櫪櫫櫬櫱櫳櫸櫻欄欅欇權欍欏欐欑欒欓"
        "欖欘欝欞欵欽歎歐歛歟歡歲歴歷歸歿殀殘殞殢殤殨殫殭殮殯殰殲殺殻殼毀毆毊毧毬毿氂氈氊氌氣氫氬氭氳氷氾汎汙汚決沒沖況泝洩洶浹浿"
        "涇涖涗涼淒淚淛淥淨淩淪淵淶淺渖渙減渢渦測渾湊湋湞湧湯湼溈準溝溡溫溮溳溼滄滅滌滎滙滛滬滯滲滷滸滻滾滿漁漊漍漚漢漣漬漲漵漸漿"
        "潁潄潑潔潕潙潚潛潣潤潯潰潷潿澀澁澅澆澇澐澗澠澤澦澩澫澬澮澱澾濁濃濄濆濇濕濘濚濛濜濟濤濧濫濰濱濶濺濼濾濿瀂瀃瀅瀆瀇瀉瀋瀏瀕"
        "瀘瀝瀟瀠瀦瀧瀨瀰瀲瀾灃灄灋灍灑灒灕灘灙灝灠灡灣灤灧灩災為烏烖烴無煇煉煑煒煗煙煢煥煩煬煱熂熅熈熉熌熒熓熗熚熡熰熱熲熾燀燁燄"
        "燈燉燒燖燙燜營燦燬燭燴燶燻燼燾爃爄爇爍爐爖爗爛爥爧爭爲爺爾牀牆牋牎牐牓牕牘牠牴牽犖犛犞犢犧狀狥狹狽猂猌猙猨猶猻獁獃獄獅獊"
        "獎獘獧獨獩獪獫獮獰獱獲獵獷獸獺獻獼玀玁玅珼現琖琱琺琿瑇瑋瑒瑣瑤瑩瑪瑯瑲瑻瑽璉璊璕璗璝璡璢璣璦璫璯環璵璸璼璽璾璿瓄瓅瓊瓏瓔"
        "瓕瓚瓛甌甎甕甖甞產産甦甯畂畆畝畢畧畫畮異畱畵當畼疇疊疎疘疿痐痙痠痮痲痺痾瘂瘉瘋瘍瘓瘖瘞瘡瘧瘮瘱瘲瘺瘻療癄癅癆癇癈癉癐癒癘"
        "癟癡癢癤癥癧癩癬癭癮癰癱癲發皁皐皚皜皟皰皷皸皺盃盇盌盜盞盡監盤盧盨盪眎眝眞眡眥眾睍睏睜睞睠睪瞇瞖瞘瞜瞞瞤瞭瞶瞼矁矇矉矑矓"
        "矙矚矯砲硃硜硤硨硯碕碙碩碪碭碸確碼碽磑磚磟磠磣磧磯磽磾礄礆礎礐礒礙礦礪礫礬礮礱祕祘祿禍禎禕禡禦禪禮禰禱禿秈秊秌秖稅稈稉稏"
        "稜稟稬稭種稱稾穀穇穌積穎穠穡穢穤穨穩穫穭穽窓窩窪窮窯窰窵窶窺窻竄竅竇竈竊竚竝竢竪竱競筆筍筞筧筩筯筴箇箋箏箒箠節範築篋篔篘"
        "篛篠篢篤篩篳篸簀簂簍簑簒簞簡簢簣簫簮簷簹簽簾籃籅籋籌籐籔籙籛籜籟籠籤籩籪籬籮籲粃粧粵糉糝糞糧糰糲糴糶糹糺糾紀紂紃約紅紆紇"
        "紈紉紋納紐紓純紕紖紗紘紙級紛紜紝紞紟紡紥紬紮細紱紲紳紵紹紺紼紿絀絁終絃組絅絆絍絎絏結絕絙絛絝絞絡絢絥給絧絨絪絰統絲絳絶絹"
        "絺綀綁綃綄綆綇綈綉綋綌綎綏綐綑經綖綜綝綞綟綠綡綢綣綧綪綫綬維綯綰綱網綳綴綵綸綹綺綻綽綾綿緄緇緊緋緍緐緑緒緓緔緗緘緙線緜緝"
        "緞緟締緡緣緤緥緦編緩緬緮緯緰緱緲練緶緷緸緹緻緼縈縉縊縋縍縎縐縑縕縗縛縝縞縟縣縧縫縬縭縮縯縰縱縲縳縴縵縶縷縸縹縺總績繂繃繅"
        "繆繈繏繐繒繓織繕繖繙繚繞繟繡繢繦繨繩繪繫繬繭繮繯繰繳繶繷繸繹繻繼繽繾繿纁纆纇纈纊續纍纏纓纔纕纖纗纘纚纜缐缽罃罇罈罋罌罎罰"
        "罵罷罸羅羆羈羋羗羢羣羥羨義羵羶翄習翫翬翶翹翽耡耬耮聖聞聯聰聲聳聵聶職聹聻聽聾肅肎肐肧胷脃脅脇脈脗脛脣脥脩脫脹腁腎腖腡腦腪"
        "腫腳腸膃膓膕膚膞膠膢膩膹膽膾膿臈臉臋臍臏臕臗臘臙臚臝臟臠臢臥臨臯臺與興舉舊舖舘舩艙艢艣艤艦艪艫艱艷芲芻茘茲荊荳莊莖莢莧菕"
        "華菴菸萇萊萬萲萴萵葉葒葝葠葤葦葯葷蒍蒐蒓蒔蒕蒞蒭蒼蓀蓆蓋蓡蓧蓮蓯蓴蓽蔄蔔蔕蔘蔞蔣蔥蔦蔭蔯蔿蕁蕆蕎蕒蕓蕕蕘蕚蕝蕢蕩蕪蕭蕳蕷"
        "蕽蕿薀薆薈薊薌薑薔薘薟薦薩薳薴薵薹薺藍藎藝藥藪藭藴藶藷藹藺藼蘀蘄蘆蘇蘊蘋蘐蘓蘚蘞蘟蘢蘤蘭蘺蘿虆虉處虛虜號虧虯蚘蛕蛺蛻蜆蜋"
        "蜖蜨蝀蝕蝟蝦蝨蝯蝱蝸螄螎螞螡螢螮螻螿蟁蟂蟄蟇蟈蟎蟘蟜蟣蟬蟯蟲蟳蟶蟻蠀蠁蠅蠆蠍蠏蠐蠑蠒蠔蠙蠟蠣蠦蠨蠭蠱蠶蠻蠾衂衆衇衊術衕衚"
        "衛衝衞衺袞袟袵裊裌裏補裝裠裡製複褌褘褭褲褳褸褻襀襃襇襉襍襏襓襖襗襘襝襠襤襪襬襯襰襲襴襵覇覈覊見覎規覓覔視覘覛覡覥覦覩親覬"
        "覯覲覷覹覺覼覽覿觀觝觴觶觸訁訂訃計訊訌討訏訐訑訒訓訕訖託記訛訜訝訞訟訢訣訥訨訩訪設許訴訶診註証詀詁詆詊詎詐詑詒詓詔評詖詗"
        "詘詛詝詞詠詡詢詣試詩詪詫詬詭詮詰話該詳詵詶詷詼詿誂誄誅誆誇誋誌認誑誒誕誖誘誚語誠誡誣誤誥誦誨說誫説誰課誳誴誶誷誹誺誼誾調"
        "諂諄談諉請諍諏諑諒諓論諗諛諜諝諞諟諡諢諣諤諥諦諧諫諭諮諯諰諱諲諳諴諶諷諸諺諼諾謀謁謂謄謅謆謉謊謌謎謏謐謔謖謗謙謚講謝謠謡"
        "謨謫謬謭謯謱謳謸謹謾譁譂譅譆證譊譌譎譏譑譓譔譖識譙譚譜譞譟譨譫譭譯議譴護譸譼譽譾讀讁讅變讋讌讎讐讒讓讕讖讚讜讞讬谘豈豎豐"
        "豓豔豬豵豶貍貓貗貙貛貝貞貟負財貢貧貨販貪貫責貯貰貲貳貴貶買貸貺費貼貽貿賀賁賂賃賄賅資賈賉賊賑賒賓賕賙賚賛賜賝賞賟賠賡賢賣"
        "賤賦賧質賫賬賭賰賴賵賷賺賻購賽賾贃贄贅贇贈贉贊贋贍贏贐贑贓贔贖贗贚贛贜赬趂趕趙趨趲跡跥踁踐踫踰踴蹌蹏蹔蹕蹟蹠蹣蹤蹧蹳蹵蹺"
        "蹻躂躉躊躋躍躎躑躒躓躕躘躚躝躡躥躦躪躭躳躶軀軉車軋軌軍軏軑軒軔軕軗軛軜軝軟軤軨軫軬軲軷軸軹軺軻軼軾軿較輄輅輇輈載輊輋輒輓"
        "輔輕輖輗輙輛輜輝輞輟輢輥輦輨輩輪輬輭輮輯輳輶輷輸輻輼輾輿轀轂轄轅轆轇轉轊轍轎轐轔轗轟轠轡轢轣轤辠辢辤辦辭辮辯農辳迴迻逈逕"
        "這連逥逩逬週進遉遊運過達違遙遜遞遠遡適遯遱遲遶遷選遺遼邁還邇邊邏邐郟郵鄆鄉鄒鄔鄖鄟鄧鄩鄭鄰鄲鄳鄴鄶鄺酇酈酖酧醃醆醕醖醜醞"
        "醟醣醫醬醯醱醲醶醻醼釀釁釃釅釋釐釒釓釔釕釗釘釙釚針釟釣釤釦釧釨釩釬釲釳釴釵釷釹釺釾釿鈀鈁鈃鈄鈅鈆鈇鈈鈉鈋鈍鈎鈐鈑鈒鈔鈕鈖"
        "鈗鈛鈞鈠鈡鈣鈥鈦鈧鈮鈯鈰鈲鈳鈴鈷鈸鈹鈺鈽鈾鈿鉀鉁鉄鉅鉆鉈鉉鉊鉋鉍鉑鉔鉕鉗鉚鉛鉝鉞鉠鉢鉤鉥鉦鉧鉨鉬鉭鉮鉳鉶鉷鉸鉺鉻鉽鉾鉿銀"
        "銁銂銃銅銈銊銍銏銑銓銖銘銚銛銜銠銣銥銦銨銩銪銫銬銱銲銳銶銷銹銻銼鋁鋂鋃鋅鋇鋉鋌鋏鋐鋒鋗鋙鋝鋟鋠鋣鋤鋥鋦鋨鋩鋪鋭鋮鋯鋰鋱鋶"
        "鋸鋹鋼錀錁錂錄錆錇錈錏錐錒錕錘錙錚錛錜錝錞錟錠錡錢錤錥錦錨錩錫錮錯録錳錶錸錼錽鍀鍁鍃鍄鍅鍆鍇鍈鍉鍊鍋鍍鍒鍔鍘鍚鍛鍠鍤鍥鍩"
        "鍫鍬鍭鍮鍰鍳鍵鍶鍺鍼鍾鎂鎄鎇鎈鎊鎌鎍鎓鎔鎖鎗鎘鎙鎚鎛鎝鎞鎡鎢鎣鎦鎧鎩鎪鎬鎭鎮鎯鎰鎲鎳鎵鎶鎷鎸鎻鎿鏃鏆鏇鏈鏉鏌鏍鏏鏐鏑鏗鏘"
        "鏚鏜鏝鏞鏟鏡鏢鏤鏥鏦鏨鏰鏵鏷鏹鏺鏻鏽鏾鐃鐄鐇鐈鐋鐍鐎鐏鐐鐒鐓鐔鐘鐙鐝鐠鐥鐦鐧鐨鐩鐪鐫鐮鐯鐲鐳鐵鐶鐸鐺鐼鐽鐿鑀鑄鑈鑉鑊鑌鑑"
        "鑒鑔鑕鑚鑛鑞鑠鑣鑤鑥鑪鑭鑰鑱鑲鑴鑵鑷鑹鑼鑽鑾鑿钁钂钜锺镟長門閂閃閆閈閉開閌閍閎閏閐閑閒間閔閗閘閙閝閞閡閣閤閥閧閨閩閫閬閭"
        "閱閲閵閶閹閻閼閽閾閿闃闆闇闈闉闊闋闌闍闐闑闒闓闔闕闖闚關闞闠闡闢闤闥阨阬陗陘陜陝陞陣陰陳陸陻陽陿隂隄隉隊階隑隕隖際隣隤隨"
        "險隮隯隱隴隷隸隻雋雖雙雛雜雞離難雲電霑霢霣霧霼霽靂靄靆靈靉靚靜靝靦靧靨靭靱鞀鞏鞝鞦鞵鞽鞾韁韃韆韈韉韋韌韍韓韙韚韛韜韝韞韠"
        "韤韮韻響頁頂頃項順頇須頊頌頍頎頏預頑頒頓頔頗領頜頟頠頡頤頦頫頭頮頰頲頴頵頷頸頹頻頼頽顂顃顅顆顇顋題額顎顏顒顓顔顗願顙顛類"
        "顢顣顥顦顧顫顬顯顰顱顳顴風颭颮颯颰颱颳颶颷颸颺颻颼颾飀飃飄飆飈飋飛飜飠飢飣飤飥飦飩飪飫飭飯飱飲飴飵飶飼飽飾飿餁餃餄餅餈餉"
        "養餌餎餏餑餒餓餔餕餖餗餘餚餛餜餞餡餦餧館餪餫餬餭餱餳餵餶餷餸餹餺餻餼餽餾餿饁饃饅饈饉饊饋饌饍饑饒饗饘饜饝饞饟饠饢馀馬馭馮"
        "馯馱馳馴馹馼駁駃駈駉駊駎駐駑駒駓駔駕駘駙駚駛駝駞駟駡駢駤駧駩駪駫駭駰駱駶駸駻駼駿騁騂騃騄騅騉騊騌騍騎騏騐騑騔騖騙騚騜騝騞"
        "騟騠騣騤騧騪騫騭騮騰騱騴騵騶騷騸騻騼騾驀驁驂驃驄驅驊驋驌驍驎驏驓驕驗驘驙驚驛驟驢驤驥驦驨驪驫骯骽骾髈髏髒體髕髖髥髮鬀鬆鬉"
        "鬍鬖鬚鬠鬢鬥鬦鬧鬨鬩鬪鬮鬰鬱鬹魎魘魚魛魟魢魥魦魨魯魴魵魷魺魽鮀鮁鮃鮄鮅鮆鮈鮊鮋鮍鮎鮐鮑鮒鮓鮚鮜鮝鮞鮟鮠鮡鮣鮤鮦鮪鮫鮭鮮鮯"
        "鮰鮳鮵鮶鮸鮺鮿鯀鯁鯄鯆鯇鯉鯊鯒鯔鯕鯖鯗鯛鯝鯞鯡鯢鯤鯧鯨鯪鯫鯬鯰鯱鯴鯶鯷鯻鯽鯾鯿鰁鰂鰃鰆鰈鰉鰊鰋鰌鰍鰏鰐鰑鰒鰓鰕鰛鰜鰟鰠鰣"
        "鰤鰥鰦鰧鰨鰩鰫鰭鰮鰱鰲鰳鰵鰶鰷鰹鰺鰻鰼鰽鰾鱀鱂鱄鱅鱆鱇鱈鱉鱊鱒鱔鱖鱗鱘鱚鱝鱟鱠鱢鱣鱤鱧鱨鱭鱮鱯鱲鱷鱸鱺鳥鳧鳩鳬鳲鳳鳴鳶鳷"
        "鳼鳽鳾鴀鴃鴅鴆鴇鴈鴉鴐鴒鴔鴕鴗鴛鴜鴝鴞鴟鴣鴥鴦鴨鴮鴯鴰鴲鴳鴴鴷鴻鴽鴿鵁鵂鵃鵊鵏鵐鵑鵒鵓鵚鵜鵝鵞鵟鵠鵡鵧鵩鵪鵫鵬鵮鵯鵰鵲鵶"
        "鵷鵾鶄鶇鶉鶊鶌鶒鶓鶖鶗鶘鶚鶠鶡鶥鶦鶩鶪鶬鶭鶯鶰鶱鶲鶴鶹鶺鶻鶼鶿鷀鷁鷂鷄鷅鷈鷉鷊鷐鷓鷔鷖鷗鷙鷚鷟鷣鷤鷥鷦鷨鷩鷫鷭鷯鷰鷲鷳鷴"
        "鷷鷸鷹鷺鷽鷿鸂鸇鸊鸋鸌鸎鸏鸑鸕鸗鸘鸚鸛鸝鸞鹵鹹鹺鹻鹼鹽麗麥麨麩麪麫麬麯麲麳麴麵麷麹麺麼麽黃黌點黨黲黴黶黷黽黿鼂鼃鼇鼈鼉鼕"
        "鼴齊齋齎齏齒齔齕齗齘齙齜齟齠齡齣齦齧齩齪齬齭齮齯齰齲齴齶齷齼齾龍龎龐龑龓龔龕龜龭龯鿁鿐鿓｢｣𠁞𠌥𠏢𠐊𠕂𠕅𠗣𠞆𠞰𠠎𠬙𠽃𠿕𡂡"
        "𡃄𡃕𡃤𡄔𡄣𡅏𡅯𡑍𡑭𡓁𡓾𡔖𡚁𡞵𡟫𡠹𡢃𡨥𡮉𡮣𡳳𡸗𡹬𡻕𡽗𡾱𡿖𢍰𢠼𢣏𢣐𢣚𢣭𢤩𢤱𢤿𢧐𢭏𢯷𢶒𢶫𢷮𢹿𢺳𣈶𣋋𣍐𣙎𣙜𣜬𣝕𣞁𣞻𣠩𣠲𣯩𣯴𣯶𣽏𣾷"
        "𣿉𤁣𤄷𤅶𤋮𤑳𤑹𤒎𤒻𤓌𤓎𤓩𤘀𤛮𤛱𤜆𤠮𤢟𤢻𤨏𤩂𤪺𤫩𤬅𤱈𤳷𤳸𤷃𤷽𤸫𤺔𤺥𥊝𥌃𥏝𥕥𥖅𥖲𥗇𥗽𥜐𥜰𥞵𥢢𥢶𥢷𥨐𥪂𥯤𥴨𥴼𥵃𥵊𥵜𥶽𥸠𥻦𥼽𥽖𥾯"
        "𥿊𦀖𦂅𦃄𦃩𦅇𦅈𦆲𦊱𦍑𦒀𦔖𦕈𦘧𦟼𦠅𦡝𦢈𦣎𦧺𦪙𦪽𦱌𦵏𦾟𧍕𧎈𧒯𧔥𧕟𧜗𧜵𧝞𧞫𧟀𧡴𧢄𧦝𧦧𧩕𧩙𧩼𧫝𧬤𧭈𧭹𧳟𧵳𧶔𧶧𧷎𧸘𧹈𧹒𧹔𧽯𨂐𨄣𨅍𨆪"
        "𨇁𨇞𨇤𨇰𨇽𨈊𨈌𨊰𨊸𨊻𨋢𨌈𨍰𨎌𨎮𨏠𨏥𨞺𨟊𨢿𨣈𨣞𨣧𨤻𨥛𨥟𨦫𨧀𨧜𨧰𨧱𨨏𨨛𨨢𨩰𨪕𨫒𨬖𨭆𨭎𨭖𨭸𨮂𨮳𨯅𨯟𨰃𨰋𨰥𨰲𨲳𨳑𨳕𨴗𨴹𨵩𨵸𨶀𨶏𨶮"
        "𨶲𨷲𨼳𨽏𨽻𩀨𩅙𩎖𩎢𩏂𩏠𩏪𩏷𩑔𩒎𩓐𩓣𩓥𩔑𩔳𩖰𩗀𩗓𩗗𩗡𩗴𩘀𩘝𩘹𩘺𩙈𩚛𩚥𩚩𩚵𩛆𩛌𩛡𩛩𩜇𩜦𩜵𩝔𩝽𩞄𩞦𩞯𩟐𩟗𩠴𩡣𩡺𩢡𩢴𩢸𩢾𩣏𩣑𩣫𩣵"
        "𩣺𩤊𩤙𩤲𩤸𩥄𩥇𩥉𩥑𩦠𩧆𩨂𩭙𩯁𩯳𩰀𩰹𩳤𩴵𩵦𩵩𩵹𩶁𩶘𩶰𩶱𩷰𩸃𩸄𩸡𩸦𩻗𩻬𩻮𩼶𩽇𩿅𩿤𩿪𪀖𪀦𪀾𪁈𪁖𪂆𪃍𪃏𪃒𪃧𪄆𪄕𪅂𪆷𪇳𪈼𪉸𪋿𪌭𪍠𪓰"
        "𪔵𪘀𪘯𪙏𪟖𪠽𪨧𪪏𪷓𫍝𫍿𫒡𫔀𫔭𫔮𫖕𫖸𫗫𫗭𫗯𫛲𫜦𫜩𰻞"
    )
    _T2S_SIMP = (
        "“”‘’𫝈㑔㑇㐹𠉂罔寇𪠟刾𪟎却厨参以𪠵𠵾𪡛𠰱𪢌𫬐㘎坳𫝦㚯㛣𫝧𡞋𡞱𡝠宿冥𪨊𪩇岛㟆𫵷以帆帽𪪑廉𢋈恩惬㤘𢛯𢗓𪫷捷晃𪮃据𪮋携㨫携"
        "㧐擜𪯋散敦暖叠𣘐橹𣗙饮法深𣳆𪷍𫞛𤆢𤈷𤎺𫞣𤠋𪺻𪼋碗留𪽮𤻊瘪𤽯𥁢𥅴𥇢䀥𥎝鿎𫀨𫀬𫁂筲𫁲𥬀𫂈𥮜𫁷糊𥺅䌶𫄚𫄜𫄞䌺䌻𫄩䌿䌾𫄮𦈓𦈖𦈘𦈜"
        "𦈟𦈞𦈠𦈙𫅅䍠𦍠𫅭䎬𬜯𫟕𦰴𫟑𫊪蜂𧉞恤脉卒𫋲䙌𧜭𫌯𫍠词话𫍫䜧𫟢獾𫎧𧹕䞍𧹑𫎪𫎭𫎺𫎳𫎱蹚𫏃𨅛射𫟤𫟥𫟦𨑹𫟺𫠀䦂鿏𬭯𫔋镰𨱖𫔆䥾𨸄䦶䦷"
        "𫔵𨷿𨸟𫖅𩏼𩐀𩏿𫖫𫖬𫖱𫖰𫖲𩖗𫖺𫗇𫠈飒𫗊𩙮𩙯𩙧𫗟𩠇𩠈𫗱𫗰驮𩧭𫠊𩧰𩨁𩧿𩨇𫘮𩨏𩧪䯅𩩈魂鲃𫚐𫚏𩾈𫚠𩾊𩾋䲣𫠑䲝鳚𫚜𩾂鳤𪉂鹅𫛬𫛰𫛮𫛺𫛼"
        "鹮𫜅𪎈𫜒𪎋𫜔𪑅𫜙衄𫜨𫜳丢卯并乘干干干乱亘斋亚夜廉亡伫布占并来仑侣局俣系𠇹伣侠伡私备伥俩俫仓个倏们幸仿伦㑈睬伟㐽侧侦伪㐷杰"
        "伧伞备效家佣偬传伛债伤倾偻仅佥仙动侨仆伪𫢸侥偾雇价仪俊侬亿侩俭侥傤傧俦侪尽偿𠆲优𠋆储俪㑩傩傥俨凶兑兔儿兖兜内两冉册冒胄幂"
        "泯净冻𪞝凛凡凯凭别劫劫删劫刭则锉克刹创刬创刚剥剐札剀创铲戮𠛅划札剧刘刽刿剑㓥剂剑㔉效劲敕倦𠡠动务勋胜劳势𪟝剿勚劢勋励劝匀"
        "炕匦汇匮奁奁区协恤却即膝厍厕历厌厂厉厣参叁丛咤咿吴呐吕叫咒和呙员𠯟咩呗𪠳唣启吣念忤问喋启啖哑启唡衔㖞唤丧吃乔单哟啼呛啬唝"
        "吗呜唢𠮶哔𪡏叹喽呼啯呕啧尝唛嘎哗𪡃唠啸叽𪡞哓嗥呒𪡀啴恶𠯠啖嘘㖊咝𪡋哒哝哕嗳哙喷吨当咛吓哜尝噜啮𪠸咽呖𠰷咙向亸喾严嘤𪢕啭嗫"
        "嚣𠱞冁呓啰苏嘱𪢠啮因囱函囵国围园圆图团𪢮附垛坝垭𫭢𪣆采执坚垩垴𪣒埚尧报场块茔垲埘涂冢葬坞埙场尘𫭟堑𪣻垫塔坠𫮃堕坛𪢸坟垯墙"
        "垦坛𡒄垱埙压𡋤垒圹垆坛坏垄垅坜𪤚坝塆壮壶婿壸寿卯够梦伙夹奂奥奁夺奖奋姹妆妒你侄姊姗妊奸侄妍𫰛娱娄𫝫姻妇淫娅𫝨妇娲妫㛀媪妈"
        "愧袅妪嫩妩娴娴婳妫媭𫝬娆婵娇嫱袅嫒𪥰嬷𫝩嫔奶婴婶𪥿懒娘𫝮𫝭𪥫㛤娈𡠟孙学𡥧孽𪧀孪冗宫采冤寝𪧘寝实宁审写宽宝宠宝克将专寻对导"
        "尔尚鲜鲜尴届尸屃屏屉屡层屦𪨗属屃坂冈峒峰岘岛峡崃昆岗仑峥岽岚岁𡶴𫶇㟥嵝崭崭岖𡺃嵚崂𡺄峤峣峄峃崄嵘𫝵岭屿岳𪩎岿峦巅岩𪨷𪩘𢀖"
        "巯卮卺匝纸帅师裙帐带帧帏帮徽㡎帼帻幕帮𪩷帜币𪩸帮帱干几库庶寓厕厢厩厦庼厩荫厨厮𫷷庙厂庑废广𪪞廪庐厅巡迫回弑吊弪张强𪪼𫸩别"
        "弹弥弯录汇彝彟彦雕彨佛往后径从徕遍复征彻𪫌匆恍恒怪吝耻悦悮匆怅闷凄婪恶恿恼恽蠢恻爱惬悫怆恺𢙏博忾栗态愠惨惭惭恸惯悫怄怂虑"
        "悭慑庆㥪戚戚欲忧憩惫㤭怜凭愦慭惮𢙒愤悯怃宪忆𪫺𢙐𢙓恳应怿懔𢠁蒙怼懑㤽㤖恹惩懒怀悬忏惧慑恋戆戋戛戗戬战戯戏户厄捍拗抛拼捝挲"
        "弄挟救舍扪挨卷扫抡㧏挜挣𪭵挂采碰拣捏扬换揪挥搄插背构揿榷损摇捣扼捶拓掏揾抢榨扛𢫬𪭢掴掼搂挚抠抟折掺捞𪭾挦撑挠㧑挢操掸拨扯"
        "𪮖抚扑揿挞挝捡拥掳择击挡㧟担携据𪭧挤捣㧛举𢬍拟摈拧搁掷扩撷摆擞撸㧰扰摅撵𪮶拢拦撄搀撺携摄攒挛摊挡搅揽考叩叙教敚败叙敌数驱"
        "敛毙𢽾敩斓斩断𣃁于旗既祸时春升昏时晋𬀪昼晕晖𬀩旸畅暂昵晔历昙晓𪰶向暧旷叠𣆐昽晒书会期望𦛨胧术朵东锨台拐栅拐查柳刊柏筏桑杯"
        "𣐕柳杆栀𪱷枧𬂩条枭棁弃棋枨枣栋㭎栈栖梾桠碇㭏棕缄笺𣒌杨枫楦桢业极矩干杩荣榅桤构枪杠桌梿椠椁𣏢椮桨椢椝桩乐枞梁楼标枢𣗊㭤样"
        "𣔌榝㭴桪朴树桦椫桡桥橛机椭横𣓿檩柽档桧槚检樯𣘴梼台槟𪲛柠槛柜𪲎凳𬃊橹榈栉椟橼栎𪲮橱槠栌枥橥榇蘖栊榉樱栏榉𪳍权𣐤椤𪲔𪴙栾𣗋"
        "榄𣚚郁棂款钦叹欧敛欤欢岁历历归殁夭残殒𣨼殇㱮殚僵殓殡㱩歼杀壳壳毁殴𪵑绒球毵牦毡毡氇气氢氩𣱝氲冰泛泛污污决没冲况溯泄汹浃𬇙"
        "泾莅涚凉凄泪浙渌净凌沦渊涞浅沈涣减沨涡测浑凑𣲗浈涌汤涅沩准沟𪶄温浉涢湿沧灭涤荥汇淫沪滞渗卤浒浐滚满渔溇𬇹沤汉涟渍涨溆渐浆"
        "颍漱泼洁𣲘沩㴋潜𫞗润浔溃滗涠涩涩𣶩浇涝沄涧渑泽滪泶𬇕𫞚浍淀㳠浊浓㳡𣸣涩湿泞溁蒙浕济涛㳔滥潍滨阔溅泺滤𪵱澛𣽷滢渎㲿泻沈浏濒"
        "泸沥潇潆潴泷濑弥潋澜沣滠法𫞝洒𪷽漓滩𣺼灏漤㳕湾滦滟滟灾为乌灾烃无𪸩炼煮炜暖烟茕焕烦炀㶽𪸕煴熙𤈶𤇄荧𤆡炝𤇹𤋏𬉼热颎炽𬊤烨焰"
        "灯炖烧𬊈烫焖营灿毁烛烩㶶熏烬焘𫞡𤇃𦶟烁炉𤇭烨烂𪹳𫞠争为爷尔床墙笺窗闸榜窗牍它抵牵荦牦𪺭犊牺状徇狭狈悍𪺽狰猿犹狲犸呆狱狮𪺷"
        "奖毙狷独𤞃狯猃狝狞㺍获猎犷兽獭献猕猡𤞤妙𫞥现盏雕珐珲玳玮玚琐瑶莹玛琅玱𪻲𪻐琏𫞩𬍤𬍡𪻺琎瑠玑瑷珰㻅环玙瑸𫞨玺𫞦璇𪻨𬍛琼珑璎"
        "𤦀瓒𤩽瓯砖瓮罂尝产产苏宁亩亩亩毕略画亩异留画当𪽈畴叠疏肛痱蛔痉酸𪽪痳痹疴痖愈疯疡痪喑瘗疮疟瘆𪽷疭瘘瘘疗憔瘤痨痫废瘅𤶊愈疠"
        "瘪痴痒疖症疬癞癣瘿瘾痈瘫癫发皂皋皑皓𤾀疱鼓皲皱杯盍碗盗盏尽监盘卢𪾔荡视𪾣真视眦众𪾢困睁睐眷睾眯翳眍䁖瞒𥆧了瞆睑瞅蒙𪾸𪾦眬"
        "瞰瞩矫炮朱硁硖砗砚埼𥐻硕砧砀砜确码䂵硙砖碌硵碜碛矶硗䃅硚硷础𬒈𥐟碍矿砺砾矾𪿫砻秘算禄祸祯祎祃御禅礼祢祷秃籼年秋只税秆粳䅉"
        "棱禀糯秸种称稿谷䅟稣积颖秾穑秽糯颓稳获穞阱窗窝洼穷窑窑窎窭窥窗窜窍窦灶窃𥩟并俟竖𫁟竞笔笋策笕筒箸䇲个笺筝帚棰节范筑箧筼𥬠"
        "箬筿𬕂笃筛筚𥮾箦𫂆篓蓑篡箪简𫂃篑箫簪檐筜签帘篮𥫣𥬞筹藤䉤箓篯箨籁笼签笾簖篱箩吁秕妆粤粽糁粪粮团粝籴粜纟𫄙纠纪纣𬘓约红纡纥"
        "纨纫纹纳纽纾纯纰纼纱纮纸级纷纭纴𬘘𫄛纺扎䌷扎细绂绁绅纻绍绀绋绐绌𫄟终弦组䌹绊𫟃绗绁结绝𫄠绦绔绞络绚𫄢给𫄡绒𬘡绖统丝绛绝绢"
        "𫄨𦈌绑绡𬘫绠𦈋绨绣𫟄绤𬘩绥䌼捆经𫄧综𬘭缍𫄫绿𫟅绸绻𬘯𬘬线绶维绹绾纲网绷缀彩纶绺绮绽绰绫绵绲缁紧绯𦈏繁绿绪绬绱缃缄缂线绵缉"
        "缎𫟆缔缗缘𫄬褓缌编缓缅𫄭纬𦈕缑缈练缏𦈉𦈑缇致缊萦缙缢缒𫄰𦈔绉缣缊缞缚缜缟缛县绦缝𦈚缡缩𬙂𫄳纵缧䌸纤缦絷缕𫄲缥𦈐总绩𫄴绷缫"
        "缪𫄶𦈝𰬸缯𦈛织缮伞翻缭绕𦈎绣缋襁𫄤绳绘系𫄱茧缰缳缲缴𫄷𫄣䍁绎𦈡继缤缱䍀𫄸𬙊颣缬纩续累缠缨才𬙋纤𫄹缵𫄥缆线钵䓨樽坛瓮罂坛罚"
        "骂罢罚罗罴羁芈羌绒群羟羡义𫅗膻翅习玩翚翱翘翙锄耧耢圣闻联聪声耸聩聂职聍𫆏听聋肃肯胳胚胸脆胁胁脉吻胫唇𣍰修脱胀胼肾胨脶脑𣍯"
        "肿脚肠腽肠腘肤䏝胶𦝼腻𪱥胆脍脓腊脸臀脐膑膘𣎑腊胭胪裸脏脔臜卧临皋台与兴举旧铺馆船舱樯𫇛舣舰橹舻艰艳花刍荔兹荆豆庄茎荚苋𰰨"
        "华庵烟苌莱万萱荝莴叶荭𫈎参荮苇药荤𫇭搜莼莳蒀莅𫇴苍荪席盖参𦰏莲苁莼荜𬜬卜蒂参蒌蒋葱茑荫𫈟𫇭荨蒇荞荬芸莸荛萼𫈵蒉荡芜萧𫈉蓣"
        "𫇽萱蕰𫉁荟蓟芗姜蔷荙莶荐萨䓕苧䓓苔荠蓝荩艺药薮䓖蕴苈𫉄蔼蔺萱萚蕲芦苏蕴苹萱苏藓蔹𦻕茏花兰蓠萝蔂𬟁处虚虏号亏虬蛔蛔蛱蜕蚬螂"
        "蛔蝶𬟽蚀猬虾虱猿虻蜗蛳融蚂蚊萤䗖蝼螀蚊𫋇蛰蟆蝈螨𫋌𫊸虮蝉蛲虫𫊻蛏蚁𧏗蚃蝇虿蝎蟹蛴蝾茧蚝𧏖蜡蛎𫊮蟏蜂蛊蚕蛮𧑏衄众脉蔑术同胡"
        "卫冲卫邪衮帙衽袅袷里补装裙里制复裈袆袅裤裢褛亵𫌀褒裥裥杂袯𫋹袄𫋷𫋻裣裆褴袜摆衬𧝝袭襕𫌇霸核羁见觃规觅觅视觇𫌪觋觍觎睹亲觊"
        "觏觐觑𫌭觉𫌨览觌观抵觞觯触讠订讣计讯讧讨𬣙讦𫍙讱训讪讫托记讹𫍛讶𫍚讼䜣诀讷𫟞讻访设许诉诃诊注证𧮪诂诋𫟟讵诈𫍡诒𫍜诏评诐诇"
        "诎诅𬣞词咏诩询诣试诗𬣳诧诟诡诠诘话该详诜酬𫍣诙诖𫍥诔诛诓夸𫍪志认诳诶诞悖诱诮语诚诫诬误诰诵诲说𫍨说谁课𫍮𫟡谇𫍬诽𫍧谊訚调"
        "谄谆谈诿请诤诹诼谅𬣡论谂谀谍谞谝𬤊谥诨𫍩谔𫍳谛谐谏谕咨𫍱𫍰讳𬤇谙𫍯谌讽诸谚谖诺谋谒谓誊诌𫍸𫍷谎歌谜𫍲谧谑谡谤谦谥讲谢谣谣"
        "谟谪谬谫𫍹𫍴讴𫍵谨谩哗𫟠𰶎𫍻证𫍢讹谲讥𫍤𬤝撰谮识谯谭谱𫍽噪𫍦谵毁译议谴护诪䛓誉谫读谪谉变詟䜩雠雠谗让谰谶赞谠谳托咨岂竖丰"
        "艳艳猪𫎆豮狸猫𫎌䝙獾贝贞贠负财贡贫货贩贪贯责贮贳赀贰贵贬买贷贶费贴贻贸贺贲赂赁贿赅资贾恤贼赈赊宾赇赒赉赞赐𫎩赏𧹖赔赓贤卖"
        "贱赋赕质赍账赌䞐赖赗赍赚赙购赛赜𧹗贽赘赟赠𫎫赞赝赡赢赆𫎬赃赑赎赝𫎦赣赃赪趁赶赵趋趱迹跺胫践碰逾踊跄蹄𫏐跸迹跖蹒踪糟𫏆蹴跷"
        "𫏋跶趸踌跻跃䟢踯跞踬蹰𨀁跹𨅬蹑蹿躜躏耽躬裸躯𨉗车轧轨军𫐄轪轩轫𫐅𨐅轭𫐇𬨂软轷𫐉轸𫐊轱𫐈轴轵轺轲轶轼𫐌较𨐈辂辁辀载轾𪨶辄挽"
        "辅轻𫐏𫐐辄辆辎辉辋辍𫐎辊辇𫐑辈轮辌软𫐓辑辏𬨎𫐒输辐辒辗舆辒毂辖辕辘𫐖转𫐕辙轿𫐗辚𫐘轰𫐙辔轹𫐆轳罪辣辞办辞辫辩农农回移迥迳"
        "这连回奔迸周进侦游运过达违遥逊递远溯适遁𫐷迟绕迁选遗辽迈还迩边逻逦郏邮郓乡邹邬郧𫑘邓𬩽郑邻郸𫑡邺郐邝酂郦鸩酬腌盏醇酝丑酝"
        "蒏糖医酱酰酦𬪩𫑷酬宴酿衅酾酽释厘钅钆钇钌钊钉钋𫟲针𫓥钓钐扣钏𫓦钒焊𫟳𨰿𬬩钗钍钕钎䥺𬬱钯钫钘钭钥𫓪𫓧钚钠𨱂钝钩钤钣钑钞钮𫟴"
        "𫟵𫓨钧𨱁钟钙钬钛钪铌𨱄铈𨱃钶铃钴钹铍钰钸铀钿钾𨱅铁巨钻铊铉𬬿铇铋铂𫓬钷钳铆铅𫟷钺𫓭钵钩𬬸钲𬭁鿭钼钽𬬹锫铏𫟹铰铒铬𫟸𫓴铪银"
        "𫓲𫟻铳铜𫓯𫓰铚𫟶铣铨铢铭铫铦衔铑铷铱铟铵铥铕铯铐铞焊锐𨱇销锈锑锉铝𰾄锒锌钡𨱈铤铗𬭎锋𫓶铻锊锓𫓵铘锄锃锔锇铓铺锐铖锆锂铽锍"
        "锯𬬮钢𬬭锞𨱋录锖锫锩铔锥锕锟锤锱铮锛𫓻𫓽𬭚锬锭锜钱𫓹𫓾锦锚锠锡锢错录锰表铼镎𫓸锝锨锪𨱉钫钔锴锳𫔂炼锅镀𫔄锷铡钖锻锽锸锲锘"
        "锹锹𬭤𨱎锾鉴键锶锗针钟镁锿镅𫟿镑镰𫔅𬭩镕锁枪镉𫔈锤镈𨱏𫔇镃钨蓥镏铠铩锼镐镇镇𨱍镒镋镍镓鿔𨰾镌锁镎镞𨱌旋链𨱒镆镙𬭬镠镝铿锵"
        "𬭭镗镘镛铲镜镖镂𫔊𫓩錾镚铧镤镪䥽𬭸锈𫔌铙𨱑𫔍𫓱铴𫔎𨱓𨱔镣铹镦镡钟镫镢镨䦅锎锏镄𬭼𫓺镌镰䦃镯镭铁镮铎铛𫔁𫟼镱𰾭铸鿭𫠁镬镔鉴"
        "鉴镲锧钻矿镴铄镳刨镥𬬻镧钥镵镶𫔔罐镊镩锣钻銮凿镢镋巨钟旋长门闩闪闫闬闭开闶𨸂闳闰𨸃闲闲间闵𫔯闸闹𫠂𫔰阂阁合阀哄闺闽阃阆闾"
        "阅阅𫔴阊阉阎阏阍阈阌阒板暗闱𬮱阔阕阑阇阗𫔶阘闿阖阙闯窥关阚阓阐辟阛闼厄坑峭陉陕陕升阵阴陈陆堙阳狭阴堤陧队阶𬮿陨坞际邻𬯎随"
        "险𬯀陦隐陇隶隶只隽虽双雏杂鸡离难云电沾霡𫕥雾𪵣霁雳霭叇灵叆靓静靔腼𫖃靥韧韧鼗巩绱秋鞋鞒𫖇缰鞑千袜鞯韦韧韨韩韪𫠅𫖔韬鞲韫𫖒"
        "袜韭韵响页顶顷项顺顸须顼颂𫠆颀颃预顽颁顿𬱖颇领颌额𬱟颉颐颏𫖯头颒颊颋颕𫖳颔颈颓频赖颓𩓋𩖖𫖶颗悴腮题额颚颜颙颛颜𫖮愿颡颠类"
        "颟𫖹颢憔顾颤颥显颦颅颞颧风飐飑飒𩙥台刮飓𩙪飔飏飖飕𩙫飗飘飘飙飚𫗋飞翻饣饥饤饲饦𫗞饨饪饫饬饭飧饮饴𫗢𫗣饲饱饰饳饪饺饸饼糍饷"
        "养饵饹饻饽馁饿𫗦馂饾𫗧余肴馄馃饯馅𫗠𫗪馆𫗬𫗥糊𫗮糇饧喂馉馇𩠌糖馎糕饩馈馏馊馌馍馒馐馑馓馈馔膳饥饶飨𫗴餍馍馋𫗵𫗩馕余马驭冯"
        "𫘛驮驰驯驲𫘜驳𫘝驱𬳶𫘟𩧨驻驽驹𬳵驵驾骀驸𩧫驶驼𫘞驷骂骈𫘠𩧲𩧴𬳽𫘡骇骃骆𩧺骎𫘣𬳿骏骋骍𫘤𫘧骓𫘥𫘦骔骒骑骐验𬴂𩨀骛骗𩨊𫘩𩨃𬴃"
        "𩨈𫘨鬃骙䯄𩨄骞骘骝腾𫘬𫘫𫘪驺骚骟𫘭𫠋骡蓦骜骖骠骢驱骅𩧯骕骁𬴊骣𫘯骄验骡𫘰惊驿骤驴骧骥骦𫘱骊骉肮腿鲠膀髅脏体髌髋髯发剃松鬃"
        "胡𩭹须𫘽鬓斗斗闹哄阋斗阄郁郁鬶魉魇鱼鱽𫚉鱾𩽹𫚌鲀鲁鲂𫚍鱿鲄𫠐𬶍鲅鲆𫚒𫚑𫚖𬶋鲌鲉鲏鲇鲐鲍鲋鲊鲒鲘鲞鲕𩽾𬶏𬶐䲟𫚓鲖鲔鲛鲑鲜𫚗"
        "𫚔鲓𫚛鲪𩾃鲝𫚚鲧鲠𩾁𫚙鲩鲤鲨鲬鲻鲯鲭鲞鲷鲴𫚡鲱鲵鲲鲳鲸鲮鲰𫚞鲶𩾇鲺𩽼鳀𬶟鲫𫚣鳊鳈鲗鳂䲠鲽鳇𬶠𫚢䲡鳅鲾鳄𫚊鳆鳃𫚥鳁鳒鳑鳋鲥"
        "𫚕鳏𫚤䲢鳎鳐𫚦鳍鳁鲢鳌鳓鳘𬶭鲦鲣鲹鳗鳛𫚧鳔𬶨鳉𫚋鳙𫠒𩾌鳕鳖𫚪鳟鳝鳜鳞鲟𬶮鲼鲎鲙𫚫鳣鳡鳢鲿鲚𫚈鳠𫚭鳄鲈鲡鸟凫鸠凫鸤凤鸣鸢𫛛"
        "𪉃𫛚䴓𫛜𫛞𫛝鸩鸨雁鸦𫛤鸰𫛡鸵𫁡鸳𪉈鸲鸮鸱鸪𫛣鸯鸭𫛦鸸鸹𪉆𫛩鸻䴕鸿𫛪鸽䴔鸺鸼𫛥𬷕鹀鹃鹆鹁𪉍鹈鹅鹅𫛭鹄鹉𫛨𫛳鹌𫛱鹏鹐鹎雕鹊鸦"
        "鹓鹍䴖鸫鹑鹒𫛵𫛶鹋鹙𫛸鹕鹗𬸘鹖鹛𫛷鹜䴗鸧𫛯莺𫛫𬸣鹟鹤鹠鹡鹘鹣鹚鹚鹢鹞鸡𫛽䴘䴘鹝𫜀鹧𪉑鹥鸥鸷鹨𬸦𫜃𫛴鸶鹪𪉊𫜁鹔𬸪鹩燕鹫鹇鹇"
        "𫜄鹬鹰鹭鸴𬸯㶉鹯䴙𫛢鹱莺鹲𬸚鸬𫛟鹴鹦鹳鹂鸾卤咸鹾碱碱盐丽麦𪎊麸面面𤿲曲𪎉𪎌曲面𫜑曲面么么黄黉点党黪霉黡黩黾鼋鼌蛙鳌鳖鼍冬"
        "鼹齐斋赍齑齿龀龁龂𬹼龅龇龃龆龄出龈啮𫜪龊龉𫜭𬺈𫠜𫜬龋𫜮腭龌𬺓𫜰龙厐庞䶮𫜲龚龛龟𩨎𨱆䜤䲤鿒“”𠀾𠆿𠉗𫝋再再㓆𠛆剿𠚳𪠡𪠺𪜎𪢒"
        "𪡺𠴛𪢐𠴢𠵸𠲥𪢖𫭼𡋗𪤄𡋀𡍣弊㛟𫝪㛿㛠寇𡭜𡭬𡳃𪨩𪨹岁𡸃㟜𪩛𪪴𢙑㦈𪬚𢘝𢘞𪫡𢘙𪬯战捣𪭝𪭯𢫞𢫊𢬦𪮳暅𣈣𫧃㭣榷𪳗𣘷㮠𣘓𣞎𣑶𣯣𣭤毶𪶮㳢"
        "𣶫𣺽𪶒𣷷熙𤎻𪹀𤊀𪹹𪹠𤎺𤊰𪺣𤙯𫞢𪺪𪺸𤝢𢢐琐𫞧㻘㻏𪼴亩𪽝𤳄𪽭㾡𤶧𪽴瘩𥅿𥅘𪿊𥐰𥐯𪿞𪿵𬒗𫀓𫀌𥞦䅪𫞷𫀮𥧂𥩺𫁳𫂖𫁺𥱔𥭉䇚𫁱𥮋𫂿𥹥𥺇𫄝"
        "𦈈𫄦𦈒𦈗𫄯𫄪𫄵𫟇挂羌𫅥𫅼眇𡳒𫆝𫞅𫆫𣍨𦟗𫇘䑽𦨩𫇪葬𦶻䖼𧌥𫊹𧒭𧉐䘞䙊䘛𫌋𧝧𫌫𫌬𫍞𫍟𫍭䜥𫍶𫍺𫍼𫍾𫍐𧳕䞌𧹓䞎𪠀𫎨𪥠买账𫎸𫏌𨀱𨁴𫏕"
        "𧿈𨅫𫏨𫏞𫏑𨂺𨄄䢀䢁𨐆䢂𫐍𫐔𫐋𨐉𨐇𨐊𫟫𫟬𨡙𨡺𨟳𨠨𨤰𨱀𫓫䦀𬭊䦁𫟽𨱊𬭛𫓼𫓿𫟾𫓮𨱐𫔏𬭶𬭳𫔑𫔐𨱕𫔒䥿𫔓𫔉𫓳𫔕𫔃𫔖𨸁𨸀𨸅𫔲𨸆𨸇𨸉𨸊𨸌"
        "𨸋𨸎𫔽𨸘隶𫕚𫕨𫖑𩏾𫖓𫖖𩏽𫃗𫖪𫖭脖𩖕𫖵𫖷𫖴𫠇𩙦𫗈飓𩙧𫗉𩙩𩙭𩙨𩙬𩙰𩟿𩠀𫗡𩠁𩠂𫗤𫗨𩠃𩠉𩠆𩠊𩠋𫗳𩠎𩠏䭪𩠅𫗚𩠠𩡖𩧦𩧬𩧵𩧳𩧮𩧶䯃𩧸𩧻"
        "𩧼𩧩𩨆𩨉𩨅𩨋𩨍𩧱𩨌𫠌𩨐骢𩬣𫙂𩯒𩬤𩰰𩲒𩴌𫠏𩽺𩽻𫚎䲞𩽿𩽽𩾄𩾅𫚝𫚟𩾆𫚨𫚩𫚘𫚬𩾎𫠖𫛠𪉄𫛧𪉅𪉋𪉉𪉌𪉎𪉐𪉏𫛻𫛹𪉔𪉒𫜂𫛾𪉕𱊜𫜊𫧮𫜓𫜕𫜟"
        "𪔭𪚏𪚐𫜯𠛾当仑庐𣶭谏谫𫓷炼开闲鞲愿糊喂糇雕𫜫啮𰻝"
    )
    _T2S_MAP = {ord(f): s for f, s in zip(_T2S_TRAD, _T2S_SIMP)}
    # 日文新字体/异体字补充（开放词表未收录，沿用已验证映射）
    _T2S_MAP.update({ord(f): s for f, s in (
        ("呉", "吴"), ("塩", "盐"), ("嶋", "岛"), ("広", "广"), ("戸", "户"), ("栄", "荣"), ("沢", "泽"),
    )})
    @classmethod
    def _normalize_person_name(cls, name: str) -> str:
        """姓名归一化：去空格/标点、繁体转简体、转小写，用于跨来源姓名比对。"""
        if not name:
            return ""
        s = re.sub(r"[\s·・.,\-_'（）()]", "", str(name)).strip()
        return s.translate(cls._T2S_MAP).lower()
    def _confirm_tmdb_id_in_credits(
        self, tmdb_id: Optional[str], casts: Optional[Dict[str, str]], people: dict
    ) -> bool:
        """作品 credits 反查确认：tmdb_id 必须是当前作品演员表里的人，且 credits 里该编号"""
        if not tmdb_id:
            return False
        if not casts:
            logger.debug(f"演员 <{people.get('Name')}> 无本剧 credits，跳过 TMDb 头像确认")
            return False
        matched_names = [nm for nm, pid in casts.items() if str(pid) == str(tmdb_id)]
        if not matched_names:
            logger.info(
                f"演员 <{people.get('Name')}> 的 TMDb 编号 {tmdb_id} 不在本剧 credits 中，"
                f"判定为同名错配，拒绝写入 TMDb 头像"
            )
            return False
        cur = self._normalize_person_name(people.get("Name"))
        for nm in matched_names:
            credit_norm = self._normalize_person_name(nm)
            if not cur or not credit_norm:
                continue
            if cur == credit_norm or cur in credit_norm or credit_norm in cur:
                return True
        logger.info(
            f"演员 <{people.get('Name')}> 编号 {tmdb_id} 虽在 credits，但名字不匹配 "
            f"（credits={matched_names}），拒绝写入"
        )
        return False
    def _get_tmdb_avatar_url(self, people: dict, people_info: Optional[dict] = None) -> Optional[str]:
        """按人物的 TMDb 唯一编号取官方头像；编号必须经本剧 credits 反查确认，杜绝同名串图。"""
        tmdb_id = None
        info = people_info
        if info is None and people.get("Id"):
            info = self._get_item_info(self._current_mediaserver, people.get("Id")) \
                if getattr(self, "_current_mediaserver", None) else None
        if info:
            tmdb_id = self._get_tmdb_provider_id(info)
        casts = getattr(self, "_current_tmdb_casts", None)
        if not tmdb_id and casts:
            tmdb_id = casts.get(people.get("Name"))
        if not tmdb_id or self._tmdbapi is None:
            return None
        if not self._confirm_tmdb_id_in_credits(tmdb_id, casts, people):
            return None
        try:
            detail = self._tmdbapi.get_person_detail(str(tmdb_id)) or {}
            profile = detail.get("profile_path")
            if profile:
                return f"https://{settings.TMDB_IMAGE_DOMAIN}/t/p/w500{profile}"
        except Exception as err:
            logger.warn(f"获取 TMDb 人物头像失败（编号 {tmdb_id}）：{err}")
        return None
    def _download_and_set_avatar(
        self, mediaserver: ServiceInfo, people: dict, image_url: str,
        referer: Optional[str], media_name: str, source_label: str,
    ) -> Optional[str]:
        """下载图片并以 base64 写入 Emby 人物头像，返回新的头像标记。"""
        person_id = people.get("Id")
        person_name = people.get("Name")
        if not person_id or not image_url:
            return None
        headers = {"Referer": referer} if referer else {}
        res = RequestUtils(headers=headers, timeout=30).get_res(image_url)
        if not res or res.status_code != 200 or not res.content:
            logger.warning(f"<{media_name}> 演员 <{person_name}> 的{source_label}头像下载失败")
            return None
        content_type = (res.headers.get("Content-Type") or "").split(";")[0].strip() or "image/jpeg"
        if not content_type.startswith("image/"):
            logger.warning(f"<{media_name}> 演员 <{person_name}> 的{source_label}头像返回非图片内容（{content_type}）")
            return None
        import urllib.request
        _host = (getattr(mediaserver.instance, "_host", None) or "").rstrip("/")
        _key = getattr(mediaserver.instance, "_apikey", None) or ""
        if not _host:
            logger.warning(f"<{media_name}> 演员 <{person_name}> 的{source_label}头像写入失败：未获取到 Emby 地址")
            return None
        img_url = f"{_host}/emby/Items/{person_id}/Images/Primary?api_key={_key}"
        try:
            _req = urllib.request.Request(
                img_url, data=res.content,
                headers={"Content-Type": content_type}, method="POST")
            with urllib.request.urlopen(_req, timeout=30) as _resp:
                _status = _resp.status
        except Exception as err:
            logger.warning(f"<{media_name}> 演员 <{person_name}> 的{source_label}头像写入失败：{err}")
            return None
        if _status not in (200, 204):
            logger.warning(f"<{media_name}> 演员 <{person_name}> 的{source_label}头像写入失败（HTTP {_status}）")
            return None
        updated_info = self._get_item_info(mediaserver, person_id)
        image_tag = ((updated_info or {}).get("ImageTags") or {}).get("Primary")
        logger.info(f"<{media_name}> 演员 <{person_name}> 已用{source_label}头像补全")
        return image_tag
    def _apply_douban_avatar(
        self,
        mediaserver: ServiceInfo,
        people: dict,
        douban_actor: dict,
        media_name: str,
        people_info: Optional[dict] = None,
    ) -> Optional[str]:
        """按头像来源下拉配置补头像："""
        if not self._avatar_source or self._avatar_source == "none":
            return None
        person_id = people.get("Id")
        if not person_id:
            return None
        info = people_info or (self._get_item_info(mediaserver, person_id) if person_id else None)
        tmdb_url = self._get_tmdb_avatar_url(people, info)
        douban_url = self._douban_avatar_url(douban_actor) if douban_actor else None
        # 头像多源拉取判断：先按设置的来源拉，拉不到再依次试其他源，
        # 全都拿不到才算头像缺失（缺失后主演算验收不合格、龙套走隐藏标记流程）
        _eff_avatar = str(self._avatar_source or "")
        if _eff_avatar in ("douban", "Douban"):
            order = [("豆瓣", douban_url, "https://movie.douban.com/"),
                     ("TMDb", tmdb_url, None)]
        elif _eff_avatar in ("themoviedb", "TMDB"):
            order = [("TMDb", tmdb_url, None),
                     ("豆瓣", douban_url, "https://movie.douban.com/")]
        elif not _eff_avatar:
            # 跟随影视演员来源：按演员来源设置排先后
            _eff_actor = str(self._actor_source or "")
            if _eff_actor in ("TMDB", "TheMovieDb"):
                order = [("TMDb", tmdb_url, None),
                         ("豆瓣", douban_url, "https://movie.douban.com/")]
            elif _eff_actor in ("Douban",):
                order = [("豆瓣", douban_url, "https://movie.douban.com/"),
                         ("TMDb", tmdb_url, None)]
            else:
                logger.debug(f"演员来源 {_eff_actor} 无头像接口，按 豆瓣→TMDb 多源补头像")
                order = [("豆瓣", douban_url, "https://movie.douban.com/"),
                         ("TMDb", tmdb_url, None)]
        else:
            order = [("豆瓣", douban_url, "https://movie.douban.com/"),
                     ("TMDb", tmdb_url, None)]
        if not any(url for _, url, _ in order):
            logger.info(f"<{media_name}> 演员 <{people.get('Name')}> 各来源均无头像地址，判定头像缺失")
            return None
        for label, url, ref in order:
            if url:
                tag = self._download_and_set_avatar(mediaserver, people, url, ref, media_name, label)
                if tag:
                    return tag
            else:
                logger.debug(f"<{media_name}> 演员 <{people.get('Name')}> {label}无头像地址，试下一来源")
        logger.info(f"<{media_name}> 演员 <{people.get('Name')}> 多源拉取后仍无头像，判定头像缺失")
        return None
    def _get_items_info(self, mediaserver: ServiceInfo, item_ids: List[Any]) -> Dict[str, dict]:
        """批量获取条目详情"""
        ids = [str(item_id) for item_id in item_ids if item_id]
        if not ids:
            return {}
        result: Dict[str, dict] = {}
        for start in range(0, len(ids), 100):
            batch = ids[start:start + 100]
            url = (
                "[HOST]/emby/Users/[USER]/Items"
                f"?Ids={','.join(batch)}&IncludeItemTypes=Person&Recursive=true"
                "&X-Emby-Token=[APIKEY]&Fields=ProviderIds,Overview,ImageTags"
            )
            res = mediaserver.instance.get_data(url=url)
            if not res or res.status_code != 200:
                continue
            for item in res.json().get("Items") or []:
                if item.get("Id"):
                    result[str(item["Id"])] = item
        return result
    def _auto_refresh_item(self, mediaserver: ServiceInfo, media: dict, media_type: MediaType):
        """
        自动刷新单个项目信息
        """
        item_id = media.get("Id")
        is_tv = media_type == MediaType.TV
        series_name = media.get("SeriesName") if is_tv else media.get("Name")
        season_name = media.get("SeasonName", None)
        episode_name = media.get("Name") or ""
        media_name = f"{series_name}-{season_name}-{episode_name}" if is_tv else f"{series_name}-{episode_name}"
        overview = media.get("Overview")
        image = (media.get("ImageTags") or {}).get("Primary")
        refresh_meta = bool(self._EPISODE_TITLE_PATTERN.search(episode_name)) or not overview or not StringUtils.is_chinese(episode_name) or not StringUtils.is_chinese(overview)
        refresh_image = not image
        if refresh_meta or refresh_image:
            if self._refresh_item_info(mediaserver, item_id, refresh_meta, refresh_image):
                logger.info(f"<{media_name}> 媒体元信息刷新成功")
                return True
            else:
                logger.warning(f"<{media_name}> 媒体元信息刷新失败，请检查配置")
        else:
            logger.info(f"<{media_name}> 媒体元信息无需刷新")
        return False
    def _refresh_item_info(self, mediaserver: ServiceInfo, item_id: int, refresh_meta: bool = True, refresh_image: bool = True):
        """
        刷新单个项目信息
        """
        url = f"[HOST]/emby/Items/{item_id}/Refresh?Recursive=true&MetadataRefreshMode=FullRefresh&ImageRefreshMode=FullRefresh&ReplaceAllMetadata={refresh_meta}&ReplaceAllImages={refresh_image}&ReplaceThumbnailImages=false&api_key=[APIKEY]"
        _log_path, _log_off = self.__emby_log_offset()
        res = mediaserver.instance.post_data(url=url)
        if res and res.status_code in [200, 204]:
            # 刷新会异步落地并清空 LockedFields，等它完成后再继续写演职人员
            self.__emby_wait_refresh_done([item_id], _log_path, _log_off)
            return True
        return False
    def _update_season_credits(self, mediaserver: ServiceInfo, series_info: dict, season_info: dict):
        """
        更新季演职人员
        """
        item_id = season_info["Id"]
        series_name = series_info["Name"]
        season_name = season_info["Name"]
        media_name = f"{series_name}-{season_name}"
        if season_info.get("People"):
            logger.info(f"<{media_name}> 季演职人员已存在，跳过更新演职人员")
            return season_info
        tmdb_id = self._get_tmdb_provider_id(series_info)
        season = season_info.get("IndexNumber")
        if not tmdb_id:
            logger.warning(f"<{media_name}> 媒体未获取到 TMDB ID，跳过更新演职人员")
            return None
        credits = self._tmdbapi.season_obj.credits(tv_id=tmdb_id, season_num=season)
        if not credits or len(credits.get("cast", [])) == 0:
            logger.warning(f"<{media_name}> 媒体未找到季演职人员信息，跳过更新演职人员")
            return None
        peoples = []
        for cast in credits.get("cast", []):
            people = {"Name": cast.get("name"), "Role": cast.get("character")}
            if cast.get("known_for_department") == "Acting":
                people["Type"] = "Actor"
            elif cast.get("known_for_department") == "Directing":
                people["Type"] = "Director"
            elif cast.get("known_for_department") == "Writing":
                people["Type"] = "Writer"
            else:
                continue
            peoples.append(people)
        if self._write_people(mediaserver, season_info, peoples, media_name, "季"):
            logger.info(f"<{media_name}> 季演职人员信息更新成功")
        else:
            logger.warning(f"<{media_name}> 季演职人员信息更新失败")
            return None
        casts = {cast.get("name"): cast.get("id") for cast in credits.get("cast", [])}
        updated_season_info = self._get_item_info(mediaserver, item_id)
        if not updated_season_info:
            logger.warning(f"<{media_name}> 季演职人员信息刷新失败")
            return None
        peoples = updated_season_info.get("People", [])
        people_infos = self._get_items_info(mediaserver, [p.get("Id") for p in peoples])
        for people in peoples:
            people_id = people.get("Id", None)
            people_name = people.get("Name", None)
            people_info = people_infos.get(str(people_id))
            if not people_info:
                logger.warning(f"<{media_name}> 季演职人员 {people_name} 信息刷新失败")
                continue
            people_tmdb_id = self._get_tmdb_provider_id(people_info)
            people_overview = people_info.get("Overview")
            people_image = (people_info.get("ImageTags") or {}).get("Primary")
            if not people_overview or not people_image:
                if not people_tmdb_id:
                    self._set_tmdb_provider_id(people_info, casts.get(people_name))
                    self._update_item_info(mediaserver, people_id, people_info)
                if self._refresh_item_info(mediaserver, people_id, not people_overview, not people_image):
                    logger.info(f"<{media_name}> 季演职人员 <{people_name}> 信息刷新成功")
                else:
                    logger.warning(f"<{media_name}> 季演职人员 <{people_name}> 信息刷新失败")
        return updated_season_info
    def _update_tv_credits(self, mediaserver: ServiceInfo, series_info: dict, season_info: dict):
        """
        更新系列演职人员
        """
        series_name = series_info["Name"]
        series_peoples = {(people.get("Name"), people.get("Type") or ""): people
                          for people in series_info.get("People") or [] if people.get("Name")}
        season_peoples = {(people.get("Name"), people.get("Type") or ""): people
                          for people in season_info.get("People") or [] if people.get("Name")}
        updated_series_peoples = []
        for key, series_people in series_peoples.items():
            series_people["Role"] = season_peoples.get(
                key, {}).get("Role") or series_people.get("Role")
            updated_series_peoples.append(series_people)
        for key, season_people in season_peoples.items():
            if key not in series_peoples:
                updated_series_peoples.append(season_people)
        if self._write_people(mediaserver, series_info, updated_series_peoples, series_name, "系列"):
            logger.info(f"<{series_name}> 系列演职人员信息更新成功")
            return series_info
        else:
            logger.warning(f"<{series_name}> 系列演职人员信息更新失败")
            return None
    def _update_item_info(self, mediaserver: ServiceInfo, item_id: int, item_info: dict):
        """
        更新媒体信息
        """
        url = f"[HOST]/emby/Items/{item_id}?reqformat=json&api_key=[APIKEY]"
        headers = {"Content-Type": "application/json"}
        res = mediaserver.instance.post_data(url=url, data=json.dumps(item_info), headers=headers)
        if res and res.status_code in [200, 204]:
            return True
        return False
    def _get_douban_mobile_celebrities(self, title: str, year: str, mtype) -> Dict[str, dict]:
        """从豆瓣移动端接口取中文演职员和角色名，绕开网页验证页。"""
        if not title:
            return {}
        try:
            result = self._doubanapi.search(title)
            douban_id = ""
            for item in (result or {}).get("items") or []:
                if mtype and item.get("type_name") != mtype.value:
                    continue
                target = item.get("target") or {}
                if year and target.get("year") != year:
                    continue
                if self.sequence_matcher(target.get("title") or "", title) >= 0.8:
                    douban_id = target.get("id")
                    break
            if not douban_id:
                return {}
            url = f"https://m.douban.com/rexxar/api/v2/movie/{douban_id}/celebrities?start=0&count=200"
            res = RequestUtils(
                headers={"User-Agent": "Mozilla/5.0 (iPhone; CPU iPhone OS 16_0 like Mac OS X)",
                         "Referer": "https://m.douban.com/"},
                timeout=20,
            ).get_res(url)
            if not res or res.status_code != 200:
                return {}
            data = res.json()
            bp: Dict[str, dict] = {}
            for group in ("actors", "directors"):
                for person in data.get(group) or []:
                    name = person.get("name")
                    if not name:
                        continue
                    character = re.sub(r"^饰\s*", "", str(person.get("character") or "")).strip()
                    item = {"name": name, "character": character,
                            "latin_name": person.get("latin_name")}
                    for key in (name, person.get("latin_name")):
                        if key:
                            bp.setdefault(key, item)
            logger.info(f"<{title}> 豆瓣移动端取到中文角色名 {len(bp)} 条")
            return bp
        except Exception as err:
            logger.debug(f"<{title}> 豆瓣移动端演职员读取失败：{err}")
            return {}

    def _load_douban_peoples(
        self,
        media_type: MediaType,
        series_info: dict,
        season_info: Optional[dict],
    ) -> Optional[Dict[str, dict]]:
        """取当前媒体的豆瓣演职人员映射"""
        # v2：旧版缓存可能只含主演不含配角，加版本号让旧缓存全部失效
        cache_key = f"douban_peoples:v2:{(season_info or series_info).get('Id')}"
        cached = self._cache_get(cache_key)
        if cached is not None:
            return cached
        douban_info = self._get_douban_info(media_type, series_info, season_info) or {}
        douban_peoples: Dict[str, dict] = {}
        _cnt = 0
        for actor in (douban_info.get("actors") or []) + (douban_info.get("directors") or []):
            actor_name = actor.get("name")
            if not actor_name:
                continue
            douban_peoples.setdefault(actor_name, actor)
            _cnt += 1
            if actor.get("latin_name"):
                douban_peoples.setdefault(actor["latin_name"], actor)
        # 自带接口为主；返回人数少于 total 说明接口截断了数据，用移动端接口补齐缺失演员
        _total = douban_info.get("total")
        if not douban_peoples or (isinstance(_total, int) and _total > _cnt):
            mobile = self._get_douban_mobile_celebrities(
                str(series_info.get("Name") or ""),
                str((season_info or series_info).get("PremiereDate") or "")[:4],
                media_type,
            )
            if mobile:
                for _n, _p in mobile.items():
                    douban_peoples.setdefault(_n, _p)
        if not douban_peoples:
            return None
        self._cache.set(cache_key, douban_peoples, None, self._region)
        return douban_peoples
    def __actor_name_source(self) -> str:
        """名字来源：空=跟随影视演员来源；仍是影视源则用该源，否则豆瓣。"""
        src = self._name_source
        if src:
            return src
        return self._actor_source if self._actor_source in _MOVIE_SOURCES else "Douban"
    def __name_prefer_douban(self) -> bool:
        """名字来源只是优选顺序：设置的源优先，另一个源兜底。"""
        src = self._name_source
        if src == "none":
            return False
        if src in ("Douban", "douban"):
            return True
        if src in ("TMDB", "themoviedb"):
            return False
        return str(self._actor_source or "") in ("Douban",)
    def _apply_chinese_people(
        self,
        mediaserver: ServiceInfo,
        peoples: List[dict],
        douban_peoples: Dict[str, dict],
        media_name: str,
        casts_loader: Callable[[], Dict[str, str]],
    ) -> None:
        """就地改写演职人员条目的名称、角色与头像"""
        tmdb_casts: Optional[Dict[str, str]] = None
        self._current_mediaserver = mediaserver
        name_src = self.__actor_name_source()
        do_rename = bool(name_src) and name_src != "none"
        people_infos = self._get_items_info(mediaserver, [
            people.get("Id") for people in peoples if self._needs_person_entity(people, douban_peoples)
        ])
        claimed_ids: set = set()
        for people in peoples:
            original_name = people.get("Name")
            pinfo = people_infos.get(str(people.get("Id")))
            douban_actor = douban_peoples.get(original_name)
            # 姓名/角色来源优先级：TMDb 中文别名第一 → 豆瓣演职表第二 → LLM 兜底
            tmdb_name: Optional[str] = None
            people_tmdb_id = self._get_tmdb_provider_id(pinfo) if pinfo else None
            if not people_tmdb_id:
                if tmdb_casts is None:
                    tmdb_casts = casts_loader()
                people_tmdb_id = self._resolve_tmdb_id_by_name(original_name, tmdb_casts)
            if people_tmdb_id:
                if str(people_tmdb_id) in claimed_ids:
                    logger.warning(
                        f"人员 <{original_name}> 解析到的 TMDb 编号 {people_tmdb_id} "
                        f"已被本条目其他人员占用，跳过别名改名以防串名"
                    )
                else:
                    also_known_as = self._get_person_aliases(people_tmdb_id)
                    _orig_latin = bool(re.search(r"[A-Za-z]{2,}", original_name or ""))
                    # 原名已是中文时不改中文别名，避免简繁/多个别名之间每轮来回改名
                    cn_alias = self._pick_zh_alias(also_known_as, original_name) if _orig_latin else None
                    # 豆瓣匹配：原英文名 / 拉丁名 / TMDb 别名任一命中即可拿到中文角色名
                    for alias in [original_name, cn_alias] + list(also_known_as):
                        if alias and douban_peoples.get(alias):
                            douban_actor = douban_peoples.get(alias)
                            break
                    if cn_alias or douban_actor:
                        claimed_ids.add(str(people_tmdb_id))
                    if cn_alias:
                        tmdb_name = cn_alias
            else:
                logger.info(f"人员 <{original_name}> 未获取到 tmdbid，跳过更新演职人员角色中文")
            if do_rename and (not StringUtils.is_chinese(original_name) or not StringUtils.is_chinese(people.get("Role"))):
                _rename_name = bool(re.search(r"[A-Za-z]{2,}", original_name or "")) \
                    or not StringUtils.is_chinese(original_name)
                # 名字来源是优选顺序：设置的源优先，缺失时用另一源兜底
                if self.__name_prefer_douban():
                    new_name = ((douban_actor or {}).get("name") or tmdb_name) \
                        if _rename_name else None
                else:
                    new_name = (tmdb_name or (douban_actor or {}).get("name")) \
                        if _rename_name else None
                if new_name and new_name != original_name:
                    if tmdb_casts is None:
                        tmdb_casts = casts_loader()
                    self._prepare_person_entity(
                        mediaserver, people.get("Id"), original_name,
                        new_name, tmdb_casts, pinfo,
                    )
                if new_name:
                    people["Name"] = new_name
                if tmdb_name and tmdb_name != original_name:
                    logger.info(f"人员 <{original_name}> 用 TMDb 中文别名 <{tmdb_name}> 补全姓名")
                # 豆瓣没给角色名时保留原值，留给 LLM 翻译兜底，不要直接清空
                people["Role"] = (douban_actor or {}).get("character") or people.get("Role")
                if (people.get("Type") or "") in self._ROLE_PERSON_TYPES:
                    people["Role"] = self._clean_role(people.get("Role"))
                else:
                    people.pop("Role", None)
            # 豆瓣拿到角色名后，名字相同的跳过，不同的必须覆盖（旧值可能是错译中文）
            if douban_actor and str(douban_actor.get("character") or "").strip():
                _cn_role = self._clean_role(douban_actor.get("character"))
                if (people.get("Type") or "") in self._ROLE_PERSON_TYPES:
                    if _cn_role and _cn_role != people.get("Role"):
                        people["Role"] = _cn_role
                else:
                    people.pop("Role", None)
            if self._avatar_source and self._avatar_source != "none" and not people.get("PrimaryImageTag"):
                if tmdb_casts is None:
                    tmdb_casts = casts_loader()
                self._current_tmdb_casts = tmdb_casts
                image_tag = self._apply_douban_avatar(
                    mediaserver, people, douban_actor, media_name, pinfo)
                if image_tag:
                    people["PrimaryImageTag"] = image_tag
        # 姓名兜底：TMDb 中文别名与豆瓣都没有给出中文名的，用 LLM 翻译剩余英文姓名
        if do_rename:
            name_todo: Dict[str, List[dict]] = {}
            cached_apply: List[tuple] = []
            for people in peoples:
                name = (people.get("Name") or "").strip()
                if not name or not self._has_latin_words(name):
                    continue
                cached = self._cache_get(f"namecn:{name}")
                if cached and StringUtils.is_chinese(cached) \
                        and not self._has_latin_words(cached):
                    cached_apply.append((people, name, str(cached).strip()))
                else:
                    name_todo.setdefault(name, []).append(people)
            if name_todo:
                translated = self._llm_translate_batch(list(name_todo.keys()))
                for src, cn in (translated or {}).items():
                    cn = (cn or "").strip().strip("。 ")
                    if not cn or cn == src or not StringUtils.is_chinese(cn) \
                            or self._has_latin_words(cn):
                        continue
                    for people in name_todo.get(src, []):
                        cached_apply.append((people, src, cn))
                    self._cache.set(f"namecn:{src}", cn, None, self._region)
                    logger.info(f"人员 <{src}> 用 LLM 翻译为 <{cn}>")
            for people, src, cn in cached_apply:
                if tmdb_casts is None:
                    tmdb_casts = casts_loader()
                pinfo = people_infos.get(str(people.get("Id")))
                try:
                    if people.get("Id"):
                        self._prepare_person_entity(
                            mediaserver, people.get("Id"), src, cn, tmdb_casts, pinfo)
                except Exception as err:
                    logger.warning(f"人员 <{src}> 改名 <{cn}> 失败：{err}")
                people["Name"] = cn
        # 最后兜底：豆瓣角色匹配与 TMDb 中文别名都没给出中文角色的，用 LLM 翻译
        self._translate_roles_llm(peoples)
        self._fill_person_overviews(
            mediaserver, peoples, people_infos, casts_loader, tmdb_casts)
    def _fill_person_overviews(
        self,
        mediaserver: ServiceInfo,
        peoples: List[dict],
        people_infos: Dict[str, dict],
        casts_loader: Callable[[], Dict[str, str]],
        tmdb_casts: Optional[Dict[str, str]],
    ) -> None:
        """给缺简介的人物实体补中文简介（豆瓣 person_detail 被反爬挡掉，统一走 TMDb zh-CN）"""
        if self._overview_source == "none":
            return
        need_bio = []
        for people in peoples:
            pid = people.get("Id")
            if not pid:
                continue
            info = people_infos.get(str(pid))
            if info is None or info.get("Overview"):
                continue
            need_bio.append((str(pid), info))
        if not need_bio:
            return
        if tmdb_casts is None:
            tmdb_casts = casts_loader()
        for emby_id, info in need_bio:
            tmdb_id = self._get_tmdb_provider_id(info)
            if not tmdb_id:
                tmdb_id = self._resolve_tmdb_id_by_name(info.get("Name"), tmdb_casts)
            if not tmdb_id:
                continue
            bio = self._get_person_biography(str(tmdb_id))
            if not bio:
                continue
            info["Overview"] = bio
            if self._update_item_info(mediaserver, emby_id, info):
                logger.info(f"人员 <{info.get('Name')}> 人物简介补全成功（TMDb zh-CN）")
            else:
                logger.warning(f"人员 <{info.get('Name')}> 人物简介写入失败")
    def _get_person_biography(self, person_id: str) -> Optional[str]:
        """取 TMDb 人物中文简介，按人物编号缓存"""
        key = f"person_bio:{person_id}"
        cached = self._cache_get(key)
        if cached is not None:
            return cached or None
        bio = None
        try:
            detail = self._tmdbapi.get_person_detail(person_id) if self._tmdbapi else None
            raw = (detail or {}).get("biography") or ""
            raw = re.sub(r"\[\[([^\]|]+)(?:\|[^]]*)?\]\]", r"\1", raw)
            raw = re.sub(r"/[a-z-]+/[a-z]+/\d+\|([^)]+)\)?", r"\1", raw)
            raw = raw.replace("\n", " ").strip()
            zh = sum(1 for ch in raw if '\u4e00' <= ch <= '\u9fff')
            if len(raw) >= 12 and zh >= max(4, int(len(raw) * 0.3)):
                bio = raw
        except Exception as err:
            logger.debug(f"TMDb 人物 {person_id} 简介获取失败：{err}")
            bio = None
        self._cache.set(key, bio or "", None, self._region)
        return bio
    @staticmethod
    def _needs_person_entity(people: dict, douban_peoples: Dict[str, dict]) -> Optional[str]:
        """判断一条演职人员是否会走到「读人物实体」的分支，是则返回其实体 ID"""
        if not people.get("Id"):
            return None
        if douban_peoples.get(people.get("Name")):
            return None
        if StringUtils.is_chinese(people.get("Name")) and StringUtils.is_chinese(people.get("Role")):
            return None
        return str(people["Id"])
    @staticmethod
    def _clean_role(role: Optional[str]) -> str:
        """清洗角色名里的中文标注与英文占位词"""
        role = role or ""
        role = re.sub(r"饰\s+", "", role)
        role = re.sub(r"饰演\s+", "", role)
        role = re.sub(r"配\s+", "（配音）", role)
        role = re.sub(r"配音\s+", "（配音）", role)
        role = re.sub(r"演员", "", role)
        role = re.sub(r"自己", "", role)
        role = re.sub(r"\s*[（(]?\s*\bvoice\b\s*[）)]?\s*", "（配音）", role, flags=re.IGNORECASE)
        role = re.sub(r"\s*[（(]?\s*\buncredited\b\s*[）)]?\s*", "（未署名）", role, flags=re.IGNORECASE)
        role = re.sub(r"\s*[（(]?\s*\bdirector\b\s*[）)]?\s*", "（导演）", role, flags=re.IGNORECASE)
        # 「Film（导演）」这类英文职位前缀只保留中文标注
        role = re.sub(r"^[A-Za-z .&'-]+(?=\s*[（(](?:导演|编剧|制片|监制|配音)[)）])",
                      "", role).strip()
        # 译文尾部残留英文原名（如「擎天柱 Optimus Prime」）去掉
        role = re.sub(r"([\u4e00-\u9fff])\s+[A-Za-z][A-Za-z .'\-]*$", r"\1", role)
        return role
    @staticmethod
    def _has_latin_words(text: str) -> bool:
        """是否仍含未翻译的英文单词（CNN 等全大写缩写不算）。"""
        for tok in re.findall(r"[A-Za-z]{2,}", text or ""):
            if tok.isupper() and len(tok) <= 5:
                continue
            return True
        return False
    _TRAD_HINT = set(
        "偉僑儀許陳張劉黃吳鄭謝馮蘇葉蕭盧羅湯溫傑國華東車馬門書雲電影視網紅綠藍"
        "龍鳳鳥魚點線麵愛戀夢見覺說話語誰認識讓請議員選舉權歡樂園區塊報紙開關問題"
        "陽陰隊員長風飛食飯館麼個們來時實寫讀聽師傳兒兩歲萬與專業絲樓標樣橋機氣為"
        "無麗豐貝貞賢貴買賣費資資訊賽輸運遠邊鄉醫釋錄錢鎖鐵銀間陣險隱雙雜雞離難靈"
        "頁頂項順須預領題顏願類顧飾養餐餘駕驗體髮鬥鬧鬱"
    )
    @classmethod
    def _pick_zh_alias(cls, aliases: Optional[List[str]], original_name: Optional[str]) -> Optional[str]:
        """从 TMDb 别名里稳定挑一个中文名"""
        cands = [a for a in (aliases or [])
                 if a and a != original_name and StringUtils.is_chinese(a)]
        if not cands:
            return None
        return min(cands, key=lambda a: (
            sum(1 for ch in a if ch in cls._TRAD_HINT), len(a), a))
    def _write_nfo_actors(
        self,
        mediaserver: ServiceInfo,
        info: dict,
        peoples: List[dict],
        media_name: str,
    ) -> None:
        """NFO 演员补写（A 方案）：actor 模式重建 Emby 演员成功后，把同一份名单同步写进"""
        raw = (info.get("Path") or "").strip()
        if not raw:
            return
        p = Path(raw)
        try:
            if p.is_dir():
                itype = (info.get("Type") or "").lower()
                nfo_path = p / ("season.nfo" if itype == "season" else "tvshow.nfo")
            else:
                nfo_path = p.with_suffix(".nfo")
            if not nfo_path.exists():
                logger.info(f"<{media_name}> NFO 不存在（{nfo_path.name}），跳过 NFO 演员补写")
                return
            ids = [str(p.get("Id")) for p in peoples if p.get("Id")]
            entity_infos = self._get_items_info(mediaserver, ids) if ids else {}
            from xml.sax.saxutils import escape as xml_escape
            blocks = []
            for people in peoples:
                if (people.get("Type") or "") not in self._ROLE_PERSON_TYPES:
                    continue
                name = (people.get("Name") or "").strip()
                if not name:
                    continue
                # 仍残留英文的姓名/角色不写回 NFO：否则下一轮增量会把它判成
                # 「英文演员 NFO」反复重刮，形成循环；等 Emby 侧翻译成功后再写
                if self._has_latin_words(name):
                    continue
                einfo = entity_infos.get(str(people.get("Id"))) or {}
                tmdb_id = self._get_tmdb_provider_id(people) or self._get_tmdb_provider_id(einfo)
                # 几处都找不到头像的龙套：不写进 NFO（实体无头像，有无编号都一样）
                if not ((einfo.get("ImageTags") or {}).get("Primary")
                        or (people.get("ImageTags") or {}).get("Primary")):
                    continue
                lines = [
                    "  <actor>",
                    f"    <name>{xml_escape(name)}</name>",
                    "    <type>Actor</type>",
                ]
                role = self._clean_role((people.get("Role") or "").strip())
                if role and self._has_latin_words(role):
                    role = ""
                if role:
                    lines.append(f"    <role>{xml_escape(role)}</role>")
                if tmdb_id:
                    tid = xml_escape(str(tmdb_id))
                    lines.append(f"    <tmdbid>{tid}</tmdbid>")
                    lines.append(f"    <profile>https://www.themoviedb.org/person/{tid}</profile>")
                lines.append("  </actor>")
                blocks.append("\n".join(lines))
            if not blocks:
                logger.info(f"<{media_name}> 无有效演员，跳过 NFO 演员补写")
                return
            text = nfo_path.read_text(encoding="utf-8")
            _old_names = re.findall(r"<actor\b[^>]*>.*?<name>([^<]+)</name>", text, re.S | re.I)
            _new_names = [
                re.search(r"<name>([^<]+)</name>", b).group(1) for b in blocks
            ]
            if _old_names == _new_names and _NFO_ACTOR_MARKER in text:
                # 名单完全一致：不重写文件，避免无意义的 mtime/指纹变化
                return
            # 旧 actor 节点整块移除，避免重复累积
            text = re.sub(r"[ \t]*<actor>.*?</actor>\s*", "", text, flags=re.S)
            text = re.sub(r"[ \t]*<!--\s*lse-actors-zh\s*-->\s*", "", text)
            root_end = next(
                (tag for tag in ("</episodedetails>", "</movie>", "</tvshow>", "</season>")
                 if tag in text), None)
            if not root_end:
                logger.warning(f"<{media_name}> NFO 非标准结构（{nfo_path.name}），跳过 NFO 演员补写")
                return
            text = text.replace(
                root_end,
                "\n".join(blocks) + "\n  " + _NFO_ACTOR_MARKER + "\n" + root_end,
            )
            nfo_path.write_text(text, encoding="utf-8")
            logger.info(f"<{media_name}> {nfo_path.name} 演员补写成功（{len(blocks)} 人）")
            # 演员补写/角色中文化改写了 NFO：纳入本轮回传清单，避免像主刮削流程那样漏传
            if hasattr(self, "_scraped_paths"):
                with self._scrape_state_lock:
                    _dir_key = str(nfo_path.parent)
                    if _dir_key not in self._scraped_paths:
                        self._scraped_paths.append(_dir_key)
            # 插件自己刚改写了 NFO：同步刷新 CMS 回写指纹，避免下次增量把本次补写
            # 误判为 CMS 外部覆盖；已记录过的目录才更新，不凭空新增指纹目录
            try:
                _guard = self.__cms_guard_load()
                if str(nfo_path.parent) in (_guard.get("dirs") or {}):
                    self.__cms_guard_record_dir(nfo_path.parent)
                    self.__cms_guard_save()
            except Exception:
                pass
        except Exception as err:
            logger.warning(f"<{media_name}> NFO 演员补写失败：{err}")
    def _translate_roles_llm(self, peoples: List[dict]) -> None:
        """角色名中文兜底的最后一级：豆瓣角色匹配与 TMDb 中文别名都没给出中文时，"""
        todo: Dict[str, List[dict]] = {}
        for people in peoples:
            role = (people.get("Role") or "").strip()
            if not role or not re.search(r"[A-Za-z]{2,}", role):
                continue
            cached = self._cache_get(f"rolecn:{role}")
            if cached and StringUtils.is_chinese(cached) and not self._has_latin_words(cached):
                people["Role"] = self._clean_role(cached)
            else:
                todo.setdefault(role, []).append(people)
        if not todo:
            return
        translated = self._llm_translate_batch(list(todo.keys()))
        if not translated:
            return
        for src, cn in translated.items():
            cn = self._clean_role((cn or "").strip().strip("。 "))
            if not cn or not StringUtils.is_chinese(cn) or cn == src \
                    or self._has_latin_words(cn):
                continue
            for people in todo.get(src, []):
                people["Role"] = cn
            self._cache.set(f"rolecn:{src}", cn, None, self._region)
            logger.info(f"角色 <{src}> 用 LLM 翻译为 <{cn}>")
    def _llm_translate_batch(self, roles: List[str]) -> Dict[str, str]:
        """调 MP 全局 LLM 配置（LLM_BASE_URL/LLM_API_KEY/LLM_MODEL）批量翻译角色名"""
        base_url = (settings.LLM_BASE_URL or "").strip()
        api_key = (settings.LLM_API_KEY or "").strip()
        model = (settings.LLM_MODEL or "").strip()
        if not base_url or not api_key or not model:
            logger.warning("未配置全局 LLM（LLM_BASE_URL/LLM_API_KEY/LLM_MODEL），跳过角色名翻译")
            return {}
        url = base_url.rstrip("/") + "/chat/completions"

        def _req(chunk: List[str], timeout: int = 60):
            prompt = (
                "你是影视演职人员名称翻译器。把下列影视演职人员的姓名或角色名翻译成简体中文，"
                "使用公认的习惯译名，没有公认译名的按含义意译，译名参考豆瓣通行译法；"
                "原文里的中文标注保持原样，仅翻译其中的英文部分。"
                "仅输出一个 JSON 对象：键为原文，值为中文译名，不要输出任何其他文字。待翻译列表："
                + json.dumps(chunk, ensure_ascii=False)
            )
            for attempt in range(2):
                try:
                    res = RequestUtils(timeout=timeout, headers={"Authorization": f"Bearer {api_key}"}).post(
                        url,
                        json={
                            "model": model,
                            "messages": [{"role": "user", "content": prompt}],
                            "temperature": 0,
                        },
                    )
                    if not res or res.status_code != 200:
                        logger.warning(
                            f"角色名翻译请求失败（第 {attempt + 1}/2 次）："
                            f"HTTP {getattr(res, 'status_code', '无响应')}，本批 {len(chunk)} 条"
                        )
                        if attempt < 1:
                            time.sleep(2)
                            continue
                        return None
                    content = ((res.json().get("choices") or [{}])[0].get("message") or {}).get("content") or ""
                    content = re.sub(r"^```(?:json)?\s*|\s*```$", "", content.strip(), flags=re.S)
                    try:
                        result = json.loads(content)
                    except Exception:
                        logger.warning(f"角色名翻译返回非 JSON，本批 {len(chunk)} 条")
                        return None
                    if not isinstance(result, dict):
                        return None
                    return {
                        k: v for k, v in result.items()
                        if isinstance(k, str) and isinstance(v, str)
                    }
                except Exception as err:
                    logger.warning(
                        f"角色名 LLM 翻译异常（第 {attempt + 1}/2 次）：{err}，本批 {len(chunk)} 条"
                    )
                    if attempt < 1:
                        time.sleep(2)
                        continue
                    return None
            return None

        out: Dict[str, str] = {}
        queue = [roles[i:i + 20] for i in range(0, len(roles), 20)]
        while queue:
            part = queue.pop(0)
            if not part:
                continue
            got = _req(part)
            if got is not None:
                out.update(got)
                continue
            # 整批失败时对半拆分重试，避免个别长角色名拖垮整批
            if len(part) > 2:
                mid = len(part) // 2
                queue.insert(0, part[mid:])
                queue.insert(0, part[:mid])
        return out
    def _write_people(
        self,
        mediaserver: ServiceInfo,
        item_info: dict,
        peoples: List[dict],
        media_name: str,
        label: str,
    ) -> bool:
        """演职人员写回条目的唯一出口"""
        if peoples:
            merged_peoples = self._merge_people_roles(peoples)
            if len(merged_peoples) != len(peoples):
                logger.info(f"<{media_name}> {label}演职人员按名称与类型合并：{len(peoples)} 条 -> {len(merged_peoples)} 条")
            item_info["People"] = self._sort_peoples_for_display(merged_peoples)
        self._lock_cast_field(item_info)
        return self._update_item_info(mediaserver, item_info["Id"], item_info)
    def _rebuild_peoples_from_credits(
        self,
        mediaserver: ServiceInfo,
        media_type: MediaType,
        series_info: dict,
        season_info: Optional[dict],
        target_info: dict,
        episode_info: Optional[dict] = None,
    ) -> Optional[List[dict]]:
        """以 TMDb credits(cast+crew) 为权威重建演职人员列表。"""
        credits = self._get_tmdb_credits(media_type, series_info, season_info, episode_info)
        cast = credits.get("cast") or []
        crew = credits.get("crew") or []
        if not cast and not crew:
            return None
        authority: Dict[str, dict] = {}
        def _add(person: dict, default_order: int, is_cast: bool) -> None:
            pid = person.get("id")
            name = person.get("name")
            if not pid or not name:
                return
            key = str(pid)
            job = str(person.get("job") or "")
            department = str(person.get("department") or "")
            director = (job == "Director" or department == "Directing") and \
                "assistant" not in job.lower() and "second" not in job.lower()
            if not is_cast and not director:
                return
            role = person.get("character") if is_cast else None
            entry = authority.setdefault(key, {
                "pid": key, "name": name, "role": role,
                "director": director, "order": default_order,
            })
            if director:
                entry["director"] = True
            if not entry.get("role") and role:
                entry["role"] = role
            if default_order < entry["order"]:
                entry["order"] = default_order
        for i, person in enumerate(cast):
            _add(person, i, True)
        for person in crew:
            _add(person, 9999, False)
        if not authority:
            return None
        existing = list(target_info.get("People") or [])
        entity_infos = self._get_items_info(
            mediaserver, [p.get("Id") for p in existing if p.get("Id")])
        by_tmdb: Dict[str, dict] = {}
        by_name: Dict[str, dict] = {}
        for people in existing:
            info = entity_infos.get(str(people.get("Id"))) or {}
            pid = self._get_tmdb_provider_id(info) or self._get_tmdb_provider_id(people)
            if pid:
                by_tmdb.setdefault(str(pid), people)
            nm = self._normalize_person_name(people.get("Name"))
            if nm:
                by_name.setdefault(nm, people)
        rebuilt: List[dict] = []
        used_ids: set = set()
        ordered = sorted(authority.values(),
                         key=lambda e: (0 if e["director"] else 1, e["order"]))
        for entry in ordered:
            people = by_tmdb.get(entry["pid"])
            if people is None:
                nm = self._normalize_person_name(entry["name"])
                people = by_name.get(nm)
            if people is not None and str(people.get("Id")) in used_ids:
                people = None
            if people is not None:
                item = dict(people)
                # 复用旧实体时也要带上 credits 的 TMDb 编号：Emby 里老条目常没有
                # ProviderIds.Tmdb（国剧尤甚），丢了它 NFO 补写与实体锚定都没法用
                if not self._get_tmdb_provider_id(item):
                    pids = dict(item.get("ProviderIds") or {})
                    pids["Tmdb"] = entry["pid"]
                    item["ProviderIds"] = pids
                used_ids.add(str(item.get("Id")))
            else:
                item = {"Name": entry["name"], "ProviderIds": {"Tmdb": entry["pid"]}}
            item["Type"] = "Director" if entry["director"] else "Actor"
            if entry["director"]:
                item.pop("Role", None)
            elif entry.get("role"):
                item["Role"] = entry["role"]
            rebuilt.append(item)
        logger.info(f"<{target_info.get('Name')}> 演职人员按 TMDb credits 重建："
                    f"{len(existing)} 人 -> {len(rebuilt)} 人")
        return rebuilt
    def _update_chinese_role(
        self,
        mediaserver: ServiceInfo,
        media_type: MediaType,
        series_info: dict,
        season_info: Optional[dict],
    ) -> bool:
        """更新演职人员角色中文"""
        if media_type == MediaType.TV and season_info:
            target_info = season_info
            media_name = f"{series_info.get('Name')}-{season_info.get('Name')}"
        else:
            target_info = series_info
            media_name = series_info.get("Name")
        douban_peoples = self._load_douban_peoples(media_type, series_info, season_info)
        if douban_peoples is None:
            # 豆瓣不可用/无该片条目时不能中断：后面还有 TMDb 中文别名和 LLM 翻译兜底，
            # 否则像喜爱夜蒲3这种豆瓣查不到的片会完全跳过 Emby 演职人员中文化
            logger.warning(f"<{media_name}> 获取豆瓣媒体信息失败，改用 TMDb 别名/LLM 兜底继续")
            douban_peoples = {}
        peoples = target_info.get("People") or []
        rebuilt = self._rebuild_peoples_from_credits(
            mediaserver, media_type, series_info, season_info, target_info)
        if rebuilt is not None:
            staged = dict(target_info)
            staged["People"] = rebuilt
            self._lock_cast_field(staged)
            if self._update_item_info(mediaserver, staged["Id"], staged):
                fresh = self._get_item_info(mediaserver, staged["Id"])
                if fresh and fresh.get("People"):
                    target_info.update(fresh)
                    peoples = fresh["People"]
                else:
                    peoples = rebuilt
            else:
                logger.warning(f"<{media_name}> 重建名单写回失败，沿用旧列表")
                peoples = target_info.get("People") or []
        self._apply_chinese_people(
            mediaserver,
            peoples,
            douban_peoples,
            media_name,
            lambda: self._load_tmdb_casts(media_type, series_info, season_info),
        )
        if self._write_people(mediaserver, target_info, peoples, media_name, ""):
            logger.info(f"<{media_name}> 媒体演职人员角色中文更新成功")
            # A 方案：系列/季/电影的 NFO 同步补写 <actor>
            self._write_nfo_actors(mediaserver, target_info, peoples, media_name)
            return True
        logger.warning(f"<{media_name}> 媒体演职人员角色中文更新失败")
        return False
    def _update_episode_credits(
        self,
        mediaserver: ServiceInfo,
        media: dict,
        series_id: str,
        season_id: Optional[str],
    ) -> Tuple[Optional[dict], Optional[dict]]:
        """更新单集自己的演职人员中文"""
        episode_id = media.get("Id")
        if not episode_id:
            return None, None
        key = f"{mediaserver.name}:handled_episodes"
        # 全库模式（_actor_full）无视已处理缓存：缓存里可能是缺演员时记下的，
        # 清缓存时机一旦错过就会重演「跑过但没改」——全库跑就该逐集实打实重建
        if not (getattr(self, "_actor_full", False) or getattr(self, "_force_people_rewrite", False)) \
                and episode_id in self._cache_get(key, []):
            return None, None
        episode_info = self._get_item_info(mediaserver, episode_id)
        if not episode_info:
            logger.warning(f"<{media.get('Name')}> 获取单集元信息失败，跳过单集演职人员更新")
            return None, None
        series_info = self._get_item_info(mediaserver, series_id)
        if not series_info:
            logger.warning(f"<{media.get('Name')}> 获取系列元信息失败，跳过单集演职人员更新")
            return None, None
        season_info = self._get_item_info(mediaserver, season_id) if season_id else None
        media_name = f"{series_info.get('Name')}-{media.get('Name')}"
        # 分集以本集 credits 重建名单：单集页只显示本集真实出场的人。
        # 本集在资料库没有演职员数据时，清掉旧名单（旧数据常是误贴的整剧名单）。
        peoples = self._rebuild_peoples_from_credits(
            mediaserver, MediaType.TV, series_info, season_info, episode_info, episode_info)
        if peoples is None:
            if episode_info.get("People"):
                episode_info["People"] = []
                self._lock_cast_field(episode_info)
                if self._update_item_info(mediaserver, episode_info["Id"], episode_info):
                    logger.info(f"<{media_name}> 本集资料库无演职员数据，已清空误贴的旧名单")
                self._remember_handled(key, episode_id)
            return series_info, season_info
        if not peoples:
            self._remember_handled(key, episode_id)
            return series_info, season_info
        douban_peoples = self._load_douban_peoples(MediaType.TV, series_info, season_info)
        if douban_peoples is None:
            logger.warning(f"<{media_name}> 获取豆瓣媒体信息失败，改用 TMDb 别名/LLM 兜底继续")
            douban_peoples = {}
        self._apply_chinese_people(
            mediaserver,
            peoples,
            douban_peoples,
            media_name,
            lambda: self._load_tmdb_casts(MediaType.TV, series_info, season_info, episode_info),
        )
        if self._write_people(mediaserver, episode_info, peoples, media_name, "单集"):
            logger.info(f"<{media_name}> 单集演职人员更新成功（重建 {len(peoples)} 人）")
            self._remember_handled(key, episode_id)
            # A 方案：顺手把分集 NFO 也补写主演
            self._write_nfo_actors(mediaserver, episode_info, peoples, media_name)
        else:
            logger.warning(f"<{media_name}> 单集演职人员更新失败")
        return series_info, season_info
    def __marks_file(self) -> Path:
        """验收失败标记的落盘文件：重启/更新后自动恢复，不再依赖内存缓存。"""
        base = str(getattr(settings, "CONFIG_DIR", "") or "/config")
        return Path(base) / "plugins" / "libraryscraperenhance" / "acceptance_failed.json"
    def __marks_write(self, failed: dict) -> None:
        """把验收失败标记同时写入内存缓存与磁盘文件（双写，保证重启不丢）。"""
        try:
            self._cache.set("acceptance_failed", dict(failed), None, self._region)
            p = self.__marks_file()
            p.parent.mkdir(parents=True, exist_ok=True)
            tmp = p.with_suffix(".json.tmp")
            tmp.write_text(json.dumps(failed, ensure_ascii=False, indent=0), encoding="utf-8")
            tmp.replace(p)
        except Exception as err:
            logger.warn(f"验收标记落盘失败：{err}")
    def __acceptance_failed_map(self) -> dict:
        """读取验收失败标记：磁盘文件为准，合并内存缓存（兼容热重载过渡期旧实例写入）。"""
        try:
            merged = dict(self._cache_get("acceptance_failed", {}) or {})
            p = self.__marks_file()
            if p.exists():
                disk = json.loads(p.read_text(encoding="utf-8") or "{}")
                if isinstance(disk, dict):
                    merged.update(disk)
            return merged
        except Exception:
            return {}
    def __acceptance_media_dir(self, media: dict, media_type) -> Path:
        """验收结果挂到媒体目录：分集挂到剧集根目录（回传按目录整体走）。"""
        raw = str(media.get("Path") or "")
        p = Path(raw)
        d = p.parent if p.suffix else p
        if media_type == MediaType.TV and d.name.lower().startswith("season"):
            d = d.parent
        return d
    def __acceptance_clear_dir(self, dir_path) -> None:
        """重新刮削过该目录后，清除它的验收失败登记，给它重新验收的机会。"""
        try:
            failed = self.__acceptance_failed_map()
            key = str(Path(str(dir_path)))
            if key in failed:
                failed.pop(key, None)
                self.__marks_write(failed)
        except Exception:
            pass
    def __accept_all_once_file(self) -> Path:
        """一次性「全部验收」开关文件：存在则本轮增量不跳过任何条目，全部走验收；跑完自动删除。"""
        base = str(getattr(settings, "CONFIG_DIR", "") or "/config")
        return Path(base) / "plugins" / "libraryscraperenhance" / "accept_all_once.json"
    def __accept_all_once(self) -> bool:
        try:
            return self.__accept_all_once_file().exists()
        except Exception:
            return False
    def __dir_is_marked(self, p: Path) -> bool:
        """判断条目所在目录是否在验收失败登记中（口径与登记一致：分集挂到剧集根目录）。

        用于增量模式：被标记过的目录不允许跳过，必须重新检测，
        等资料库/图源有数据后自动补齐并解除标记。
        """
        try:
            failed = self.__acceptance_failed_map()
            if not failed:
                return False
            raw = Path(str(p))
            d = raw.parent if raw.suffix else raw
            if d.name.lower().startswith("season"):
                d = d.parent
            return str(d) in failed
        except Exception:
            return False
    def _strip_nfo_actors(self, item_path) -> None:
        """把条目对应 NFO 里的演员块整体移除（名单被清空时同步清理误贴内容）。"""
        raw = str(item_path or "").strip()
        if not raw:
            return
        p = Path(raw)
        if p.suffix:
            nfo_path = p.with_suffix(".nfo")
        else:
            return
        if not nfo_path.exists():
            return
        try:
            text = nfo_path.read_text(encoding="utf-8")
            new_text = re.sub(r"[ \t]*<actor\b[^>]*>.*?</actor>\s*", "", text, flags=re.S)
            new_text = re.sub(r"[ \t]*<!--\s*lse-actors-zh\s*-->\s*", "", new_text)
            if new_text != text:
                nfo_path.write_text(new_text, encoding="utf-8")
                logger.info(f"NFO 误贴演员块已清除：{nfo_path.name}")
        except Exception as err:
            logger.warn(f"NFO 清理演员块失败 {nfo_path}: {err}")
    def __verify_item_acceptance(
        self, mediaserver: ServiceInfo, media: dict, media_type,
        series_info: dict, season_info: Optional[dict],
    ) -> None:
        """闭环验收：名单/中文名/头像/简介四项全部合格才算通过。
        1) 名单必须与资料库演职员逐人编号一致，多出的人（张冠李戴）按资料库重建剔除，
           空名单本身也是不合格；
        2) 演员姓名不得残留英文（自动走别名/豆瓣/翻译修复）；
        3) 演员头像缺失时按头像来源设置严格补图；
        4) 电影/剧集必须有简介。
        修不好的登记失败目录：登记待重检（回传不拦截），等数据源有了由增量自动补齐并解除。"""
        item_id = media.get("Id")
        if not item_id:
            return
        name = str(media.get("Name") or "?")
        episode_mode = media_type == MediaType.TV and (media.get("Type") == "Episode")
        info = self._get_item_info(mediaserver, item_id)
        if not info:
            logger.warn(f"<{name}> 验收取不到条目信息，跳过本次验收")
            return
        episode_info = info if episode_mode else None
        reasons: List[str] = []
        # —— 1) 名单必须与资料库一致 ——
        credits = self._get_tmdb_credits(media_type, series_info, season_info, episode_info)
        expected = set()
        expected_names = set()
        for _p in (credits.get("cast") or []):
            if _p.get("id"):
                expected.add(str(_p["id"]))
            if _p.get("name"):
                expected_names.add(self._normalize_person_name(_p["name"]))
        for _p in (credits.get("crew") or []):
            if _p.get("id") and (_p.get("job") == "Director" or _p.get("department") == "Directing"):
                expected.add(str(_p["id"]))
                if _p.get("name"):
                    expected_names.add(self._normalize_person_name(_p["name"]))
        peoples = list(info.get("People") or [])
        person_infos = self._get_items_info(
            mediaserver, [p.get("Id") for p in peoples if p.get("Id")])
        def _pid_of(p: dict) -> Optional[str]:
            pid = self._get_tmdb_provider_id(p)
            if not pid:
                pid = self._get_tmdb_provider_id(person_infos.get(str(p.get("Id"))) or {})
            return str(pid) if pid else None
        def _is_extra(p: dict) -> bool:
            """编号对得上才算命中；人物实体缺编号时用名字比对兜底，
            否则会把演员表里的主演误判成名单多余（老实体普遍没编号）。"""
            pid = _pid_of(p)
            if pid:
                return pid not in expected
            nm = self._normalize_person_name(p.get("Name"))
            return not (nm and nm in expected_names)
        has_credits = bool(credits.get("cast") or credits.get("crew"))
        # 豆瓣演员名并入比对集合：增强流程会把人名改写成中文/别名，并保留豆瓣收录的配角，
        # 验收若只认资料库原名，会把改好名的演员误判成多余（重建也修不掉，反复误登记）
        try:
            _douban_peoples0 = self._load_douban_peoples(
                media_type, series_info, season_info) or {}
            for _dn in _douban_peoples0.keys():
                _nn = self._normalize_person_name(_dn)
                if _nn:
                    expected_names.add(_nn)
        except Exception:
            pass
        if not peoples:
            if episode_mode and not has_credits:
                # 本集资料库无演职员数据：清掉误贴旧名单，登记不合格等重新刮削
                if True:
                    staged = dict(info)
                    staged["People"] = []
                    self._lock_cast_field(staged)
                    if self._update_item_info(mediaserver, staged["Id"], staged):
                        self._strip_nfo_actors(staged.get("Path"))
                    reasons.append("资料库无本集演职员数据，旧名单已清空")
            else:
                reasons.append("无演职人员名单")
        else:
            extras = [p for p in peoples if _is_extra(p)]
            if extras and has_credits:
                logger.warn(
                    f"<{name}> 验收-名单不合格：多出 {len(extras)} 人"
                    f"（{[p.get('Name') for p in extras[:5]]}），按资料库重建剔除"
                )
                rebuilt = self._rebuild_peoples_from_credits(
                    mediaserver, media_type, series_info, season_info, info, episode_info)
                if rebuilt is None and episode_mode:
                    rebuilt = []
                if rebuilt is not None:
                    staged = dict(info)
                    staged["People"] = rebuilt
                    self._lock_cast_field(staged)
                    if rebuilt:
                        if self._write_people(mediaserver, staged, rebuilt, name, "验收重建"):
                            self._write_nfo_actors(mediaserver, staged, rebuilt, name)
                    else:
                        if self._update_item_info(mediaserver, staged["Id"], staged):
                            self._strip_nfo_actors(staged.get("Path"))
                    info = self._get_item_info(mediaserver, item_id) or staged
                    peoples = list(info.get("People") or [])
                    person_infos = self._get_items_info(
                        mediaserver, [p.get("Id") for p in peoples if p.get("Id")])
                    extras2 = [p for p in peoples if _is_extra(p)]
                    if extras2:
                        reasons.append(f"名单重建后仍多出 {len(extras2)} 人")
                else:
                    reasons.append("名单与资料库不一致且无权威数据可重建")
            elif extras:
                reasons.append(f"名单与资料库不一致（多 {len(extras)} 人且资料库无演职员数据）")
        # —— 2+3) 中文名 / 头像：自动修复一轮 ——
        # 姓名与角色名都要中文：姓名残留英文、或角色名（character/role）残留英文，都算中文名不合格
        def _latin_names() -> List[str]:
            out = []
            for p in peoples:
                if self._has_latin_words(p.get("Name")):
                    out.append(f"姓名<{p.get('Name')}>")
                for key in ("character", "role", "Role"):
                    rv = p.get(key)
                    if rv and self._has_latin_words(str(rv)):
                        out.append(f"角色<{rv}>")
                        break
            return out
        latin = _latin_names()
        def _no_avatar(names_map) -> List[dict]:
            out = []
            for p in peoples:
                if (p.get("Type") or "") not in self._ROLE_PERSON_TYPES:
                    continue
                if p.get("PrimaryImageTag"):
                    continue
                e = names_map.get(str(p.get("Id"))) or {}
                if (e.get("ImageTags") or {}).get("Primary"):
                    continue
                out.append(p)
            return out
        no_av = _no_avatar(person_infos)
        if latin or no_av:
            try:
                douban_peoples = self._load_douban_peoples(media_type, series_info, season_info) or {}
                self._apply_chinese_people(
                    mediaserver, peoples, douban_peoples, name,
                    lambda: self._load_tmdb_casts(media_type, series_info, season_info, episode_info),
                )
                staged = dict(info)
                staged["People"] = peoples
                self._write_people(mediaserver, staged, peoples, name, "验收修复")
            except Exception as err:
                logger.warn(f"<{name}> 验收-中文名/头像修复异常：{err}")
            info = self._get_item_info(mediaserver, item_id) or info
            peoples = list(info.get("People") or [])
            person_infos = self._get_items_info(
                mediaserver, [p.get("Id") for p in peoples if p.get("Id")])
            latin = _latin_names()
            if latin:
                reasons.append(f"中文名未通过 {len(latin)} 处（{latin[:3]}）")
            # 头像标准：主演（资料库排前 10 的正式演员）必须有头像，缺失算不合格；
            # 其余没头像的属于龙套，由隐藏流程剔除并打标记，有头像后自动恢复，不算失败
            main_ids = set()
            for _cp in (credits.get("cast") or [])[:10]:
                if _cp.get("id"):
                    main_ids.add(str(_cp["id"]))
            no_av2 = _no_avatar(person_infos)
            main_missing = [p for p in no_av2
                            if _pid_of(p) and str(_pid_of(p)) in main_ids]
            if main_missing:
                reasons.append(
                    f"主演头像缺失 {len(main_missing)} 人"
                    f"（{[p.get('Name') for p in main_missing[:3]]}）"
                )
            extras_no_av = [p for p in no_av2 if p not in main_missing]
            if extras_no_av:
                logger.info(
                    f"<{name}> {len(extras_no_av)} 人暂无头像（按龙套隐藏处理，"
                    "资料库补图后自动恢复）"
                )
        # —— 4) 简介 ——
        if not episode_mode and not str(info.get("Overview") or "").strip():
            reasons.append("简介缺失")
        # —— 登记 ——
        media_dir = self.__acceptance_media_dir(media, media_type)
        if reasons:
            failed = self.__acceptance_failed_map()
            failed[str(media_dir)] = "；".join(reasons)
            self.__marks_write(failed)
            logger.error(f"<{name}> 闭环验收不合格：{'；'.join(reasons)}（已登记待重检：{media_dir}）")
        else:
            if str(media_dir) in self.__acceptance_failed_map():
                self.__acceptance_clear_dir(media_dir)
            logger.info(f"<{name}> 闭环验收合格")
    def _remember_handled(self, key: str, item_id: str) -> None:
        """把条目记入「已处理」缓存列表，避免重复触发时重复请求"""
        handled = list(self._cache_get(key, []))
        if item_id not in handled:
            handled.append(item_id)
            self._cache.set(key, handled, None, self._region)
    def _get_douban_info(self, media_type: MediaType, series_info: dict, season_info: Optional[dict]):
        """匹配豆瓣媒体信息"""
        series_name = series_info.get("Name")
        if not series_name:
            logger.warning("媒体条目缺少名称，无法匹配豆瓣信息")
            return None
        def _pid(info):
            pids = (info or {}).get("ProviderIds") or {}
            if not isinstance(pids, dict):
                return None
            for k in ("Douban", "douban", "DoubanId"):
                if pids.get(k):
                    return str(pids.get(k))
            return None
        douban_id = _pid(season_info) or _pid(series_info)
        if douban_id:
            info = self.chain.douban_info(douban_id, media_type)
            if info:
                logger.info(f"<{series_name}> 用条目自带豆瓣编号 {douban_id} 命中豆瓣缓存")
                return info
            try:
                if media_type == MediaType.TV:
                    info = self._doubanapi.tv_celebrities(str(douban_id))
                else:
                    info = self._doubanapi.movie_celebrities(str(douban_id))
            except Exception as err:
                logger.warning(f"<{series_name}> 豆瓣编号 {douban_id} 实时取演员失败：{err}")
                info = None
            if info:
                logger.info(f"<{series_name}> 用条目自带豆瓣编号 {douban_id} 实时取到豆瓣演员")
                return info
            logger.warning(f"<{series_name}> 自带豆瓣编号 {douban_id} 取信息失败，回退片名匹配")
        season_name = (season_info or {}).get("Name") or ""
        premiere_date = (season_info or series_info).get("PremiereDate") or ""
        year = str(premiere_date)[:4] if premiere_date else ""
        if not year:
            logger.info(f"<{series_name}> 未获取到首播日期，按片名相似度匹配豆瓣信息")
        result = self._doubanapi.search(series_name)
        if not result or not result.get("items"):
            return None
        for item in result.get("items") or []:
            if item.get("type_name") != media_type.value:
                continue
            target = item.get("target") or {}
            if year and target.get("year") != year:
                continue
            item_name = target.get("title")
            if not item_name:
                continue
            score_series = self.sequence_matcher(item_name, series_name)
            score_season = self.sequence_matcher(item_name, season_name)
            score_all = self.sequence_matcher(item_name, series_name + season_name)
            score = max(score_series, score_season, score_all)
            if score < 0.8:
                continue
            douban_id = target.get("id")
            break
        if not douban_id:
            return None
        # 片名匹配路径同样用演职员接口（带中文角色名），失败才回退详情数据
        try:
            if media_type == MediaType.TV:
                info = self._doubanapi.tv_celebrities(str(douban_id))
            else:
                info = self._doubanapi.movie_celebrities(str(douban_id))
        except Exception as err:
            logger.warning(f"<{series_name}> 豆瓣编号 {douban_id} 实时取演员失败：{err}")
            info = None
        if info and (info.get("actors") or info.get("directors")):
            logger.info(f"<{series_name}> 片名匹配豆瓣编号 {douban_id} 实时取到演职员")
            return info
        return self.chain.douban_info(douban_id, media_type)
    @staticmethod
    def sequence_matcher(s1: str, s2: str) -> float:
        def normalize(text):
            if text is None:
                return ""
            text = text.lower().replace(" ", "")
            for zh, num in LibraryScraperEnhance._ZH_NUMBER_MAP.items():
                text = text.replace(zh, num)
            return text
        return difflib.SequenceMatcher(None, normalize(s1), normalize(s2)).ratio()
    def stop_service(self):
        """退出插件"""
        try:
            _t = getattr(self, "_mirror_resume_timer", None)
            if _t is not None:
                _t.cancel()
                self._mirror_resume_timer = None
        except Exception:
            pass
        try:
            if self._scheduler:
                self._scheduler.remove_all_jobs()
                if self._scheduler.running:
                    self._event.set()
                    self._scheduler.shutdown(wait=False)
                    self._event.clear()
                self._scheduler = None
        except Exception as e:
            print(str(e))
        try:
            if self._stop_event is not None:
                self._stop_event.set()
            if self._consumer is not None and self._consumer.is_alive():
                self._consumer.join(timeout=5)
            self._consumer = None
            self._stop_event = None
        except Exception as e:
            logger.warn(f"停止 webhook 消费线程失败：{e}")
