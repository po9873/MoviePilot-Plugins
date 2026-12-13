import importlib.util
import base64
import difflib
import json
import queue
import re
import threading
import time
from datetime import datetime, timedelta
from pathlib import Path
from threading import Event
from typing import List, Tuple, Dict, Any, Optional
from dateutil.parser import isoparse

import pytz
from apscheduler.schedulers.background import BackgroundScheduler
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
from app.schemas.types import EventType


try:
    from app.modules.themoviedb import TmdbApi
except Exception:
    TmdbApi = None

# 元数据源：MediaSource 枚举值 -> 模块目录名（影视+音乐）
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
# 音乐源枚举（用于歌手来源配置）
_MUSIC_SOURCES = ("DoubanMusic", "MusicBrainz", "TheAudioDB")
# 音乐分类目录关键词：用于识别音乐专辑目录，交给音乐刮削流程处理
_MUSIC_DIR_KEYWORDS = ("音乐", "music", "album", "专辑", "song", "audio")


class _LibraryScrapingEnhanceChain(ScrapingChain):
    """媒体库刮削增强：排除预览缓存目录 + TMDB 图片分辨率替换 + 补缺专用策略。"""

    image_size = "original"
    # 补缺模式：临时把所有元数据策略改为「仅缺失」，只补缺不覆盖已有
    missing_only = False

    # 影视所有元数据种类（NFO + 全类型图片）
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
        return super().scrape_metadata(fileitem, *args, **kwargs)

    def _download_image_to_temp(self, url: str, suffix: str, *args, **kwargs):
        """按配置把 TMDB 原图 URL 替换为指定分辨率，减小文件体积。"""
        if self.image_size and self.image_size != "original" and "image.tmdb.org/t/p/original/" in url:
            url = url.replace("/t/p/original/", f"/t/p/{self.image_size}/")
        return super()._download_image_to_temp(url=url, suffix=suffix, *args, **kwargs)


class LibraryScraperEnhance(_PluginBase):
    """媒体库刮削增强：增量+校验双定时、占位NFO修复、数据源/演员/图片可选、Emby刷新、演职人员增强。"""

    # 插件名称
    plugin_name = "媒体库刮削增强"
    # 插件描述
    plugin_desc = "增量+校验双定时刮削；同名多版本按年份自动校验换源（TMDB/豆瓣），错版本自动重建；占位/空白NFO重写，刮削后自动刷新Emby。"
    # 插件图标
    plugin_icon = "scraper.png"
    # 插件版本
    plugin_version = "3.1.0"
    # 插件作者
    plugin_author = "po9873"
    # 作者主页
    author_url = ""
    # 插件配置项ID前缀
    plugin_config_prefix = "libraryscraperenhance_"
    # 加载顺序
    plugin_order = 7
    # 可使用的用户级别
    user_level = 1

    # 私有属性
    _scheduler = None
    _enabled = False
    _onlyonce = False
    _run_mode = "full"
    _cron_incr = None
    _cron_verify = None
    _scraper_paths = ""
    _exclude_paths = ""
    _scraper_storage = "local"
    _main_source = ""
    _actor_source = "Douban"
    _music_artist_source = ""
    _image_size = "original"
    _image_lang_pref = True
    _emby_refresh = False
    _emby_server = ""
    _emby_host = ""
    _emby_apikey = ""
    _actor_enhance_enabled = False
    # 从MP已配置媒体库目录下拉勾选（与手填路径合并）

    # ---- 演职人员增强（合并自 EmbyActorEnhance）----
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
    # 名字来源/头像来源下拉："none"=保持Emby默认 / 源名
    _name_source = "Douban"
    _avatar_source = "themoviedb"

    # 退出事件（显式用 threading.Event，避免被 app.sdk.events.Event 覆盖）
    _event = threading.Event()
    # 刮削目标类型
    _target_dir = "dir"
    _target_file = "file"

    def init_plugin(self, config: dict = None):
        """读取配置并重建一次性刮削任务。"""
        if config:
            self._enabled = config.get("enabled") or False
            self._onlyonce = config.get("onlyonce") or False
            # 立即运行一次的模式：incr/full/verify，默认 full（首次全量）
            self._run_mode = config.get("run_mode") or "full"
            if self._run_mode not in ("incr", "full", "verify"):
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
            self._main_source = config.get("main_source") or ""
            self._actor_source = config.get("actor_source") or ""
            self._music_artist_source = config.get("music_artist_source") or "DoubanMusic"
            self._image_size = config.get("image_size") or "original"
            self._image_lang_pref = config.get("image_lang_pref", True)
            self._emby_refresh = config.get("emby_refresh") or False
            self._emby_server = config.get("emby_server") or ""
            self._emby_host = (config.get("emby_host") or "").rstrip("/")
            self._emby_apikey = config.get("emby_apikey") or ""
            self._actor_enhance_enabled = config.get("actor_enhance_enabled") or False
            # 若选了MP已配置的媒体服务器，自动读取其地址/API Key（无需手填）
            if self._emby_server:
                host, apikey = self.__resolve_emby_server(self._emby_server)
                if host:
                    self._emby_host = host
                if apikey:
                    self._emby_apikey = apikey
            # 演职人员增强配置
            self._clearcache = config.get("clearcache") or False
            self._mediaservers = config.get("mediaservers") or []
            self._num = config.get("num")
            self._cron = config.get("cron")
            self._name_source = config.get("name_source") or "Douban"
            self._avatar_source = config.get("avatar_source") or "themoviedb"

        # 停止现有任务
        self.stop_service()

        # 清缓存
        if self._clearcache:
            logger.info("媒体库刮削增强：演职人员缓存清除")
            self._cache.clear(self._region)
            self._clearcache = False

        # 启动 webhook 消费线程（常驻，处理 Emby 入库事件）
        if self._actor_enhance_enabled:
            self._start_hook_consumer()

        # 立即运行一次（按 run_mode 指定模式手动触发）
        if self._onlyonce:
            _mode_names = {"incr": "增量", "full": "全量", "verify": "校验补齐"}
            logger.info(f"媒体库刮削增强：立即运行一次 {_mode_names.get(self._run_mode, self._run_mode)} 刮削")
            self._scheduler = BackgroundScheduler(timezone=settings.TZ)
            self._scheduler.add_job(
                func=self.__scrape_wrapper, args=[self._run_mode], trigger="date",
                run_date=datetime.now(tz=pytz.timezone(settings.TZ)) + timedelta(seconds=3),
                name=f"媒体库刮削增强-{_mode_names.get(self._run_mode, self._run_mode)}")
            self._onlyonce = False
            self.__save_config()
            if self._scheduler.get_jobs():
                self._scheduler.print_jobs()
                self._scheduler.start()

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
            "main_source": self._main_source,
            "actor_source": self._actor_source,
            "music_artist_source": self._music_artist_source,
            "image_size": self._image_size,
            "image_lang_pref": self._image_lang_pref,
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

    def _actor_enhance_run(self) -> None:
        """演职人员增强：扫描媒体服务器最近 N 天的入库条目处理。"""
        services = self.service_infos or {}
        if not services:
            return
        for name, service in services.items():
            logger.info(f"开始获取媒体服务器 {name} 最近 {self._num} 天的媒体数据")
            medias = self._get_latest_medias(service)
            logger.info(f"获取媒体服务器 {name} 最近 {self._num} 天的媒体数据共 {len(medias)} 条")
            for media in medias:
                self._handle_media(service, media)
            logger.info(f"媒体服务器 {name} 演职人员增强完成")

    def get_state(self) -> bool:
        """返回定时刮削服务的启用状态。"""
        return self._enabled

    @staticmethod
    def get_command() -> List[Dict[str, Any]]:
        """本插件不提供消息命令。"""
        pass

    # ---------------- 数据源选项 ----------------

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

    # ---------------- 自定义 API：存储列表 / 目录浏览 ----------------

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
        ]

    def api_storages(self, *args, **kwargs):
        try:
            storages = self.__list_storages()
        except Exception as err:
            logger.warn(f"读取存储列表失败：{err}")
            storages = [{"id": "local", "name": "本地"}]
        return {"code": 0, "msg": "ok", "data": storages}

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
            # 云端存储：走 MP 存储链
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

    # ---------------- 定时服务：增量 + 校验 ----------------

    def get_service(self) -> List[Dict[str, Any]]:
        """注册两条独立定时：增量刮削 / 校验补齐。"""
        services = []
        if self._enabled and self._scraper_paths:
            if self._cron_incr:
                services.append({
                    "id": "LibraryScraperEnhanceIncr",
                    "name": "媒体库刮削增强-增量",
                    "trigger": CronTrigger.from_crontab(self._cron_incr),
                    "func": self.__scrape_wrapper,
                    "kwargs": {"mode": "incr"},
                })
            if self._cron_verify:
                services.append({
                    "id": "LibraryScraperEnhanceVerify",
                    "name": "媒体库刮削增强-校验补齐",
                    "trigger": CronTrigger.from_crontab(self._cron_verify),
                    "func": self.__scrape_wrapper,
                    "kwargs": {"mode": "verify"},
                })
        # 演职人员增强定时（扫描最近N天入库条目）
        if self._actor_enhance_enabled and self._cron:
            services.append({
                "id": "LibraryScraperEnhanceActor",
                "name": "媒体库刮削增强-演职人员增强",
                "trigger": CronTrigger.from_crontab(self._cron),
                "func": self._actor_enhance_run,
                "kwargs": {},
            })
        return services

    # ---------------- 配置表单 ----------------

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
        actor_source_items = [{"title": "跟随主数据源", "value": ""}] + self.__source_options(with_auto=False)
        # 音乐歌手来源：只列音乐源
        music_artist_items = [{"title": "跟随主数据源", "value": ""}] + [
            {"title": _SOURCE_TITLES.get(s, s), "value": s} for s in _MUSIC_SOURCES
        ]

        # 目录多选：VSelect 多选 chips（可逐个删除）+ VPathField 目录树逐个添加，数量不固定
        def path_picker(field: str, pick: str, label: str) -> dict:
            return {
                'component': 'VCol',
                'props': {'cols': 12, 'md': 6},
                'content': [
                    {
                        'component': 'VPathField',
                        'props': {
                            'model': pick,
                            'label': '选择目录',
                            'root': '/',
                            'model:storage': 'scraper_storage',
                        },
                    },
                    {
                        'component': 'VBtn',
                        'text': '添加目录',
                        'props': {
                            'color': 'primary',
                            'variant': 'tonal',
                            'block': True,
                            'text': '添加目录',
                            'prepend-icon': 'mdi-plus',
                            'onClick': (
                                f"(e)=>{{ var a=model.{field}||[]; var p=model.{pick}; "
                                f"if(p && a.indexOf(p)<0){{ a.push(p); model.{field}=a.slice(); }} "
                                f"model.{pick}=''; }}"
                            ),
                        },
                    },
                    {
                        'component': 'VSelect',
                        'props': {
                            'model': field,
                            'label': f'{label}（已选）',
                            'items': f'{{{{{field}}}}}',
                            'multiple': True,
                            'chips': True,
                            'closable-chips': True,
                        },
                    },
                ]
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
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [
                                    {
                                        'component': 'VSelect',
                                        'props': {
                                            'model': 'run_mode',
                                            'label': '运行时模式（立即运行时生效）',
                                            'items': [
                                                {'title': '全量覆盖', 'value': 'full'},
                                                {'title': '增量刮削', 'value': 'incr'},
                                                {'title': '校验补齐', 'value': 'verify'},
                                            ],
                                        },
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
                                        'component': 'VCronField',
                                        'props': {
                                            'model': 'cron_incr',
                                            'label': '增量刮削周期',
                                            'placeholder': '5位cron表达式'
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
                                            'model': 'cron_verify',
                                            'label': '校验补齐周期',
                                            'placeholder': '5位cron表达式，留空不启用'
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
                                        'component': 'VSelect',
                                        'props': {
                                            'model': 'scraper_storage',
                                            'label': '资源存储',
                                            'items': storage_items,
                                        }
                                    }
                                ]
                            }
                        ]
                    },
                    {
                        'component': 'VRow',
                        'content': [
                            path_picker('scraper_paths', 'scraper_paths_pick', '刮削目录'),
                            path_picker('exclude_paths', 'exclude_paths_pick', '排除目录'),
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
                                            'model': 'main_source',
                                            'label': '主数据源',
                                            'items': main_source_items,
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
                                            'model': 'actor_source',
                                            'label': '影视演员来源',
                                            'items': actor_source_items,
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
                                            'model': 'music_artist_source',
                                            'label': '音乐歌手来源',
                                            'items': music_artist_items,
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
                                'props': {'cols': 12, 'md': 4},
                                'content': [
                                    {
                                        'component': 'VSelect',
                                        'props': {
                                            'model': 'image_size',
                                            'label': '图片分辨率',
                                            'items': [
                                                {'title': '原图 original', 'value': 'original'},
                                                {'title': 'w780', 'value': 'w780'},
                                                {'title': 'w500', 'value': 'w500'},
                                            ]
                                        }
                                    }
                                ]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 4},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {'model': 'image_lang_pref', 'label': '图片优先中文'},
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
                                'props': {'cols': 12},
                                'content': [
                                    {
                                        'component': 'VAlert',
                                        'props': {
                                            'type': 'info', 'variant': 'tonal',
                                            'text': '刮削路径后拼接#电视剧/电影可强制指定媒体类型；不加默认自动识别。'
                                                    '数据源下拉仅显示本机MP已安装的识别模块。'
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
                                'props': {'cols': 12},
                                'content': [
                                    {
                                        'component': 'VSwitch',
                                        'props': {'model': 'actor_enhance_enabled', 'label': '启用Emby演职人员增强'},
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
                                'props': {'cols': 12},
                                'content': [
                                    {
                                        'component': 'VAlert',
                                        'props': {
                                            'type': 'info', 'variant': 'tonal',
                                            'text': '开启后需在媒体服务器 Webhook 中设置回调地址：'
                                                    'http://HOST:PORT/api/v1/webhook?token=API_TOKEN&source=SERVER_NAME'
                                                    '（HOST 为 MoviePilot 地址，PORT 为端口，API_TOKEN 为 API Token，'
                                                    'SERVER_NAME 为该服务器在 MoviePilot 中的名称）。'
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
                                'content': [{
                                    'component': 'VSelect',
                                    'props': {
                                        'model': 'name_source',
                                        'label': '演员名字来源',
                                        'items': [
                                            {'title': '豆瓣', 'value': 'Douban'},
                                            {'title': '保持Emby默认', 'value': 'none'},
                                        ],
                                    }
                                }]
                            },
                            {
                                'component': 'VCol',
                                'props': {'cols': 12, 'md': 6},
                                'content': [{
                                    'component': 'VSelect',
                                    'props': {
                                        'model': 'avatar_source',
                                        'label': '演员头像来源',
                                        'items': [
                                            {'title': 'TMDB', 'value': 'themoviedb'},
                                            {'title': '豆瓣', 'value': 'douban'},
                                            {'title': '保持Emby默认', 'value': 'none'},
                                        ],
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
                    {
                        'component': 'VRow',
                        'content': [
                            {
                                'component': 'VCol',
                                'props': {'cols': 12},
                                'content': [{
                                    'component': 'VSwitch',
                                    'props': {'model': 'clearcache', 'label': '清除演职人员缓存'},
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
            "cron_verify": "30 5 * * *",
            "scraper_paths": [],
            "exclude_paths": [],
            "scraper_paths_pick": "",
            "exclude_paths_pick": "",
            "scraper_storage": "local",
            "main_source": "",
            "actor_source": "Douban",
            "music_artist_source": "DoubanMusic",
            "image_size": "original",
            "image_lang_pref": True,
            "emby_refresh": False,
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

    # ---------------- Emby 刷新 ----------------

    def __emby_headers(self) -> dict:
        return {"X-Emby-Token": self._emby_apikey}

    def __emby_refresh_library(self):
        if not self._emby_refresh or not self._emby_host or not self._emby_apikey:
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

    def __emby_refresh_paths(self, paths: List[str]):
        """按被改写的路径精确刷新 Emby 条目；找不到的条目回退全库刷新。"""
        if not self._emby_refresh or not self._emby_host or not self._emby_apikey or not paths:
            return
        headers = self.__emby_headers()
        success = 0
        missing = 0
        for path in paths:
            try:
                # 按路径查 Emby 条目 ID（Path 需 URL 编码）
                from urllib.parse import quote
                enc = quote(str(path), safe="/")
                find_url = f"{self._emby_host}/Items?Path={enc}&Recursive=true&api_key={self._emby_apikey}"
                resp = RequestUtils(headers=headers).get_res(find_url)
                items = (resp.json() or {}).get("Items") if resp and resp.status_code == 200 else None
                if not items:
                    missing += 1
                    continue
                for item in items:
                    iid = item.get("Id")
                    if not iid:
                        continue
                    refresh_url = (
                        f"{self._emby_host}/Items/{iid}/Refresh?Recursive=true"
                        "&MetadataRefreshMode=FullRefresh&ImageRefreshMode=FullRefresh"
                        f"&ReplaceAllMetadata=true&ReplaceAllImages=true&api_key={self._emby_apikey}"
                    )
                    r = RequestUtils(headers=headers).post(refresh_url)
                    if r and r.status_code in (200, 204):
                        success += 1
                        logger.info(f"已刷新 Emby 条目：{path}（{item.get('Name')}）")
                        # 刮削改了本地元数据 → 若增强开启，同步重跑该条目的演员中文名/头像
                        if self._actor_enhance_enabled:
                            try:
                                for svc in (self.service_infos or {}).values():
                                    self._handle_media(svc, item)
                                    break
                            except Exception as err2:
                                logger.warn(f"刮削后演职人员增强失败：{path} -> {err2}")
            except Exception as err:
                logger.warn(f"刷新 Emby 条目失败：{path} -> {err}")
        logger.info(f"Emby 精确刷新完成：成功 {success} 条，未找到 {missing} 条")
        # 有未找到的（可能 Emby 还没入库）→ 全库刷新兜底
        if missing:
            self.__emby_refresh_library()

    # ---------------- 刮削主流程 ----------------

    def __scrape_wrapper(self, mode: str = "incr"):
        """刮削入口：刮削 -> 按改动条目精确刷新 Emby。"""
        self._scraped_paths = []
        self._year_fix_count = 0
        try:
            self.__scrape_library(mode)
        finally:
            if getattr(self, "_year_fix_count", 0):
                logger.warn(
                    f"本次共自动纠正 {self._year_fix_count} 部「年份错配」媒体"
                    f"（已重写 NFO/图片并刷新 Emby，无需人工处理）"
                )
            try:
                if self._scraped_paths:
                    self.__emby_refresh_paths(list(dict.fromkeys(self._scraped_paths)))
                else:
                    self.__emby_refresh_library()
            except Exception as err:
                logger.warn(f"Emby 刷新编排异常：{err}")

    def __scrape_library(self, mode: str = "incr"):
        """
        开始刮削媒体库

        mode=incr: 新片刮削+缺图补齐+占位NFO重写
        mode=verify: 在 incr 基础上增加空白/坏XML NFO检测重写
        mode=full: 全量覆盖（仅手动触发）
        """
        # 刮削目录（从 MP 目录树选择）
        paths = [p for p in str(self._scraper_paths or "").split("\n") if p]
        if not paths:
            return
        # 排除目录
        exclude_paths = [x for x in str(self._exclude_paths or "").split("\n") if x]
        # 需要刮削的媒体目录或文件
        scraper_paths = []
        # 音乐专辑目录（由主遍历分流，避免 UNKNOWN 误判）
        music_album_dirs: List[Path] = []
        for path in paths:
            if not path:
                continue
            # 强制指定该路径媒体类型
            mtype = None
            if str(path).count("#") == 1:
                mtype = next(
                    (mediaType for mediaType in MediaType.__members__.values() if
                     mediaType.value == str(str(path).split("#")[1])),
                    None)
                path = str(path).split("#")[0]
            # 判断路径是否存在
            scraper_path = Path(path)
            if not scraper_path.exists():
                logger.warning(f"媒体库刮削路径不存在：{path}")
                continue
            logger.info(f"开始检索目录：{path} {getattr(mtype, 'value', '') or ''} ...")
            # 遍历所有文件；音乐路径路由到音乐刮削，影视路径走影视刮削
            audio_exts = self.__audio_exts()
            files = SystemUtils.list_files(scraper_path, settings.RMT_MEDIAEXT)
            for file_path in files:
                if self._event.is_set():
                    logger.info("媒体库刮削增强服务停止")
                    return
                if file_path.suffix.lower() in audio_exts:
                    continue
                try:
                    rel_parts = file_path.relative_to(scraper_path).parts
                except ValueError:
                    rel_parts = file_path.parts
                # 音乐路径：收集专辑目录交给音乐刮削，不做影视刮削（避免 UNKNOWN 误判）
                if self.__is_music_path(file_path=file_path, scraper_path=scraper_path):
                    music_album = file_path.parent
                    if music_album not in music_album_dirs:
                        music_album_dirs.append(music_album)
                    continue
                if self.__is_trickplay_path(file_path):
                    continue
                # 排除目录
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
                # 识别是电影还是电视剧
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
        # 开始刮削
        if scraper_paths:
            for item in scraper_paths:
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
        else:
            logger.info("未发现需要刮削的目录")
        # 音乐刮削（专辑目录级）
        self.__scrape_music(mode=mode, album_dirs=music_album_dirs,
                            exclude_paths=exclude_paths)

    # ---------------- 音乐刮削 ----------------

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
        # 兜底：扫描真实音频文件所在目录（用户目录名不含音乐关键词时也能覆盖）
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
        # 去重并过滤排除目录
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
                # 音乐 nfo 身份：musicbrainz / douban 等
                has_identity = False
                for xpath in (
                    "musicbrainzid", "uniqueid[@type='MusicBrainz']", "uniqueid[@type='musicbrainz']",
                    "doubanid", "uniqueid[@type='Douban']", "uniqueid[@type='douban']",
                ):
                    value = reader.get_element_value(xpath)
                    if value and str(value).strip().casefold() not in {"none", "null", "nil", "undefined", "nan", ""}:
                        has_identity = True
                        break
                # 艺术家节点
                has_artist = False
                for xpath in ("albumartist", "artist", "artist/name"):
                    value = reader.get_element_value(xpath)
                    if value and str(value).strip():
                        has_artist = True
                        break
                # XML 能解析但无身份 → 占位
                return True, has_identity or True, has_artist
            except Exception:
                continue
        # 所有 nfo 都解析失败 → 坏文件
        return True, False, False

    def __scrape_music_album(self, path: Path, mode: str = "incr"):
        """刮削一个音乐专辑目录（识别 → MusicInfo → scrape_metadata）。"""
        nfo_exists, nfo_ok, nfo_has_artist = self.__music_nfo_ok(path)
        # 所有模式都只重写有问题的 NFO，正常的绝不动
        if mode in ("full", "verify"):
            overwrite_this = nfo_exists and (not nfo_ok or not nfo_has_artist)
        else:
            # 增量：无 nfo 才刮
            overwrite_this = not nfo_exists
            if nfo_exists:
                logger.debug(f"音乐专辑已有元数据，跳过：{path}")
                return
        # 艺术家/专辑 目录结构推断（作为识别上下文）
        album_name = path.name
        artist_name = path.parent.name if path.parent and path.parent.name else ""
        contextual_meta = MetaMusic(
            org_string=f"{artist_name} {album_name}" if artist_name else album_name,
            title=album_name,
            album=album_name,
            artists=[artist_name] if artist_name else [],
            album_artist=artist_name or None,
        )
        # 歌手来源：music_artist_source 优先，未配则跟随主数据源（音乐源时）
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
            # 返回 (MetaMusic, MusicInfo)，按目录批量识别整张专辑
            _, identified = MediaChain().recognize_music_by_path(
                path=path, media_source=media_source, contextual_meta=contextual_meta)
            mediainfo = identified
        except Exception as err:
            logger.warn(f"音乐识别异常：{path} -> {err}")
        if not mediainfo:
            logger.warn(f"未识别到音乐信息：{path}")
            return
        # 音频文件 FileItem 列表（用于曲目处理）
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
        music_chain.image_size = self._image_size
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
        if overwrite_this and hasattr(self, "_scraped_paths"):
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
        """
        根据扫描根目录和重命名格式，计算真正需要刮削的媒体目录。
        分类目录通常位于扫描根目录下方，必须用相对路径计算，否则会被误当成媒体目录。
        """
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
                return media_path, mtype, LibraryScraperEnhance._target_dir, media_source, media_id
        # 扁平目录退回到单文件刮削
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
        """文件名无法识别类型时，按目录结构推断媒体类型。

        三级推断（兜底覆盖所有 strm 目录，避免 UNKNOWN 走错 NFO 分支）：
        1. 分类层目录关键词：国产剧/美剧→TV，华语电影/外国电影/动画电影→MOVIE
        2. 结构特征：路径含 Season N 目录 → TV
        3. 默认 MOVIE（与 MP 官方"无季集标记按电影"识别惯例一致）
        """
        try:
            # 目录层（排除文件名本身）
            parts = [str(p).lower() for p in file_path.relative_to(scraper_path).parts[:-1]]
        except ValueError:
            parts = [str(p).lower() for p in file_path.parts[:-1]]
        layer_text = "/".join(parts)
        # 1) 分类层关键词
        if any(w in layer_text for w in ("电视剧", "连续剧", "剧集", "剧", "tv", "series")):
            return MediaType.TV
        if any(w in layer_text for w in ("电影", "影片", "movie", "film")):
            return MediaType.MOVIE
        # 2) 结构特征：Season N 目录 → 剧集
        if any(re.match(r"season\s*\d+", p) for p in parts):
            return MediaType.TV
        # 3) 兜底：无季集结构按电影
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
        # 读取本地 NFO 身份 + 质量检查（占位/空白）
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
        for nfo_path in nfo_candidates:
            if not nfo_path.exists():
                continue
            nfo_exists = True
            nfo_source, nfo_media_id, nfo_ok = self.__check_nfo_quality(nfo_path)
            nfo_content_ok = nfo_content_ok and nfo_ok
            nfo_has_actors = nfo_has_actors or self.__nfo_has_actors(nfo_path)
            if nfo_source:
                media_source, media_id = nfo_source, nfo_media_id
                nfo_has_identity = True
                # 不 break：继续检查同目录其他 nfo 的演员/内容
        # 覆盖策略：所有模式都只重写有问题的 NFO，正常的绝不改动
        #   full/verify = 占位/空白/坏/缺演员 NFO 重写
        #   incr        = 仅占位（无合法身份）NFO 重写
        # 注意：scrape_metadata 的 overwrite 只影响元数据写入；
        #       图片始终由 obtain_images 逐类型检查存在性，缺哪张补哪张、已有不动。
        nfo_problem = not nfo_has_identity or not nfo_content_ok or not nfo_has_actors
        if mode in ("full", "verify"):
            overwrite_this = nfo_exists and nfo_problem
        else:
            overwrite_this = nfo_exists and not nfo_has_identity
        # 【修复·全自动】库内年份体检：已有 NFO 指向的版本年份与目录年份不符
        # （同名多版本被历史错刮，如「陀枪师姐2021」写成 1998 版 id），
        # 任何模式都强制重刮 + 覆盖，并由 _scraped_paths 自动精确刷新 Emby。
        # 这样 incr/verify 日常跑库即能自愈，不依赖人工发现。
        year_fix = False
        if target_type == self._target_dir and nfo_has_identity \
                and mtype != MediaType.MUSIC:
            if self.__nfo_year_conflict(path, mtype, media_source, media_id):
                year_fix = True
                overwrite_this = True
                self._year_fix_count = getattr(self, "_year_fix_count", 0) + 1
                logger.warn(
                    f"⚠ 库内年份错配，自动重建：{path.name}"
                )
        # 【修复】增量/校验 = 缺什么补什么，已有 NFO/图片一律不动。
        # MP 原生 scraping_option.is_overwrite（文件存在时覆盖）会无视 overwrite=False，
        # 因此用 MISSINGONLY 策略 + overwrite=False 进链，让 MP 只补缺失项。
        # 目录级 recursive=False：只补目录 NFO+图，不递归子文件（子文件另行逐个补）。
        if mode in ("incr", "verify") and not year_fix:
            if target_type == self._target_dir:
                self.__scrape_missing_files(
                    path=path, mtype=mtype, mode=mode,
                    include_bad=(mode == "verify"), directory_target=True,
                    media_source=media_source, media_id=media_id,
                )
                return
            # 单文件：NFO 正常且图片齐全才跳过；缺图也要进链补
            img_ok = any(
                path.with_suffix(ext).exists()
                for ext in (".jpg", ".jpeg", ".png", ".webp")
            )
            if nfo_exists and img_ok:
                if mode == "incr":
                    logger.info(f"增量模式：NFO 与图片齐全，跳过：{path}")
                    return
                # verify：还要 NFO 有身份且内容正常
                if nfo_content_ok and nfo_has_identity:
                    logger.info(f"校验模式：NFO 与图片齐全，跳过：{path}")
                    return
        if nfo_has_identity and not year_fix:
            logger.info(f"读取到本地 NFO 媒体身份：{media_source.value}:{media_id}")
            mediainfo = self.chain.recognize_media(
                media_source=media_source,
                media_id=str(media_id),
                mtype=mtype,
            )
            # 【修复】单集 NFO 里的 tmdbid 常是 episode id（如 868187），
            # 直接当剧集 ID 识别会失败（"无法确定媒体类型"）。
            # 回退：向上读取所属剧集 tvshow.nfo 的 tmdbid 识别为剧集，
            # 再由 scrape_metadata 按文件名中的 SxxExx 定位该集补图。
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
            # 【修复】NFO 身份指向的版本年份与目录不符（如 2021 目录 NFO 写了 1998 版 id）
            # → 说明历史刮削写错了，改为按名称+年份重新识别（会走多源校验）。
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
                    # 重新识别成功后必须覆盖旧 NFO（full 模式下 nfo_problem=False 时
                    # 原本不会覆盖，错版本 NFO 会一直留着）
                    if mediainfo:
                        overwrite_this = True
                        year_fix = True
        else:
            # 按名称识别（支持指定主数据源）
            meta = MetaInfoPath(path)
            meta.type = mtype
            mediainfo = self.__recognize_with_source(meta)
        if not mediainfo:
            if target_type == self._target_dir:
                # 目录名无法识别时，通常是分类目录，继续尝试其中的具体媒体文件。
                self.__scrape_child_files(path=path, mtype=mtype, mode=mode)
                return
            logger.warn(f"未识别到媒体信息：{path}")
            return

        # 不跟随远端标题时，按统一媒体身份找回整理历史中的标题。
        if not settings.SCRAP_FOLLOW_TMDB:
            transfer_history = TransferHistoryOper().get_by_media_identity(
                media_source=mediainfo.media_source,
                media_id=mediainfo.media_id,
                mtype=mediainfo.type.value,
            )
            if transfer_history:
                mediainfo.title = transfer_history.title
        # 演员来源处理（按配置的数据源合并/替换演职员）
        self.__merge_actors(path=path, mtype=mtype, mediainfo=mediainfo)
        # 获取图片（TMDB 补中文优先处理）
        self.chain.obtain_images(mediainfo)
        # 原盘/原盘profile：fanart.tv无中文，只要有TMDB ID强制用TMDB中文版覆盖
        self.__prefer_zh_images(mediainfo)
        # 刮削（带图片分辨率配置）
        chain = _LibraryScrapingEnhanceChain()
        chain.image_size = self._image_size
        # 增量/校验：MISSINGONLY，已有 NFO/图片不动，只补缺失项
        # （年份错配自动重建时除外，必须允许覆盖）
        if mode in ("incr", "verify") and not year_fix:
            chain.missing_only = True
        item_path = str(path).replace("\\", "/")
        if target_type == self._target_dir:
            item_path = f"{item_path}/"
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
            overwrite=False if (mode in ("incr", "verify") and not year_fix) else overwrite_this,
        )
        # 本次实际重写了元数据 → 记录路径，刮削结束后精确刷新 Emby 对应条目
        if overwrite_this and hasattr(self, "_scraped_paths"):
            self._scraped_paths.append(str(path))
        logger.info(f"{path} 刮削完成（覆盖={overwrite_this}）")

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
        """
        判断识别结果年份是否与目录/文件名年份明显不符（相差 >1 年视为不符）。
        例：目录「陀枪师姐2021」(2021) 被 TMDB 识别成 1998 版 → 不符，应换源。
        任一方无年份时不判定（避免误伤缺年份的旧片）。
        """
        if not meta_year or not info_year:
            return False
        try:
            return abs(int(meta_year) - int(info_year)) > 1
        except (ValueError, TypeError):
            return False

    def __nfo_year_conflict(self, path: Path, mtype: MediaType,
                            media_source, media_id) -> bool:
        """
        判断库内已有 NFO 身份指向的版本年份是否与目录年份不符。
        用于 incr/verify 日常跑库时自动发现"历史错刮的错版本"。
        """
        if mtype == MediaType.MUSIC or not (media_source and media_id):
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

    def __recognize_with_source(self, meta):
        """
        按配置主数据源识别，并做年份校验：
          1. 主数据源识别 → 年份相符即用；
          2. 年份不符 → 依次尝试其他已启用源（TMDB/Douban/Bangumi/AniList）；
          3. 全部不符 → 返回 None（宁可不刮，也不写错版本）。
        这是同名多版本（如「陀枪师姐」1998/2021）被错刮的核心修复。
        """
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

        # 1) 主数据源
        if self._main_source:
            src = self.__source_enum(self._main_source)
            if src:
                try:
                    mediainfo = self.chain.recognize_media(meta=meta, media_source=src)
                    if _check(mediainfo, self._main_source):
                        return mediainfo
                    if not mediainfo:
                        logger.info(f"主数据源 {self._main_source} 未识别到，回落自动识别")
                except Exception as err:
                    logger.warn(f"指定数据源识别异常，回落自动识别：{err}")

        # 2) 自动识别（MP 默认源链）
        try:
            mediainfo = self.chain.recognize_media(meta=meta)
            if _check(mediainfo, "自动"):
                return mediainfo
        except Exception as err:
            logger.warn(f"自动识别异常：{err}")

        # 3) 年份不符 → 逐个试其他源
        for name in ("TMDB", "Douban", "Bangumi", "AniList"):
            if self._main_source == name:
                continue
            src = self.__source_enum(name)
            if not src:
                continue
            try:
                mediainfo = self.chain.recognize_media(meta=meta, media_source=src)
                if _check(mediainfo, name):
                    logger.info(f"年份校验通过：{title} 由 {name} 源识别为 "
                                f"{getattr(mediainfo, 'title', '')}({getattr(mediainfo, 'year', None)})")
                    return mediainfo
            except Exception as err:
                logger.debug(f"{name} 源识别异常：{err}")
                continue

        # 4) 全不符 → 跳过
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
        # 跟随主数据源或主源本来就是演员源 → 不做额外合并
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

    def __prefer_zh_images(self, mediainfo):
        """
        TMDB 图片优先中文：MP 原生逻辑海报/logo 已按语言优先，但背景图未按语言选择。
        对有 TMDB ID 的媒体重查图片列表，存在中文版时替换海报/背景/logo；无中文版保持原结果。
        原盘 profile（fanart.tv 无中文概念）也强制覆盖 poster/backdrop/logo。
        """
        if not self._image_lang_pref or TmdbApi is None or not mediainfo:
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

            def zh_best(items):
                """只挑中文版候选里评分最高的；没有中文版返回 None。不做地区偏向
                （TMDB 的 CN 地区标记不代表图上就是中文）。"""
                best = None
                best_score = None
                for item in (items or []):
                    iso = str(item.get("iso_639_1") or "").strip().lower()
                    if iso != "zh":
                        continue
                    score = (
                        float(item.get("vote_average") or 0),
                        int(item.get("vote_count") or 0),
                    )
                    if best_score is None or score > best_score:
                        best, best_score = item, score
                return best

            def full_url(file_path):
                return f"https://{settings.TMDB_IMAGE_DOMAIN}/t/p/original{file_path}"

            for attr, key in (("poster_path", "posters"),
                              ("backdrop_path", "backdrops"),
                              ("logo_path", "logos")):
                item = zh_best(images.get(key))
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
    def __check_nfo_quality(nfo_path: Path) -> Tuple[Optional[MediaSource], Optional[str], bool]:
        """
        检查 NFO 质量。

        :return: (媒体来源或None, 媒体ID或None, 内容是否正常)
            媒体来源=None 表示无合法身份（占位/缺失ID）
            内容=False 表示空白或坏XML（校验模式用于强制重写）
        """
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
            # XML 能解析但无合法身份 → 占位
            return None, None, True
        except Exception as err:
            # 解析失败 → 坏XML或空白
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

    def __scrape_missing_files(
            self, path: Path, mtype: MediaType, mode: str = "incr",
            include_bad: bool = False, directory_target: bool = False,
            media_source=None, media_id=None,
    ):
        """
        增量/校验补缺：只补缺失项，已有 NFO/图片一律不动。
        - 目录级（directory_target）：补剧集/季目录的 NFO + 全类型图片，
          recursive=False 保证不递归子文件。
        - 单文件：补单集 NFO + 缩略图。
        关键：用 MISSINGONLY 策略 + overwrite=False，MP 不会覆盖任何已存在文件。
        重要：必须先 obtain_images 填充 mediainfo 的图片属性，
        否则 metadata_img 拿不到 URL，目录海报/季海报永远补不上（源站有图也补不出）。
        """
        # 目录级：识别剧集身份 → obtain_images → 补目录 NFO/海报 + 各季季海报
        if directory_target:
            # 从调用处传入的 NFO 身份识别 mediainfo；失败则按目录名识别
            mediainfo = None
            if media_source and media_id:
                mediainfo = self.chain.recognize_media(
                    media_source=media_source, media_id=str(media_id), mtype=mtype)
                # 年份体检：NFO 身份年份与目录不符 → 丢弃，改按名称+年份多源识别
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
            # 【关键修复】填充图片属性，否则 metadata_img 为空，目录/季海报补不上
            self.chain.obtain_images(mediainfo)
            self.__prefer_zh_images(mediainfo)

            def _dir_fi(p: Path) -> schemas.FileItem:
                return schemas.FileItem(
                    storage="local", type="dir",
                    path=str(p).replace("\\", "/") + "/",
                    name=p.name, basename=p.stem,
                    modify_time=p.stat().st_mtime,
                )

            root_fi = _dir_fi(path)
            chain = _LibraryScrapingEnhanceChain()
            chain.image_size = self._image_size
            chain.missing_only = True
            # 1) 剧集根目录：补 NFO + 目录海报（poster/backdrop/fanart/logo...）
            chain.scrape_metadata(
                fileitem=root_fi,
                mediainfo=mediainfo,
                overwrite=False,
                recursive=False,
            )
            # 2) 各季季海报（seasonNN-poster.jpg 写在剧集根目录）。
            #    不走 MP 刮削链：MP 的季海报存在性判断用 poster 别名，
            #    剧集根目录已有 poster.jpg 时会误判季海报"已存在"而跳过。
            #    这里插件直接用 metadata_img 取季海报 URL 并下载写入，
            #    仅当对应季海报文件确实不存在时才补，已有的一律不动。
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
                    # 已有任意扩展名的季海报 → 跳过
                    if any(path.glob(f"season{snum:02d}-poster.*")) or \
                            any(path.glob(f"season{snum}-poster.*")):
                        continue
                    # 关键：必须传 season 参数，metadata_img 才会生成季海报
                    try:
                        season_imgs = chain.metadata_img(mediainfo=mediainfo, season=snum)
                    except Exception:
                        season_imgs = {}
                    # 找对应的季海报 URL（key 形如 season01-poster.jpg）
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
                    # 写入剧集根目录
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
                        uploaded = storage.upload_file(fileitem=root_fi2, path=tmp, new_name=target_name)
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
            # 图片是否齐全（单集缩略图 + 同目录常见图）
            img_missing = not any(
                child.with_suffix(ext).exists()
                for ext in (".jpg", ".jpeg", ".png", ".webp")
            )
            if not img_missing and nfo.exists():
                if not include_bad:
                    continue
                # verify：占位（无合法身份）或坏 XML 才需要重写
                nfo_source, _, nfo_ok = self.__check_nfo_quality(nfo)
                if nfo_ok and nfo_source:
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
    def __nfo_has_actors(nfo_path: Path, is_music: bool = False) -> bool:
        """检查 NFO 是否含演员（影视 actor / 音乐 artist）节点，用于校验补齐。"""
        try:
            reader = NfoReader(nfo_path)
            xpaths = ("albumartist", "artist", "artist/name") if is_music \
                else ("actor/name", "actor", "starring/name", "guest_star/name")
            for xpath in xpaths:
                value = reader.get_element_value(xpath)
                if value and str(value).strip():
                    return True
            return False
        except Exception:
            return False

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
        """
        读缓存，未命中或条目刚好过期时返回默认值

        exists() 与 get() 是两次独立查询，中间条目可能过期，get 会返回 None；
        统一在这里兜底，调用方不必各自判空。
        :param key: 缓存键
        :param default: 未命中时返回的值
        :return: 缓存值或默认值
        """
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
        
        mediaserver: ServiceInfo = self.service_infos.get(event_info.server_name)
        if not mediaserver:
            return
        
        media = (event_info.json_object or {}).get("Item")
        if not media:
            logger.warning(f"媒体服务器 {event_info.server_name} 的入库事件缺少 Item 数据，跳过处理")
            return

        self._queue.put((mediaserver, media))

    def _start_hook_consumer(self) -> None:
        """
        启动 webhook 事件的常驻消费线程

        队列、停止标志和线程都在这里按实例重建，插件分身各自消费自己的事件。
        """
        self._queue = queue.Queue()
        self._stop_event = threading.Event()
        self._consumer = threading.Thread(
            target=self.handle_hook,
            daemon=True,
            name="EmbyActorEnhance-consumer",
        )
        self._consumer.start()

    def handle_hook(self):
        """
        处理媒体入库事件

        单条事件处理失败只记录日志，不能让消费循环退出：线程退出后没有任何机制重新拉起，
        队列会持续堆积到插件重载为止。轮询带上超时是为了能在停止标志置位后及时退出，
        不必依赖往队列里塞哨兵。
        """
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
            except Exception as err:  # pylint: disable=broad-except
                logger.error(f"处理媒体入库事件失败：{err}", exc_info=True)
        logger.info("媒体入库事件 webhook 处理停止")

    @property
    def service_infos(self) -> Optional[Dict[str, ServiceInfo]]:
        """
        服务信息
        """
        if not self._mediaservers:
            # mediaservers 为空但已配置 Emby 直连（emby_host + emby_apikey）时属正常路径，不再刷警告
            if not (self._emby_host and self._emby_apikey):
                logger.warning("尚未配置媒体服务器，请检查配置")
            return {}

        services = MediaServerHelper().get_services(name_filters=self._mediaservers)
        if not services:
            logger.warning("获取媒体服务器实例失败，请检查配置")
            return {}

        active_services = {}
        for service_name, service_info in services.items():
            if service_info.instance.is_inactive():
                logger.warning(f"媒体服务器 {service_name} 未连接，请检查配置")
            else:
                active_services[service_name] = service_info

        if not active_services:
            logger.warning("没有已连接的媒体服务器，请检查配置")
            return {}

        return active_services

    def _handle_media(self, mediaserver: ServiceInfo, media: dict):
        item_type = media.get("Type")
        # library.new 事件还会带上 Series、Season 等条目类型，这些类型没有可增强的演职人员
        # 层级；未登记的类型一律跳过，避免把剧集或季的 ID 当成电影 ID 处理
        media_type = {"Movie": MediaType.MOVIE, "Episode": MediaType.TV}.get(item_type)
        if not media_type:
            logger.info(f"<{media.get('Name')}> 条目类型 {item_type} 无需演职人员增强，跳过处理")
            return

        series_id = media.get("SeriesId") if media_type == MediaType.TV else media.get("Id")
        if not series_id:
            logger.warning(f"<{media.get('Name')}> 未获取到媒体条目 ID，跳过处理")
            return

        season_id = media.get("SeasonId", None)
        series_name = media.get("SeriesName") if media_type == MediaType.TV else media.get("Name")
        season_name = media.get("SeasonName", None)
        media_name = f"{series_name}-{season_name}-{media.get('Name')}" if media_type == MediaType.TV else f"{series_name}"

        # 刷新媒体元信息
        self._auto_refresh_item(mediaserver, media, media_type)

        # 单集有自己的分集演职人员表，必须排在季级缓存判断之前：
        # 同一季的首集会写入季级缓存，后续单集若先判缓存就会被整体跳过
        cached_series = cached_season = None
        if media_type == MediaType.TV:
            cached_series, cached_season = self._update_episode_credits(
                mediaserver, media, series_id, season_id)

        # 处理缓存信息
        key = f"{mediaserver.name}:handled_medias"
        handled_medias = self._cache_get(key, [])
        if (season_id or series_id) in handled_medias:
            logger.info(f"<{media_name}> 媒体演职人员信息已更新，跳过更新")
            return

        # 获取系列元信息（单集路径已取过就直接复用）
        series_info = cached_series or self._get_item_info(mediaserver, series_id)
        if not series_info:
            logger.warning(f"<{series_name}> 获取系列元信息失败，请检查配置")
            return

        # 获取季元信息（同上）
        season_info = None
        if media_type == MediaType.TV and season_id:
            season_info = cached_season or self._get_item_info(mediaserver, season_id)
            if not season_info:
                logger.warning(f"<{series_name}-{season_name}> 获取季元信息失败，请检查配置")
                return

            # 更新季演职人员信息
            season_info = self._update_season_credits(mediaserver, series_info, season_info)
            if not season_info:
                return

        # 演职人员角色信息中文
        if not self._update_chinese_role(mediaserver, media_type, series_info, season_info):
            return

        # 更新系列演职人员信息
        if media_type == MediaType.TV and season_info:
            series_info = self._update_tv_credits(mediaserver, series_info, season_info)

        # 缓存处理信息
        self._remember_handled(key, season_id or series_id)

        time.sleep(3)

    @staticmethod
    def _parse_item_date(value: Optional[str]) -> Optional[datetime]:
        """
        解析 Emby 条目的入库时间，无法解析时返回 None

        DateCreated 可能缺失、为空串或格式异常；Emby 也可能返回不带时区的时间，
        这类值必须补齐 UTC 时区，否则与带时区的时间窗相减会直接抛 TypeError。
        """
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
        """
        获取最新媒体数据

        Items 按入库时间倒序返回，遇到早于时间窗的条目即可停止遍历；缺少入库时间的
        条目无法判断归属，跳过该条但不中断，避免一条脏数据让整轮刷新结果为空。
        """
        try:
            days = int(self._num)
        except (TypeError, ValueError):
            days = 3
            logger.warning(f"最新入库天数配置无效（{self._num}），按 {days} 天处理")

        url = "[HOST]emby/Users/[USER]/Items?Limit=1000&api_key=[APIKEY]&SortBy=DateCreated,SortName&SortOrder=Descending&IncludeItemTypes=Episode,Movie&Recursive=true&Fields=DateCreated,Overview,PrimaryImageAspectRatio,ProductionYear"
        res = mediaserver.instance.get_data(url=url)
        if not (res and res.status_code == 200):
            return []

        items = res.json().get("Items", [])
        medias = []
        update_date = datetime.now(tz=pytz.utc) - timedelta(days=days)
        for item in items:
            item_date = self._parse_item_date(item.get("DateCreated"))
            if item_date is None:
                logger.warning(f"<{item.get('Name')}> 缺少可用的入库时间，跳过该条")
                continue
            if item_date > update_date:
                medias.append(item)
            else:
                break
        return medias

    def _get_item_info(self, mediaserver: ServiceInfo, item_id: int):
        """
        获取单个项目详情
        """
        url = f"[HOST]emby/Users/[USER]/Items/{item_id}?X-Emby-Token=[APIKEY]&Fields=ChannelMappingInfo&ExcludeFields=Chapters,MediaSources,MediaStreams,Subviews"
        res = mediaserver.instance.get_data(url=url)
        if res and res.status_code == 200:
            return res.json()
        return None

    @staticmethod
    def _get_tmdb_provider_id(item_info: dict) -> Optional[str]:
        """
        读取条目的 TMDB ProviderId

        Emby 返回的 ProviderIds 可能整体缺失或为 null，链式取值会抛 AttributeError。
        """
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
        """
        把 Cast 加入条目的锁定字段

        LockedFields 缺失或被置空时必须补建，否则 Emby 后续刷新会用在线元数据
        覆盖已写入的演职人员。
        """
        locked_fields = item_info.get("LockedFields")
        if not isinstance(locked_fields, list):
            locked_fields = []
            item_info["LockedFields"] = locked_fields
        if "Cast" not in locked_fields:
            locked_fields.append("Cast")

    @staticmethod
    def _merge_people_roles(peoples: List[dict]) -> List[dict]:
        """
        按「名称 + 类型」合并演职人员，同一人物的多个角色用「 / 」拼接并去重

        Emby 会把一人分饰两角或身兼数职的同一个人拆成多条；这里按名称合并角色，
        同时保留类型维度，让演员、导演、编剧各自独立，不因合并丢失类型信息。
        名称缺失的条目按其 Id 单独成组，不会被静默丢弃。
        :param peoples: 条目上的演职人员列表
        :return: 合并后的演职人员列表，保持各组首次出现的顺序
        """
        owners: Dict[Tuple[str, str], dict] = {}
        roles: Dict[Tuple[str, str], List[str]] = {}
        for people in peoples:
            name = people.get("Name") or f"#{people.get('Id')}"
            key = (name, people.get("Type") or "")
            if key not in owners:
                owners[key] = people
                roles[key] = []
            bucket = roles[key]
            # 旧值可能已经是「A / B」形式，先拆开再合并才能正确去重
            for role in (people.get("Role") or "").split("/"):
                role = role.strip()
                if role and role not in bucket:
                    bucket.append(role)

        merged = []
        # owners 是普通 dict，插入顺序就是各组首次出现的顺序
        for key, people in owners.items():
            # 只有出演类人物保留角色；其它类型连空 Role 也不留。
            # 多角色沿用 Emby/TMDb 既有的「 / 」分隔形式
            if key[1] in _ROLE_PERSON_TYPES and roles[key]:
                people["Role"] = " / ".join(roles[key])
            else:
                people.pop("Role", None)
            merged.append(people)
        return merged

    def _load_tmdb_casts(
        self,
        media_type: MediaType,
        series_info: dict,
        season_info: Optional[dict] = None,
        episode_info: Optional[dict] = None,
    ) -> Dict[str, str]:
        """
        从当前作品的 TMDb credits 建立「人物名称 -> TMDb 人物 ID」映射

        人物在具体作品里的出演记录是唯一的，不像按名称搜索那样存在同名歧义，因此这是
        给人物实体补 TMDb ID 时可靠的来源。取不到时返回空映射，调用方按无法锚定处理。
        :param media_type: 媒体类型
        :param series_info: 系列或电影条目
        :param season_info: 季条目，仅电视剧有
        :param episode_info: 单集条目，传入时取分集演职员表
        :return: 人物名称到 TMDb 人物 ID 的映射
        """
        tmdb_id = self._get_tmdb_provider_id(series_info)
        if not tmdb_id:
            return {}
        try:
            if media_type == MediaType.TV and season_info and episode_info:
                # 分集演职员表与季的不同，单集的锚定必须用单集自己的 credits
                credits = self._tmdbapi.episode_obj.credits(
                    tv_id=int(tmdb_id),
                    season_num=season_info.get("IndexNumber"),
                    episode_num=episode_info.get("IndexNumber"),
                )
            elif media_type == MediaType.TV and season_info:
                credits = self._tmdbapi.season_obj.credits(
                    tv_id=int(tmdb_id),
                    season_num=season_info.get("IndexNumber"),
                )
            elif media_type == MediaType.TV:
                credits = self._tmdbapi.tv.credits(tv_id=int(tmdb_id))
            else:
                credits = self._tmdbapi.movie.credits(movie_id=int(tmdb_id))
        except Exception as err:  # pylint: disable=broad-except
            logger.warning(f"获取 TMDb 演职人员信息失败：{err}")
            return {}

        credits = credits or {}
        casts: Dict[str, str] = {}
        for group in (credits.get("cast"), credits.get("crew")):
            for person in group or []:
                name, person_id = person.get("name"), person.get("id")
                if name and person_id:
                    casts.setdefault(name, str(person_id))
        return casts

    def _get_person_aliases(self, person_id: str) -> List[str]:
        """
        取 TMDb 人物的别名列表，按人物 ID 缓存

        人物的别名几乎不变，而同一人物会出现在同季的多个单集里；不缓存就会逐集重复
        请求 TMDb，既慢又容易触发限流。
        :param person_id: TMDb 人物 ID
        :return: 别名列表，取不到时返回空列表
        """
        key = f"person_aliases:{person_id}"
        cached = self._cache_get(key)
        if cached is not None:
            return cached

        detail = self._tmdbapi.get_person_detail(person_id)
        aliases = (detail or {}).get("also_known_as") or []
        # 空结果也缓存，避免没有别名的人物每次都重查 TMDb
        self._cache.set(key, aliases, None, self._region)
        return aliases

    def _prepare_person_entity(
        self,
        mediaserver: ServiceInfo,
        person_id: Optional[str],
        person_name: Optional[str],
        new_name: Optional[str],
        tmdb_casts: Dict[str, str],
        people_info: Optional[dict] = None,
    ) -> Optional[str]:
        """
        改条目之前先把人物实体调整到位

        实体必须比条目先改名：Emby 按名称匹配人物实体，条目里写了库里不存在的名称时，
        它会新建一个没有任何元数据的空壳，原实体的头像、简介和 ProviderIds 就此与条目
        脱钩（实测过 `Zhu Ran` 被条目改成 `朱然` 后分裂成两个实体的案例）。实体先改名，
        名称匹配才能命中，条目改完仍指向同一个 Id。

        同时补齐缺失的 TMDb ID：实体没有外部 ID 时 Emby 抓不到这个人物的头像和简介。
        :param mediaserver: 媒体服务器
        :param person_id: 人物实体 ID
        :param person_name: 人物当前名称，用于在 credits 中定位
        :param new_name: 目标名称，与实体当前名称相同时只做 ID 补齐
        :param tmdb_casts: 当前作品的人物名称到 TMDb 人物 ID 映射
        :param people_info: 已取到的人物实体，传入时不再重复请求
        :return: 人物实体的 TMDb ID；无法确定时返回 None
        """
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
        if not tmdb_id:
            resolved = tmdb_casts.get(person_name)
            if resolved:
                self._set_tmdb_provider_id(people_info, resolved)
                tmdb_id = resolved
                changed = True
            else:
                logger.warning(f"人员 <{person_name}> 不在当前作品的 TMDb 演职人员中，无法补写 TMDb ID")

        if changed and not self._update_item_info(mediaserver, person_id, people_info):
            logger.warning(f"人员 <{person_name}> 人物实体更新失败")
            return None
        return tmdb_id

    @staticmethod
    def _douban_avatar_url(douban_actor: dict) -> Optional[str]:
        """
        取豆瓣演员的头像地址

        豆瓣默认返回 webp，这里把 imageView2 的 format 参数换成 jpg，接口会返回真正的
        JPEG，避免部分 Emby 版本对 webp 支持不一致。地址缺失时返回 None。
        :param douban_actor: 豆瓣演职人员条目
        :return: 可直接下载的头像地址
        """
        avatar = douban_actor.get("avatar")
        if not isinstance(avatar, dict):
            return None
        url = avatar.get("large") or avatar.get("normal")
        if not url:
            return None
        # imageView2 的 format 参数改成 jpg，接口返回真正的 JPEG，
        # 避免部分 Emby 版本对 webp 支持不一致
        return url.replace("format/webp", "format/jpg")

    def _get_tmdb_avatar_url(self, people: dict, people_info: Optional[dict] = None) -> Optional[str]:
        """按人物的 TMDb 唯一编号取官方头像地址（唯一编号锚定，不会同名串图）。"""
        tmdb_id = None
        info = people_info
        if info is None and people.get("Id"):
            info = self._get_item_info(self._current_mediaserver, people.get("Id")) \
                if getattr(self, "_current_mediaserver", None) else None
        if info:
            tmdb_id = self._get_tmdb_provider_id(info)
        if not tmdb_id and getattr(self, "_current_tmdb_casts", None):
            tmdb_id = self._current_tmdb_casts.get(people.get("Name"))
        if not tmdb_id or self._tmdbapi is None:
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
        url = f"[HOST]emby/Items/{person_id}/Images/Primary?api_key=[APIKEY]"
        uploaded = mediaserver.instance.post_data(
            url=url, data=base64.b64encode(res.content).decode(),
            headers={"Content-Type": content_type})
        if not uploaded or uploaded.status_code not in [200, 204]:
            logger.warning(f"<{media_name}> 演员 <{person_name}> 的{source_label}头像写入失败")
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
        """
        按头像来源下拉配置补头像：
          themoviedb = TMDb 官方照优先（唯一编号锚定，不会同名串图）→ 豆瓣兜底
          douban     = 豆瓣优先 → TMDb 兜底
          other      = 按名字在其他已装中文源搜（暂未实现则回落豆瓣）
          none       = 不补，保持 Emby 默认
        people_info 传入已取到的人物实体，避免重复请求。
        """
        if not self._avatar_source or self._avatar_source == "none":
            return None
        person_id = people.get("Id")
        if not person_id:
            return None
        # 先确定 TMDb 编号（用于 TMDb 锚定和兜底）
        info = people_info or (self._get_item_info(mediaserver, person_id) if person_id else None)
        tmdb_url = self._get_tmdb_avatar_url(people, info)
        douban_url = self._douban_avatar_url(douban_actor) if douban_actor else None

        order = []
        if self._avatar_source == "themoviedb":
            order = [("TMDb", tmdb_url, None), ("豆瓣", douban_url, "https://movie.douban.com/")]
        elif self._avatar_source == "douban":
            order = [("豆瓣", douban_url, "https://movie.douban.com/"), ("TMDb", tmdb_url, None)]
        else:
            # 其他源未实现时回落豆瓣，再回落 TMDb
            order = [("豆瓣", douban_url, "https://movie.douban.com/"), ("TMDb", tmdb_url, None)]
        for label, url, ref in order:
            if url:
                tag = self._download_and_set_avatar(mediaserver, people, url, ref, media_name, label)
                if tag:
                    return tag
        return None

    def _get_items_info(self, mediaserver: ServiceInfo, item_ids: List[Any]) -> Dict[str, dict]:
        """
        批量获取条目详情

        逐条 GET 是本插件最大的请求来源，一个 50 人的季要打 50 次；Emby 的列表接口支持
        Ids 批量查询，按批取回即可。请求必须带 IncludeItemTypes=Person，否则人物实体不在
        用户可见的条目列表里，会返回空结果。
        :param mediaserver: 媒体服务器
        :param item_ids: 条目 ID 列表，空值会被忽略
        :return: 条目 ID 到详情的映射，取不到的条目不出现在结果中
        """
        ids = [str(item_id) for item_id in item_ids if item_id]
        if not ids:
            return {}

        result: Dict[str, dict] = {}
        # 分批防止 Ids 过长导致 URL 超限
        for start in range(0, len(ids), 100):
            batch = ids[start:start + 100]
            url = (
                "[HOST]emby/Users/[USER]/Items"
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

        refresh_meta = bool(_EPISODE_TITLE_PATTERN.search(episode_name)) or not overview or not StringUtils.is_chinese(episode_name) or not StringUtils.is_chinese(overview)
        refresh_image = not image

        if refresh_meta or refresh_image:
            if self._refresh_item_info(mediaserver, item_id, refresh_meta, refresh_image):
                logger.info(f"<{media_name}> 媒体元信息刷新成功")
            else:
                logger.warning(f"<{media_name}> 媒体元信息刷新失败，请检查配置")
        else:
            logger.info(f"<{media_name}> 媒体元信息无需刷新")

    def _refresh_item_info(self, mediaserver: ServiceInfo, item_id: int, refresh_meta: bool = True, refresh_image: bool = True):
        """
        刷新单个项目信息
        """
        url = f"[HOST]emby/Items/{item_id}/Refresh?Recursive=true&MetadataRefreshMode=FullRefresh&ImageRefreshMode=FullRefresh&ReplaceAllMetadata={refresh_meta}&ReplaceAllImages={refresh_image}&ReplaceThumbnailImages=false&api_key=[APIKEY]"
        res = mediaserver.instance.post_data(url=url)
        if res and res.status_code in [200, 204]:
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

        # 刮削演职人员信息
        casts = {cast.get("name"): cast.get("id") for cast in credits.get("cast", [])}
        updated_season_info = self._get_item_info(mediaserver, item_id)
        if not updated_season_info:
            logger.warning(f"<{media_name}> 季演职人员信息刷新失败")
            return None
        peoples = updated_season_info.get("People", [])
        # 逐人取实体是本流程最大的请求来源，一次批量取回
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
            # 同一个人的多个类型各自独立，不跨类型互相覆盖角色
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
        url = f"[HOST]emby/Items/{item_id}?reqformat=json&api_key=[APIKEY]"
        headers = {"Content-Type": "application/json"}
        res = mediaserver.instance.post_data(url=url, data=json.dumps(item_info), headers=headers)
        if res and res.status_code in [200, 204]:
            return True
        return False

    def _load_douban_peoples(
        self,
        media_type: MediaType,
        series_info: dict,
        season_info: Optional[dict],
    ) -> Optional[Dict[str, dict]]:
        """
        取当前媒体的豆瓣演职人员映射

        同一季的多个单集共用同一份豆瓣数据，按季（无季时按系列）缓存，避免逐集重复查询
        豆瓣触发限流。返回 None 表示豆瓣媒体信息获取失败，与「有媒体但没有演员」区分。
        :param media_type: 媒体类型
        :param series_info: 系列或电影条目
        :param season_info: 季条目，仅电视剧有
        :return: 人物名称到豆瓣人物条目的映射；获取失败时返回 None
        """
        cache_key = f"douban_peoples:{(season_info or series_info).get('Id')}"
        cached = self._cache_get(cache_key)
        if cached is not None:
            return cached

        douban_info = self._get_douban_info(media_type, series_info, season_info)
        if not douban_info:
            return None

        douban_peoples: Dict[str, dict] = {}
        for actor in douban_info.get("actors", []):
            actor_name = actor.get("name")
            if not actor_name:
                continue
            douban_peoples[actor_name] = actor
            if actor.get("latin_name"):
                douban_peoples[actor["latin_name"]] = actor

        # 空结果也缓存，避免豆瓣匹配不上的剧每一集都重走一遍搜索与打分
        self._cache.set(cache_key, douban_peoples, None, self._region)
        return douban_peoples

    def _apply_chinese_people(
        self,
        mediaserver: ServiceInfo,
        peoples: List[dict],
        douban_peoples: Dict[str, dict],
        media_name: str,
        casts_loader: Callable[[], Dict[str, str]],
    ) -> None:
        """
        就地改写演职人员条目的名称、角色与头像

        改名时先调整人物实体再改条目，这是 Emby 能否沿用同一人物的关键，详见
        `_prepare_person_entity`。
        :param mediaserver: 媒体服务器
        :param peoples: 条目上的演职人员列表，函数就地修改
        :param douban_peoples: 豆瓣人物名称映射
        :param media_name: 用于日志的媒体名称
        :param casts_loader: 惰性获取 TMDb 演职人员的回调，仅在确实要改名时调用
        """
        # TMDb 演职人员只在确实要改名时才拉取，避免给纯角色更新的场景白白增加一次请求
        tmdb_casts: Optional[Dict[str, str]] = None
        # 头像方法需要当前媒体服务器和 TMDb 映射（按唯一编号锚定人物）
        self._current_mediaserver = mediaserver
        # 名字来源开关："none" = 不改名字/角色，保持 Emby 默认（仍按头像来源补头像）
        do_rename = bool(self._name_source) and self._name_source != "none"
        # 需要读人物实体才能判断改名的条目先集中批量取回：逐条 GET 是本流程最大的请求源，
        # 一季几十人、一集十几人，全靠这一处收敛
        people_infos = self._get_items_info(mediaserver, [
            people.get("Id") for people in peoples if self._needs_person_entity(people, douban_peoples)
        ])
        for people in peoples:
            original_name = people.get("Name")
            # 豆瓣条目同时用于改名和头像补全，因此在外层解析，名称与角色都已中文时也能补头像
            douban_actor = douban_peoples.get(original_name)
            pinfo = people_infos.get(str(people.get("Id")))
            if do_rename and (not StringUtils.is_chinese(original_name) or not StringUtils.is_chinese(people.get("Role"))):
                if douban_actor:
                    new_name = douban_actor.get("name")
                    # 名称实际变化时才动实体：中文名互转不会让 Emby 失去人物匹配
                    if new_name and new_name != original_name:
                        if tmdb_casts is None:
                            tmdb_casts = casts_loader()
                        self._prepare_person_entity(
                            mediaserver, people.get("Id"), original_name, new_name, tmdb_casts
                        )
                    people["Name"] = new_name
                    people["Role"] = douban_actor.get("character")
                else:
                    people_info = people_infos.get(str(people.get("Id")))
                    people_tmdb_id = self._get_tmdb_provider_id(people_info) if people_info else None
                    if people_tmdb_id:
                        also_known_as = self._get_person_aliases(people_tmdb_id)
                        for alias in also_known_as:
                            matched_actor = douban_peoples.get(alias)
                            if matched_actor:
                                alias_name = matched_actor.get("name")
                                if alias_name and alias_name != original_name:
                                    if tmdb_casts is None:
                                        tmdb_casts = casts_loader()
                                    self._prepare_person_entity(
                                        mediaserver, people.get("Id"), original_name,
                                        alias_name, tmdb_casts, people_info,
                                    )
                                people["Name"] = alias_name
                                people["Role"] = matched_actor.get("character")
                                douban_actor = matched_actor
                                break
                        else:
                            # 别名与豆瓣演职人员表都对不上，既不改名也不换角色
                            logger.info(
                                f"人员 <{original_name}> 的 TMDb 别名与豆瓣演职人员表无交集，保持原名"
                            )
                    else:
                        logger.warning(f"人员 <{original_name}> 未获取到 tmdbid，跳过更新演职人员角色中文")
                # Role 只对出演类人物有意义，其它类型直接清掉，避免写回冗余的职务名
                if (people.get("Type") or "") in _ROLE_PERSON_TYPES:
                    people["Role"] = self._clean_role(people.get("Role"))
                else:
                    people.pop("Role", None)

            # 头像与名称是否变化无关：条目上没有头像标记就说明该演员缺图，按头像来源补
            # TMDb 锚定需要当前作品的 TMDb 演职人员映射（名称->唯一编号）
            if self._avatar_source and self._avatar_source != "none" and not people.get("PrimaryImageTag"):
                if tmdb_casts is None:
                    tmdb_casts = casts_loader()
                self._current_tmdb_casts = tmdb_casts
                image_tag = self._apply_douban_avatar(
                    mediaserver, people, douban_actor, media_name, pinfo)
                if image_tag:
                    people["PrimaryImageTag"] = image_tag

    @staticmethod
    def _needs_person_entity(people: dict, douban_peoples: Dict[str, dict]) -> Optional[str]:
        """
        判断一条演职人员是否会走到「读人物实体」的分支，是则返回其实体 ID

        豆瓣表里直接命中名称的条目不需要实体，只有靠 TMDb 别名兜底的那些才要读实体拿
        ProviderIds。提前算出来就能一次批量取回，不必逐条 GET。
        :param people: 条目上的演职人员条目
        :param douban_peoples: 豆瓣人物名称映射
        :return: 需要读取的人物实体 ID，不需要时返回 None
        """
        if not people.get("Id"):
            return None
        if douban_peoples.get(people.get("Name")):
            return None
        if StringUtils.is_chinese(people.get("Name")) and StringUtils.is_chinese(people.get("Role")):
            return None
        return str(people["Id"])

    @staticmethod
    def _clean_role(role: Optional[str]) -> str:
        """
        清洗角色名里的中文标注与英文占位词

        豆瓣与 TMDb 的角色串常见「饰 某某」「某某(voice)」这类写法，统一归一成中文形式。
        :param role: 原始角色名，可能缺失或为 None
        :return: 清洗后的角色名
        """
        role = role or ""
        role = re.sub(r"饰\s+", "", role)
        role = re.sub(r"饰演\s+", "", role)
        role = re.sub(r"配\s+", "（配音）", role)
        role = re.sub(r"配音\s+", "（配音）", role)
        role = re.sub(r"演员", "", role)
        role = re.sub(r"自己", "", role)
        role = re.sub(r"\s*[（(]?\s*\bvoice\b\s*[）)]?\s*", "（配音）", role, flags=re.IGNORECASE)
        role = re.sub(r"\s*[（(]?\s*\bdirector\b\s*[）)]?\s*", "（导演）", role, flags=re.IGNORECASE)
        return role

    def _write_people(
        self,
        mediaserver: ServiceInfo,
        item_info: dict,
        peoples: List[dict],
        media_name: str,
        label: str,
    ) -> bool:
        """
        演职人员写回条目的唯一出口

        固定顺序：按名称与类型合并（合并时顺带按类型决定 Role 去留）→ 锁定 Cast → 写回。
        合并对已合并的数据幂等，季、系列、单集、电影四条路径因此可以共用同一条。
        :param mediaserver: 媒体服务器
        :param item_info: 待写回的条目
        :param peoples: 演职人员列表
        :param media_name: 用于日志的媒体名称
        :param label: 日志中描述该条目的名称
        :return: 写回是否成功
        """
        if peoples:
            merged_peoples = self._merge_people_roles(peoples)
            if len(merged_peoples) != len(peoples):
                logger.info(f"<{media_name}> {label}演职人员按名称与类型合并：{len(peoples)} 条 -> {len(merged_peoples)} 条")
            item_info["People"] = merged_peoples

        self._lock_cast_field(item_info)
        return self._update_item_info(mediaserver, item_info["Id"], item_info)

    def _update_chinese_role(
        self,
        mediaserver: ServiceInfo,
        media_type: MediaType,
        series_info: dict,
        season_info: Optional[dict],
    ) -> bool:
        """
        更新演职人员角色中文

        就地改写传入的系列或季条目，不替换对象本身。
        :return: 是否更新成功
        """
        if media_type == MediaType.TV and season_info:
            target_info = season_info
            media_name = f"{series_info.get('Name')}-{season_info.get('Name')}"
        else:
            target_info = series_info
            media_name = series_info.get("Name")

        douban_peoples = self._load_douban_peoples(media_type, series_info, season_info)
        if douban_peoples is None:
            logger.warning(f"<{media_name}> 获取豆瓣媒体信息失败，请检查配置")
            return False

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
        """
        更新单集自己的演职人员中文

        分集演职人员表与季、系列的都不是同一份数据，必须单独处理。调用点必须排在季级
        缓存判断之前，否则同一季的后续单集会因为季已处理而被整体跳过。单集单独记为
        已处理，重复触发时不再重复请求。
        :param mediaserver: 媒体服务器
        :param media: webhook 或列表返回的单集条目
        :param series_id: 所属系列 ID
        :param season_id: 所属季 ID
        :return: 顺带取到的（系列条目, 季条目），供调用方复用，免去同一轮里的重复拉取；
            未走到取条目那一步时返回 (None, None)
        """
        episode_id = media.get("Id")
        if not episode_id:
            return None, None

        key = f"{mediaserver.name}:handled_episodes"
        if episode_id in self._cache_get(key, []):
            return None, None

        episode_info = self._get_item_info(mediaserver, episode_id)
        if not episode_info:
            logger.warning(f"<{media.get('Name')}> 获取单集元信息失败，跳过单集演职人员更新")
            return None, None

        peoples = episode_info.get("People") or []
        if not peoples:
            self._remember_handled(key, episode_id)
            return None, None

        series_info = self._get_item_info(mediaserver, series_id)
        if not series_info:
            logger.warning(f"<{media.get('Name')}> 获取系列元信息失败，跳过单集演职人员更新")
            return None, None

        season_info = self._get_item_info(mediaserver, season_id) if season_id else None
        media_name = f"{series_info.get('Name')}-{media.get('Name')}"

        # 豆瓣数据按季缓存，同季各集复用同一份，不会逐集重复查询豆瓣
        douban_peoples = self._load_douban_peoples(MediaType.TV, series_info, season_info)
        if douban_peoples is None:
            logger.warning(f"<{media_name}> 获取豆瓣媒体信息失败，跳过单集演职人员更新")
            return series_info, season_info

        self._apply_chinese_people(
            mediaserver,
            peoples,
            douban_peoples,
            media_name,
            lambda: self._load_tmdb_casts(MediaType.TV, series_info, season_info, episode_info),
        )

        if self._write_people(mediaserver, episode_info, peoples, media_name, "单集"):
            logger.info(f"<{media_name}> 单集演职人员角色中文更新成功")
            self._remember_handled(key, episode_id)
        else:
            logger.warning(f"<{media_name}> 单集演职人员角色中文更新失败")
        return series_info, season_info

    def _remember_handled(self, key: str, item_id: str) -> None:
        """
        把条目记入「已处理」缓存列表，避免重复触发时重复请求

        :param key: 缓存键
        :param item_id: 条目 ID
        """
        handled = list(self._cache_get(key, []))
        if item_id not in handled:
            handled.append(item_id)
            self._cache.set(key, handled, None, self._region)

    def _get_douban_info(self, media_type: MediaType, series_info: dict, season_info: Optional[dict]):
        """
        匹配豆瓣媒体信息

        PremiereDate 可能缺失、为空或不是字符串，取值前先归一；拿不到年份时跳过
        年份校验，只按片名相似度匹配，避免整条豆瓣信息匹配失败。
        """
        series_name = series_info.get("Name")
        if not series_name:
            logger.warning("媒体条目缺少名称，无法匹配豆瓣信息")
            return None

        season_name = (season_info or {}).get("Name") or ""
        premiere_date = (season_info or series_info).get("PremiereDate") or ""
        year = str(premiere_date)[:4] if premiere_date else ""
        if not year:
            logger.info(f"<{series_name}> 未获取到首播日期，按片名相似度匹配豆瓣信息")

        result = self._doubanapi.search(series_name)
        if not result or not result.get("items"):
            return None

        douban_id = None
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

        douban_info = self.chain.douban_info(douban_id, media_type)
        if not douban_info:
            return None
        return douban_info

    @staticmethod
    def sequence_matcher(s1: str, s2: str) -> float:
        def normalize(text):
            if text is None:
                return ""
            text = text.lower().replace(" ", "")
            for zh, num in _ZH_NUMBER_MAP.items():
                text = text.replace(zh, num)
            return text

        return difflib.SequenceMatcher(None, normalize(s1), normalize(s2)).ratio()

    def stop_service(self):
        """退出插件"""
        try:
            if self._scheduler:
                self._scheduler.remove_all_jobs()
                if self._scheduler.running:
                    self._event.set()
                    self._scheduler.shutdown()
                    self._event.clear()
                self._scheduler = None
        except Exception as e:
            print(str(e))
        # 停止 webhook 消费线程
        try:
            if self._stop_event is not None:
                self._stop_event.set()
            if self._consumer is not None and self._consumer.is_alive():
                self._consumer.join(timeout=5)
            self._consumer = None
            self._stop_event = None
        except Exception as e:
            logger.warn(f"停止 webhook 消费线程失败：{e}")
