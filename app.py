import hmac
import html
import json
import os
import subprocess
import threading
import time
import uuid
import ipaddress
import socket
from collections import deque
from datetime import datetime, timedelta
from pathlib import Path
from urllib.parse import urlparse, parse_qs, quote
from flask import Flask, request, jsonify, send_from_directory, send_file, render_template_string, abort, after_this_request, make_response, redirect, Response
import sys
import io
import zipfile
import base64
import re
import urllib.request
import urllib.error
import tempfile
import shutil
import sqlite3
import smtplib
import hashlib
import secrets
from email.mime.text import MIMEText
from werkzeug.utils import secure_filename
from werkzeug.security import generate_password_hash, check_password_hash

import mimetypes
# The slim Docker image's mime table lacks .webp, so static WebP was served as
# application/octet-stream (+ nosniff) — register it so <picture> sources load.
mimetypes.add_type("image/webp", ".webp")
app = Flask(__name__)

DOWNLOAD_DIR = os.environ.get("DOWNLOAD_DIR") or os.path.expanduser("~/Downloads/YT")
os.makedirs(DOWNLOAD_DIR, exist_ok=True)
SOUNDCLOUD_DIR = os.path.join(DOWNLOAD_DIR, "SoundCloud")
os.makedirs(SOUNDCLOUD_DIR, exist_ok=True)
SPOTIFY_DIR = os.path.join(DOWNLOAD_DIR, "Spotify")
SPOTIFY_TRACKS_DIR = os.path.join(SPOTIFY_DIR, "Tracks")
os.makedirs(SPOTIFY_TRACKS_DIR, exist_ok=True)
APPLE_MUSIC_DIR = os.path.join(DOWNLOAD_DIR, "AppleMusic")
APPLE_MUSIC_TRACKS_DIR = os.path.join(APPLE_MUSIC_DIR, "Tracks")
os.makedirs(APPLE_MUSIC_TRACKS_DIR, exist_ok=True)
_data_dir = Path(os.environ.get("YT_UI_STATE_DIR") or Path(__file__).parent)
_data_dir.mkdir(parents=True, exist_ok=True)

HISTORY_PATH = _data_dir / "history.json"
JOBS_PATH    = _data_dir / "jobs.json"
PAUSE_PATH   = _data_dir / "pause.json"
LOG_DIR      = _data_dir / "job-logs"
LOG_DIR.mkdir(exist_ok=True)

# First-party page-view analytics. Server-side counts only — no cookies, no IP
# storage — so it stays compatible with the "no user-tracking" privacy policy.
ANALYTICS_DB = _data_dir / "analytics.db"
_analytics_lock = threading.Lock()
_TRACKED_PAGES = {"/", "/desktop/buy", "/desktop/redeem", "/trial", "/review", "/privacy", "/terms", "/troubleshooting", "/extension"}  # + every _INTENT_PAGES path
PAGEVIEW_RETENTION_DAYS = 90

def _analytics_conn():
    return sqlite3.connect(ANALYTICS_DB, timeout=5)

def _init_analytics_db():
    with _analytics_lock, _analytics_conn() as conn:
        conn.execute(
            "CREATE TABLE IF NOT EXISTS pageviews ("
            "id INTEGER PRIMARY KEY AUTOINCREMENT, "
            "path TEXT NOT NULL, created_at INTEGER NOT NULL)"
        )
        conn.execute("CREATE INDEX IF NOT EXISTS idx_pageviews_created ON pageviews(created_at)")

_init_analytics_db()

# Desktop launch-ping analytics — one row per app launch (client throttles to 1/24h
# per install). Restores the active-install metric that lived in the decommissioned
# urapages AppLaunchEvent table. Same analytics.db, but NOT pruned (kept for history).
# ios_scan_events restores the urapages IosQrScanEvent redirect counter.
def _init_launch_db():
    with _analytics_lock, _analytics_conn() as conn:
        conn.execute(
            "CREATE TABLE IF NOT EXISTS launch_events ("
            "id INTEGER PRIMARY KEY AUTOINCREMENT, "
            "app TEXT, version TEXT, os TEXT, edition TEXT, ua TEXT, "
            "created_at INTEGER NOT NULL)"
        )
        conn.execute("CREATE INDEX IF NOT EXISTS idx_launch_created ON launch_events(created_at)")
        # Anonymous per-install id (random UUID minted by the desktop app) — lets
        # 7d/30d be counted as DISTINCT installs instead of raw launch counts.
        # Only builds shipped after 2026-09 send it; older rows stay NULL.
        try:
            conn.execute("ALTER TABLE launch_events ADD COLUMN install_id TEXT")
        except sqlite3.OperationalError:
            pass  # column already exists
        # Permanent per-UTC-day rollup of launch_events (day = midnight-UTC epoch).
        # launch_events is the source of truth; this survives even if that table
        # is ever pruned, and feeds the all-time DAU trend chart on /admin.
        conn.execute(
            "CREATE TABLE IF NOT EXISTS launch_daily ("
            "day INTEGER PRIMARY KEY, count INTEGER NOT NULL, "
            "full_count INTEGER NOT NULL DEFAULT 0, trial_count INTEGER NOT NULL DEFAULT 0)"
        )
        conn.execute(
            "CREATE TABLE IF NOT EXISTS ios_scan_events ("
            "id INTEGER PRIMARY KEY AUTOINCREMENT, "
            "source TEXT, ua TEXT, created_at INTEGER NOT NULL)"
        )
        conn.execute("CREATE INDEX IF NOT EXISTS idx_ios_scan_created ON ios_scan_events(created_at)")

_init_launch_db()

# Customer reviews — a SEPARATE db file so the 90-day pageview prune never touches
# them. Reviews are admin-moderated: nothing is shown publicly until approved.
REVIEWS_DB = _data_dir / "reviews.db"
_reviews_lock = threading.Lock()

def _reviews_conn():
    return sqlite3.connect(REVIEWS_DB, timeout=5)

def _init_reviews_db():
    with _reviews_lock, _reviews_conn() as conn:
        conn.execute(
            "CREATE TABLE IF NOT EXISTS reviews ("
            "id INTEGER PRIMARY KEY AUTOINCREMENT, "
            "rating INTEGER NOT NULL, name TEXT, body TEXT, source TEXT, "
            "status TEXT NOT NULL DEFAULT 'pending', created_at INTEGER NOT NULL)"
        )
        conn.execute("CREATE INDEX IF NOT EXISTS idx_reviews_status ON reviews(status)")

_init_reviews_db()

def add_review(rating: int, name: str, body: str, source: str = "") -> bool:
    try:
        with _reviews_lock, _reviews_conn() as conn:
            conn.execute(
                "INSERT INTO reviews (rating, name, body, source, status, created_at) "
                "VALUES (?, ?, ?, ?, 'pending', ?)",
                (rating, name, body, source, int(time.time())),
            )
        return True
    except Exception:
        return False

def _reviews_by_status(status: str, limit: int = 200) -> list:
    try:
        conn = _reviews_conn()
        try:
            rows = conn.execute(
                "SELECT id, rating, name, body, source, status, created_at "
                "FROM reviews WHERE status = ? ORDER BY id DESC LIMIT ?",
                (status, limit),
            ).fetchall()
        finally:
            conn.close()
        return [
            {"id": r[0], "rating": r[1], "name": r[2], "body": r[3],
             "source": r[4], "status": r[5], "created_at": r[6]}
            for r in rows
        ]
    except Exception:
        return []

def approved_reviews(limit: int = 200) -> list:
    return _reviews_by_status("approved", limit)

def pending_reviews(limit: int = 200) -> list:
    return _reviews_by_status("pending", limit)

def review_aggregate() -> dict:
    """Count + average over APPROVED reviews only — drives the landing-page stars."""
    out = {"count": 0, "avg": 0.0}
    try:
        conn = _reviews_conn()
        try:
            row = conn.execute(
                "SELECT COUNT(*), AVG(rating) FROM reviews WHERE status = 'approved'"
            ).fetchone()
        finally:
            conn.close()
        if row and row[0]:
            out["count"] = int(row[0])
            out["avg"] = round(float(row[1]), 1)
    except Exception:
        pass
    return out

def set_review_status(review_id: int, status: str) -> bool:
    if status not in ("pending", "approved", "denied"):
        return False
    try:
        with _reviews_lock, _reviews_conn() as conn:
            conn.execute("UPDATE reviews SET status = ? WHERE id = ?", (status, review_id))
        return True
    except Exception:
        return False

def _stars(rating) -> str:
    r = max(0, min(5, int(rating or 0)))
    return "★" * r + "☆" * (5 - r)

# Reviews longer than this get line-clamped with a "more" toggle on the landing page.
_REVIEW_CLAMP_CHARS = 320

def _render_reviews_html(reviews: list, max_cards: int = 24) -> str:
    """Build the approved-review cards as pre-escaped HTML (user-generated content,
    so escape here and inject with |safe — autoescaping is on for render_template_string).
    Text-less reviews are skipped: they still count toward the aggregate stars but an
    empty card is just dead space on the page. Display order is curated — best social
    proof first (rating, then review length), not submission order."""
    with_text = [rv for rv in reviews if (rv.get("body") or "").strip()]
    with_text.sort(
        key=lambda rv: (rv.get("rating") or 0, len((rv.get("body") or "").strip()), rv.get("id") or 0),
        reverse=True,
    )
    cards = []
    for rv in with_text[:max_cards]:
        body_raw = (rv.get("body") or "").strip()
        body = html.escape(body_raw)
        name = html.escape((rv.get("name") or "").strip() or "Anonymous")
        try:
            date = time.strftime("%b %Y", time.localtime(int(rv.get("created_at") or 0)))
        except Exception:
            date = ""
        date_html = f'<span class="review-date">{date}</span>' if rv.get("created_at") else ''
        long = len(body_raw) > _REVIEW_CLAMP_CHARS
        body_cls = "review-body clamp" if long else "review-body"
        more_html = '<button class="review-more" type="button">more</button>' if long else ''
        cards.append(
            '<div class="review-card">'
            f'<div class="review-stars">{_stars(rv.get("rating"))}</div>'
            f'<p class="{body_cls}">{body}</p>'
            f'{more_html}'
            f'<div class="review-name">{name}{date_html}</div>'
            '</div>'
        )
    return "".join(cards)

def _record_pageview(path: str):
    try:
        with _analytics_lock, _analytics_conn() as conn:
            conn.execute(
                "INSERT INTO pageviews (path, created_at) VALUES (?, ?)",
                (path, int(time.time())),
            )
    except Exception:
        pass

def _prune_pageviews():
    try:
        cutoff = int(time.time()) - PAGEVIEW_RETENTION_DAYS * 86400
        with _analytics_lock, _analytics_conn() as conn:
            conn.execute("DELETE FROM pageviews WHERE created_at < ?", (cutoff,))
    except Exception:
        pass

def _pageview_analytics() -> dict:
    """Aggregate page-view counts for the admin dashboard."""
    now = int(time.time())
    today_start = now - (now % 86400)          # UTC midnight today
    week_start = today_start - 6 * 86400       # last 7 days, inclusive
    month_start = today_start - 29 * 86400     # last 30 days, inclusive
    out = {"total": 0, "today": 0, "week": 0, "month": 0, "daily": [], "by_path": [], "recent": []}
    try:
        conn = _analytics_conn()
        try:
            cur = conn.cursor()
            out["total"] = cur.execute("SELECT COUNT(*) FROM pageviews").fetchone()[0]
            out["today"] = cur.execute("SELECT COUNT(*) FROM pageviews WHERE created_at >= ?", (today_start,)).fetchone()[0]
            out["week"] = cur.execute("SELECT COUNT(*) FROM pageviews WHERE created_at >= ?", (week_start,)).fetchone()[0]
            out["month"] = cur.execute("SELECT COUNT(*) FROM pageviews WHERE created_at >= ?", (month_start,)).fetchone()[0]
            rows = cur.execute(
                "SELECT created_at - (created_at % 86400) AS day, COUNT(*) "
                "FROM pageviews WHERE created_at >= ? GROUP BY day", (month_start,)
            ).fetchall()
            day_counts = {int(d): c for d, c in rows}
            for i in range(29, -1, -1):
                d = today_start - i * 86400
                out["daily"].append({
                    "date": time.strftime("%Y-%m-%d", time.gmtime(d)),
                    "count": day_counts.get(d, 0),
                })
            out["by_path"] = [
                {"path": p, "count": c}
                for p, c in cur.execute(
                    "SELECT path, COUNT(*) AS c FROM pageviews WHERE created_at >= ? "
                    "GROUP BY path ORDER BY c DESC", (month_start,)
                ).fetchall()
            ]
            out["recent"] = [
                {"path": p, "ts": t}
                for p, t in cur.execute(
                    "SELECT path, created_at FROM pageviews ORDER BY id DESC LIMIT 50"
                ).fetchall()
            ]
        finally:
            conn.close()
    except Exception:
        pass
    return out

def _record_launch(app_name: str, version: str, os_str: str, edition: str, ua: str,
                   install_id: str = ""):
    try:
        with _analytics_lock, _analytics_conn() as conn:
            conn.execute(
                "INSERT INTO launch_events (app, version, os, edition, ua, created_at, install_id) "
                "VALUES (?, ?, ?, ?, ?, ?, ?)",
                (app_name, version, os_str, edition, ua, int(time.time()), install_id or None),
            )
    except Exception:
        pass

def _record_ios_scan(source: str, ua: str):
    try:
        with _analytics_lock, _analytics_conn() as conn:
            conn.execute(
                "INSERT INTO ios_scan_events (source, ua, created_at) VALUES (?, ?, ?)",
                (source, ua, int(time.time())),
            )
    except Exception:
        pass

def _rollup_launch_daily():
    """Upsert completed UTC days from launch_events into launch_daily. Lazy —
    called from the admin stats pull, so no cron is needed. Idempotent: resumes
    from MAX(day) and never touches today (still accumulating). Zero-launch days
    are stored as explicit zeros so the trend chart shows gaps honestly."""
    try:
        with _analytics_lock, _analytics_conn() as conn:
            today_start = int(time.time()) // 86400 * 86400
            last = conn.execute("SELECT MAX(day) FROM launch_daily").fetchone()[0]
            if last is not None:
                start = int(last) + 86400
            else:
                first = conn.execute("SELECT MIN(created_at) FROM launch_events").fetchone()[0]
                if first is None:
                    return
                start = int(first) // 86400 * 86400
            if start >= today_start:
                return
            rows = conn.execute(
                "SELECT created_at - (created_at % 86400) AS d, COUNT(*), "
                "SUM(CASE WHEN edition='full' THEN 1 ELSE 0 END), "
                "SUM(CASE WHEN edition='trial' THEN 1 ELSE 0 END) "
                "FROM launch_events WHERE created_at >= ? AND created_at < ? GROUP BY d",
                (start, today_start),
            ).fetchall()
            counts = {int(d): (n, f or 0, t or 0) for d, n, f, t in rows}
            day = start
            while day < today_start:
                n, f, t = counts.get(day, (0, 0, 0))
                conn.execute(
                    "INSERT OR REPLACE INTO launch_daily (day, count, full_count, trial_count) "
                    "VALUES (?, ?, ?, ?)", (day, n, f, t))
                day += 86400
    except Exception:
        pass

def _launch_analytics() -> dict:
    """Active-install stats from launch pings. DAU = pings in the last 24h — a good
    active-install proxy since the client throttles to one ping per install per 24h.
    The 7d/30d numbers are launch *counts* (an install pings ~once/day), so they're
    labelled 'launches', not deduped installs (the ping carries no device id by design)."""
    _rollup_launch_daily()
    now = int(time.time())
    out = {"dau": 0, "l7": 0, "l30": 0, "total": 0, "first": None,
           "by_version": [], "by_os": [], "by_edition": [], "daily": [], "trend": [],
           "retention": {"installs": 0, "weekly": [], "curve": []}}
    try:
        conn = _analytics_conn()
        try:
            cur = conn.cursor()
            def c(sql, *a): return cur.execute(sql, a).fetchone()[0]
            out["dau"] = c("SELECT COUNT(*) FROM launch_events WHERE created_at >= ?", now - 86400)
            out["l7"] = c("SELECT COUNT(*) FROM launch_events WHERE created_at >= ?", now - 7 * 86400)
            out["l30"] = c("SELECT COUNT(*) FROM launch_events WHERE created_at >= ?", now - 30 * 86400)
            # True unique installs (WAU/MAU) — only pings carrying an install_id,
            # i.e. builds shipped after 2026-09. Under-counts until those roll out.
            out["uniq7"] = c("SELECT COUNT(DISTINCT install_id) FROM launch_events "
                             "WHERE install_id IS NOT NULL AND created_at >= ?", now - 7 * 86400)
            out["uniq30"] = c("SELECT COUNT(DISTINCT install_id) FROM launch_events "
                              "WHERE install_id IS NOT NULL AND created_at >= ?", now - 30 * 86400)
            out["total"] = c("SELECT COUNT(*) FROM launch_events")
            out["first"] = c("SELECT MIN(created_at) FROM launch_events")
            month = now - 30 * 86400
            for key, col in (("by_version", "version"), ("by_os", "os"), ("by_edition", "edition")):
                out[key] = [
                    {"k": (k or "?"), "count": n}
                    for k, n in cur.execute(
                        f"SELECT {col}, COUNT(*) n FROM launch_events WHERE created_at >= ? "
                        f"GROUP BY {col} ORDER BY n DESC LIMIT 12", (month,)
                    ).fetchall()
                ]
            today_start = now - (now % 86400)
            rows = cur.execute(
                "SELECT created_at - (created_at % 86400) AS d, COUNT(*) FROM launch_events "
                "WHERE created_at >= ? GROUP BY d", (today_start - 29 * 86400,)
            ).fetchall()
            dc = {int(d): n for d, n in rows}
            for i in range(29, -1, -1):
                d = today_start - i * 86400
                out["daily"].append({"date": time.strftime("%Y-%m-%d", time.gmtime(d)), "count": dc.get(d, 0)})
            # All-time DAU trend: completed days from the launch_daily rollup,
            # plus today's still-accumulating count flagged as partial.
            out["trend"] = [
                {"date": time.strftime("%Y-%m-%d", time.gmtime(day)),
                 "count": n, "full": f, "trial": t}
                for day, n, f, t in cur.execute(
                    "SELECT day, count, full_count, trial_count FROM launch_daily ORDER BY day"
                ).fetchall()
            ]
            trow = cur.execute(
                "SELECT COUNT(*), SUM(CASE WHEN edition='full' THEN 1 ELSE 0 END), "
                "SUM(CASE WHEN edition='trial' THEN 1 ELSE 0 END) "
                "FROM launch_events WHERE created_at >= ?", (today_start,)).fetchone()
            out["trend"].append({
                "date": time.strftime("%Y-%m-%d", time.gmtime(today_start)),
                "count": trow[0] or 0, "full": trow[1] or 0, "trial": trow[2] or 0,
                "partial": True})
            # Retention cohorts from install ids. Empty until id-reporting builds
            # (2026-09+) roll out. Caveat: an EXISTING install's id first appears
            # when it updates, so early weeks overstate "new" — self-corrects as
            # the id-reporting base becomes the norm.
            wk = 7 * 86400
            this_week = now - (now % wk)
            weeks_by_id = {}
            for iid, w in cur.execute(
                    "SELECT DISTINCT install_id, created_at - (created_at % ?) "
                    "FROM launch_events WHERE install_id IS NOT NULL", (wk,)):
                weeks_by_id.setdefault(iid, set()).add(int(w))
            firsts = {iid: min(ws) for iid, ws in weeks_by_id.items()}
            weekly = []
            for i in range(11, -1, -1):
                w = this_week - i * wk
                new = sum(1 for f in firsts.values() if f == w)
                ret = sum(1 for iid, ws in weeks_by_id.items() if w in ws and firsts[iid] < w)
                weekly.append({"week": time.strftime("%Y-%m-%d", time.gmtime(w)),
                               "new": new, "returning": ret})
            curve = []
            for off in range(1, 7):
                elig = [iid for iid, f in firsts.items() if f + off * wk < this_week]
                if not elig:
                    continue
                kept = sum(1 for iid in elig if firsts[iid] + off * wk in weeks_by_id[iid])
                curve.append({"week": off, "pct": round(100.0 * kept / len(elig), 1),
                              "n": len(elig)})
            out["retention"] = {"installs": len(weeks_by_id), "weekly": weekly, "curve": curve}
        finally:
            conn.close()
    except Exception:
        pass
    return out

MAX_CONCURRENT_JOBS = int(os.environ.get("YT_UI_MAX_CONCURRENT", "3"))
JOB_TTL_SECONDS = int(os.environ.get("YT_UI_JOB_TTL_SECONDS", str(60 * 60)))
FILE_TTL_DAYS = float(os.environ.get("YT_UI_FILE_TTL_DAYS", "0"))  # 0 = disabled
VERSION = "1.3"
COOKIES_PATH = os.environ.get("YT_UI_COOKIES") or ""
COOKIES_PASSWORD = os.environ.get("YT_UI_COOKIES_PASSWORD") or ""
MAX_QUEUE_DEPTH = int(os.environ.get("YT_UI_MAX_QUEUE", "10"))
PER_IP_CONCURRENT = int(os.environ.get("YT_UI_PER_IP_CONCURRENT", "2"))
PER_IP_HOURLY = int(os.environ.get("YT_UI_PER_IP_HOURLY", "20"))
MAX_PLAYLIST_TRACKS = int(os.environ.get("YT_UI_MAX_PLAYLIST_TRACKS", "50"))
DISK_CAP_GB = float(os.environ.get("YT_UI_DISK_CAP_GB", "20"))
GLOBAL_RATE_PER_MIN = int(os.environ.get("YT_UI_GLOBAL_RATE_PER_MIN", "120"))
SMTP_USER = os.environ.get("YT_UI_SMTP_USER", "")
SMTP_PASS = os.environ.get("YT_UI_SMTP_PASS", "")
ALERT_EMAIL = os.environ.get("YT_UI_ALERT_EMAIL", "")
PROXY_URL = os.environ.get("YT_UI_PROXY", "")
_ip_jobs_active: dict = {}
_ip_recent: dict = {}
_ip_lock = threading.Lock()
_global_rate: dict = {}
_global_rate_lock = threading.Lock()
_last_cookie_alert: float = 0
_cookie_alert_lock = threading.Lock()
SPOTIFY_CLIENT_ID = os.environ.get("SPOTIFY_CLIENT_ID", "")
SPOTIFY_CLIENT_SECRET = os.environ.get("SPOTIFY_CLIENT_SECRET", "")
_spotify_token_cache: dict = {}
_spotify_token_lock = threading.Lock()

# Token gate — access control via payment app
PAYMENT_APP_URL = os.environ.get("PAYMENT_APP_URL", "http://localhost:4001")
TOKEN_INTERNAL_SECRET = os.environ.get("TOKEN_INTERNAL_SECRET", "")
ACCESS_PAYMENT_URL = os.environ.get("ACCESS_PAYMENT_URL", "http://localhost:4001/payment/access")
DESKTOP_PAYMENT_URL = os.environ.get("DESKTOP_PAYMENT_URL", f"{ACCESS_PAYMENT_URL}?product=desktop")

# Browser-extension store listings. Empty until the MV3 extension clears Chrome
# Web Store / Firefox AMO review; while empty, the /extension page shows a
# "coming soon — in review" state plus the manual (load-unpacked) install path.
# Flip these to the live store URLs — via env or here — once published and the
# page automatically swaps the badges for real install buttons. The desktop app
# (v4.4.0+) links users here as digitaldownloads.space/extension?b=chrome|firefox.
EXTENSION_CHROME_URL = os.environ.get("EXTENSION_CHROME_URL", "").strip()
EXTENSION_FIREFOX_URL = os.environ.get("EXTENSION_FIREFOX_URL", "").strip()
# The extension snapshot bundled for manual install. Mirror of
# yt-local-ui/browser-extension/ — re-sync it (and bump this version to match the
# desktop VERSION) whenever the extension changes; /extension/download zips it live.
EXTENSION_DIR = Path(__file__).parent / "browser-extension"
EXTENSION_VERSION = "4.4.1"
DESKTOP_BUILDS_DIR = Path(os.environ.get("DESKTOP_BUILDS_DIR") or (_data_dir / "desktop-builds"))
DESKTOP_BUILDS_DIR.mkdir(parents=True, exist_ok=True)
# Free-trial edition installers live in their own folder — never mixed with the
# paid builds above. Same manifest shape, served token-less from /trial.
DESKTOP_BUILDS_TRIAL_DIR = Path(os.environ.get("DESKTOP_BUILDS_TRIAL_DIR") or (_data_dir / "desktop-builds-trial"))
DESKTOP_BUILDS_TRIAL_DIR.mkdir(parents=True, exist_ok=True)

# Free-trial email gate. /trial reveals the download only after the visitor
# submits an email, which is added to the Kit "desktop-trial" tag. Soft gate:
# a signed cookie remembers the unlock so return visits skip the form. If the
# Kit call fails the email is appended to a local fallback file so no lead is
# lost and the download still unlocks.
KIT_API_KEY = os.environ.get("KIT_API_KEY", "")
KIT_TRIAL_TAG_ID = os.environ.get("KIT_TRIAL_TAG_ID", "")
# In-app "subscribe to updates" modal → Kit general form (was urapages form 9446603).
KIT_SUBSCRIBE_FORM_ID = os.environ.get("KIT_SUBSCRIBE_FORM_ID", "")
# iOS "Get +media" QR/banner deep link target (Plus Media Player on the App Store).
IOS_APP_STORE_URL = os.environ.get("IOS_APP_STORE_URL", "https://apps.apple.com/app/id6767406309")
_SUBSCRIBE_FALLBACK = _data_dir / "subscribe-fallback.jsonl"
_TRIAL_COOKIE = "trial_unlocked"
_TRIAL_COOKIE_SIG = hmac.new(
    (TOKEN_INTERNAL_SECRET or "trial-gate").encode(), b"trial-unlocked-v1", "sha256"
).hexdigest()
_TRIAL_SIGNUPS_FALLBACK = _data_dir / "trial-signups-fallback.jsonl"
_trial_lock = threading.Lock()
_EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")

def _load_hard_paused() -> bool:
    # Hard pause blocks EVERYONE, including paid token holders. Used for
    # outage-style stops (e.g. residential-proxy quota exhausted, June 2026)
    # where serving paid users into a broken backend just queues up errors.
    try:
        return bool(json.loads(PAUSE_PATH.read_text()).get("hard_paused", False))
    except Exception:
        return False


def _load_paused() -> bool:
    try:
        return bool(json.loads(PAUSE_PATH.read_text()).get("paused", False))
    except Exception:
        return False

def _save_paused(val: bool):
    PAUSE_PATH.write_text(json.dumps({"paused": val}))

_service_paused: bool = _load_paused()
_pause_lock = threading.Lock()
_PAUSE_CACHE_TTL = 5.0  # seconds — how often to re-read pause.json from disk
_pause_cache_at: float = 0.0

def _is_paused() -> bool:
    """Read pause state with a short TTL so file edits take effect without restart."""
    global _service_paused, _pause_cache_at
    now = time.time()
    with _pause_lock:
        if now - _pause_cache_at > _PAUSE_CACHE_TTL:
            _service_paused = _load_paused()
            _pause_cache_at = now
        return _service_paused

# Cache of tokens that have been validated recently, so /start can bypass pause without
# calling the payment API on every request.
_TOKEN_CACHE_TTL = 60.0  # seconds
_valid_token_cache: dict = {}  # token -> expires_at epoch
_valid_token_cache_lock = threading.Lock()

def _remember_valid_token(token: str):
    if not token:
        return
    with _valid_token_cache_lock:
        _valid_token_cache[token] = time.time() + _TOKEN_CACHE_TTL

def _is_token_valid(token: str) -> bool:
    """Return True if token passes the payment-app check. Short-lived in-memory cache."""
    if not token or not TOKEN_INTERNAL_SECRET:
        return False
    now = time.time()
    with _valid_token_cache_lock:
        exp = _valid_token_cache.get(token)
        if exp and exp > now:
            return True
    try:
        body = json.dumps({"token": token}).encode()
        req = urllib.request.Request(
            f"{PAYMENT_APP_URL}/payment/api/access/internal/token/check",
            data=body,
            headers={
                "Content-Type": "application/json",
                "x-internal-secret": TOKEN_INTERNAL_SECRET,
                "x-forwarded-proto": "https",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=3) as resp:
            result = json.loads(resp.read())
    except Exception:
        return False
    if result.get("valid"):
        _remember_valid_token(token)
        return True
    return False

def _consume_token(token: str) -> dict:
    """Atomically validate and decrement a token. Returns payment-app JSON (valid, remaining, ...) or {} on error."""
    if not token or not TOKEN_INTERNAL_SECRET:
        return {}
    try:
        body = json.dumps({"token": token}).encode()
        req = urllib.request.Request(
            f"{PAYMENT_APP_URL}/payment/api/access/internal/token/use",
            data=body,
            headers={
                "Content-Type": "application/json",
                "x-internal-secret": TOKEN_INTERNAL_SECRET,
                "x-forwarded-proto": "https",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=3) as resp:
            result = json.loads(resp.read())
    except Exception:
        return {}
    # Invalidate cached 'check' result so subsequent checks reflect new remaining.
    with _valid_token_cache_lock:
        _valid_token_cache.pop(token, None)
    return result if isinstance(result, dict) else {}

def _check_token_status(token: str) -> dict:
    """Call the payment-app check endpoint and return the full JSON (valid, remaining, product, reason).

    Unlike _is_token_valid this exposes 'product' and 'reason', which the desktop
    redeem flow needs. Not cached — the redeem page polls this to clear the
    Stripe-redirect/webhook race, so it must see fresh state every call.
    """
    if not token or not TOKEN_INTERNAL_SECRET:
        return {}
    try:
        body = json.dumps({"token": token}).encode()
        req = urllib.request.Request(
            f"{PAYMENT_APP_URL}/payment/api/access/internal/token/check",
            data=body,
            headers={
                "Content-Type": "application/json",
                "x-internal-secret": TOKEN_INTERNAL_SECRET,
                "x-forwarded-proto": "https",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=3) as resp:
            result = json.loads(resp.read())
    except Exception:
        return {}
    return result if isinstance(result, dict) else {}

# Desktop installer builds — manifest maps each OS slot to a filename in a
# builds dir. The paid app uses DESKTOP_BUILDS_DIR; the free trial uses
# DESKTOP_BUILDS_TRIAL_DIR. Every helper takes the dir so the two channels
# share code but never share files or manifests.
_OS_ORDER = ("mac", "win", "linux")
_OS_LABELS = {"mac": "macOS", "win": "Windows", "linux": "Linux"}

def _builds_dir_for(edition: str) -> Path:
    """Map an edition name ('full' | 'trial') to its builds directory."""
    return DESKTOP_BUILDS_TRIAL_DIR if edition == "trial" else DESKTOP_BUILDS_DIR

def _builds_manifest_path(builds_dir: Path = DESKTOP_BUILDS_DIR) -> Path:
    return builds_dir / "manifest.json"

def _load_builds_manifest(builds_dir: Path = DESKTOP_BUILDS_DIR) -> dict:
    try:
        m = json.loads(_builds_manifest_path(builds_dir).read_text())
        if isinstance(m, dict):
            return m
    except Exception:
        pass
    return {}

def _save_builds_manifest(m: dict, builds_dir: Path = DESKTOP_BUILDS_DIR):
    builds_dir.mkdir(parents=True, exist_ok=True)
    _builds_manifest_path(builds_dir).write_text(json.dumps(m, indent=2))

def _list_desktop_builds(builds_dir: Path = DESKTOP_BUILDS_DIR) -> dict:
    """Per-OS build slots for the admin page: {os: {filename, size} or None}."""
    m = _load_builds_manifest(builds_dir)
    slots = {}
    for os_key in _OS_ORDER:
        fn = m.get(os_key) or ""
        info = None
        if fn:
            p = builds_dir / fn
            if p.exists():
                info = {"filename": fn, "size": p.stat().st_size}
        slots[os_key] = info
    return slots

def _maybe_delete_build_file(filename: str, manifest: dict, builds_dir: Path = DESKTOP_BUILDS_DIR):
    """Delete a build file once no manifest slot still references it."""
    if not filename or filename in {manifest.get(k) for k in _OS_ORDER}:
        return
    try:
        p = builds_dir / filename
        if p.exists() and p.parent == builds_dir:
            p.unlink()
    except Exception:
        pass

def _detect_os(ua: str) -> str:
    """Best-effort desktop OS from a User-Agent string. Empty for mobile/unknown.
    'cros' for ChromeOS — it must be caught before the x11 check below or
    Chromebooks get steered to the Linux AppImage they can't run; the download
    pages render a compatibility warning for it instead."""
    ua = (ua or "").lower()
    if "cros" in ua:
        return "cros"
    if "windows" in ua:
        return "win"
    if "android" in ua or "iphone" in ua or "ipad" in ua:
        return ""
    if "mac" in ua:
        return "mac"
    if "linux" in ua or "x11" in ua:
        return "linux"
    return ""

def _redeem_build_options(detected: str, builds_dir: Path = DESKTOP_BUILDS_DIR) -> list:
    """Available download options for the redeem page, detected OS listed first."""
    slots = _list_desktop_builds(builds_dir)
    avail = [k for k in _OS_ORDER if slots.get(k)]
    if detected in avail:
        avail = [detected] + [k for k in avail if k != detected]
    return [{"os": k, "label": _OS_LABELS[k]} for k in avail]


def _trial_unlocked(req) -> bool:
    """True once the visitor has cleared the /trial email gate (signed cookie)."""
    return req.cookies.get(_TRIAL_COOKIE) == _TRIAL_COOKIE_SIG


def _kit_subscribe_trial(email: str) -> bool:
    """Add an email to the Kit 'desktop-trial' tag. Returns True on a 2xx."""
    if not KIT_API_KEY or not KIT_TRIAL_TAG_ID:
        return False
    try:
        body = json.dumps({"api_key": KIT_API_KEY, "email": email}).encode()
        req = urllib.request.Request(
            f"https://api.convertkit.com/v3/tags/{KIT_TRIAL_TAG_ID}/subscribe",
            data=body,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=6) as resp:
            return 200 <= resp.status < 300
    except Exception:
        return False


def _record_trial_signup_fallback(email: str):
    """Persist a signup locally when the Kit call fails — no lead is lost."""
    try:
        line = json.dumps({"email": email, "ts": datetime.utcnow().isoformat()})
        with _trial_lock:
            with open(_TRIAL_SIGNUPS_FALLBACK, "a") as f:
                f.write(line + "\n")
    except Exception:
        pass


def _kit_subscribe_general(email: str) -> bool:
    """Add an email to the Kit general 'subscribe to updates' form. Returns True on 2xx.
    Restores the in-app subscribe modal that used to POST to urapages /api/subscribe."""
    if not KIT_API_KEY or not KIT_SUBSCRIBE_FORM_ID:
        return False
    try:
        body = json.dumps({"api_key": KIT_API_KEY, "email": email}).encode()
        req = urllib.request.Request(
            f"https://api.convertkit.com/v3/forms/{KIT_SUBSCRIBE_FORM_ID}/subscribe",
            data=body,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=6) as resp:
            return 200 <= resp.status < 300
    except Exception:
        return False


def _record_subscribe_fallback(email: str, source: str = ""):
    """Persist an in-app subscribe locally when the Kit call fails — no lead is lost."""
    try:
        line = json.dumps({"email": email, "source": source, "ts": datetime.utcnow().isoformat()})
        with _trial_lock:
            with open(_SUBSCRIBE_FALLBACK, "a") as f:
                f.write(line + "\n")
    except Exception:
        pass

YT_DLP_BIN = shutil.which("yt-dlp") or "yt-dlp"
FFMPEG_BIN = shutil.which("ffmpeg") or "ffmpeg"

jobs = {}  # job_id -> {"status": "...", "log": "...", "file": "...", timestamps}
jobs_lock = threading.RLock()
job_sema = threading.Semaphore(MAX_CONCURRENT_JOBS)
history_lock = threading.Lock()
job_queue = deque()
queue_cv = threading.Condition()


def _client_ip() -> str:
    real_ip = request.headers.get("X-Real-IP", "")
    if real_ip:
        return real_ip.strip()
    return request.remote_addr or "unknown"


def _disk_usage_gb(path: str) -> float:
    total = 0
    for root, _dirs, files in os.walk(path):
        for name in files:
            fp = os.path.join(root, name)
            try:
                total += os.path.getsize(fp)
            except OSError:
                pass
    return total / (1024 ** 3)


def _check_ip_limits(ip: str):
    """Returns (error_message, status_code) tuple or (None, None) if OK.
    On success, increments the active counter and records the request timestamp."""
    now = time.time()
    hour_ago = now - 3600
    with _ip_lock:
        recent = _ip_recent.setdefault(ip, deque())
        while recent and recent[0] < hour_ago:
            recent.popleft()
        if len(recent) >= PER_IP_HOURLY:
            return (f"Hourly request limit reached ({PER_IP_HOURLY}/hr). Try again later.", 429)
        if _ip_jobs_active.get(ip, 0) >= PER_IP_CONCURRENT:
            return (f"Too many active jobs for your IP (max {PER_IP_CONCURRENT}). Wait for one to finish.", 429)
        _ip_jobs_active[ip] = _ip_jobs_active.get(ip, 0) + 1
        recent.append(now)
    return (None, None)


def _release_ip(ip: str):
    if not ip:
        return
    with _ip_lock:
        current = _ip_jobs_active.get(ip, 0)
        if current <= 1:
            _ip_jobs_active.pop(ip, None)
        else:
            _ip_jobs_active[ip] = current - 1


# --- /web edition: user accounts, library index, and subscription tiers -----
# A separate SQLite db (users.db) backs the new mobile-first /web app: real
# accounts (so a saved library follows the user across devices), an audio-less
# "library index" (metadata only — the actual files live on the user's device,
# never here), and a per-day usage counter that enforces the free-tier cap.
# Kept in its own db file, mirroring analytics.db / reviews.db, so nothing here
# is touched by their prunes. Subscription state is a LOCAL CACHE only — once
# the payment app grows a /subscription/check endpoint it becomes the source of
# truth (repo 2), read via _web_user_tier().
USERS_DB = _data_dir / "users.db"
_users_lock = threading.Lock()

# Free splits from paid on the two things that actually cost us: queue time
# (the priority lane) and bandwidth (daily count + per-file size/length caps).
# max_duration is seconds, max_filesize is a yt-dlp size string; 0/"0" = no cap.
# No subscription yet: everyone is on "free", which for now unlocks the full
# feature set (audio + video) with a 10/download-per-day safety cap. The "pro"
# tier is kept for when billing lands (priority lane etc.), but nothing grants it.
WEB_TIER_LIMITS = {
    "free": {"daily": 10,  "max_duration": 0, "max_filesize": "0", "priority": False, "allow_video": True},
    "pro":  {"daily": 500, "max_duration": 0, "max_filesize": "0", "priority": True,  "allow_video": True},
}
WEB_SESSION_COOKIE = "web_session"
WEB_SESSION_TTL_DAYS = 90
# Passwordless "email me a sign-in link" flow. SMTP is blocked on the droplet, so
# delivery goes over HTTPS via Resend when RESEND_API_KEY is set; otherwise the
# link is logged (and, in dev only, echoed in the response — WEB_MAGIC_LINK_ECHO).
WEB_MAGIC_TTL_MIN = 15
WEB_MAGIC_ECHO = os.environ.get("WEB_MAGIC_LINK_ECHO", "") == "1"
RESEND_API_KEY = os.environ.get("RESEND_API_KEY", "")
WEB_MAIL_FROM = os.environ.get("WEB_MAIL_FROM", "+downloads <login@digitaldownloads.space>")
# DEV ONLY: when WEB_DEV_AUTOLOGIN=1, unauthenticated /web requests resolve to a
# fixed account so you can skip the sign-in screen while iterating. Never set this
# in production — it disables the login gate for everyone.
WEB_DEV_AUTOLOGIN = os.environ.get("WEB_DEV_AUTOLOGIN", "") == "1"
WEB_DEV_USER_EMAIL = os.environ.get("WEB_DEV_USER_EMAIL", "dev@example.com")
# DEV ONLY: /web/dev/* tools (e.g. the googlevideo portability tester). 404 unless set.
WEB_DEV_TOOLS = os.environ.get("WEB_DEV_TOOLS", "") == "1"
DEV_TEST_VIDEOS = [
    ("dQw4w9WgXcQ", "Rick Astley — Never Gonna Give You Up"),
    ("9bZkp7q19f0", "PSY — Gangnam Style"),
    ("kJQP7kiw5Fk", "Luis Fonsi — Despacito"),
    ("OPf0YbXqDm0", "Mark Ronson — Uptown Funk"),
    ("JGwWNGJdvx8", "Ed Sheeran — Shape of You"),
    ("60ItHLz5WEA", "Alan Walker — Faded"),
]
# Reuse the online tool's adult-domain blocklist for /web too. Defined here as a
# module constant so /web/start doesn't duplicate the literal set.
_WEB_BLOCKED_DOMAINS = {
    "pornhub", "xvideos", "xnxx", "xhamster", "redtube", "youporn",
    "tube8", "spankbang", "eporner", "tnaflix", "drtuber", "sunporno",
    "txxx", "hdzog", "hclips", "porntrex", "fuq", "beeg", "porn",
    "xxxbunker", "4tube", "porntube", "slutload", "motherless",
    "heavy-r", "efukt", "bestgore", "theync", "crazyshit",
    "anyporn", "nuvid", "pornone", "sexvid", "empflix", "porndig",
    "alohatube", "pornoxo", "3movs", "ashemaletube", "trannytube",
    "shemalestube", "chaturbate", "stripchat", "bongacams", "cam4",
    "livejasmin", "myfreecams", "camsoda", "onlyfans",
}


def _users_conn():
    return sqlite3.connect(USERS_DB, timeout=5)


def _init_users_db():
    with _users_lock, _users_conn() as conn:
        conn.execute(
            "CREATE TABLE IF NOT EXISTS users ("
            "id INTEGER PRIMARY KEY AUTOINCREMENT, "
            "email TEXT UNIQUE NOT NULL, pw_hash TEXT NOT NULL, "
            "tier TEXT NOT NULL DEFAULT 'free', created_at INTEGER NOT NULL)"
        )
        conn.execute(
            "CREATE TABLE IF NOT EXISTS sessions ("
            "token_hash TEXT PRIMARY KEY, user_id INTEGER NOT NULL, "
            "created_at INTEGER NOT NULL, last_seen INTEGER NOT NULL)"
        )
        conn.execute("CREATE INDEX IF NOT EXISTS idx_sessions_user ON sessions(user_id)")
        conn.execute(
            "CREATE TABLE IF NOT EXISTS usage ("
            "user_id INTEGER NOT NULL, day TEXT NOT NULL, "
            "count INTEGER NOT NULL DEFAULT 0, PRIMARY KEY (user_id, day))"
        )
        conn.execute(
            "CREATE TABLE IF NOT EXISTS library_items ("
            "id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER NOT NULL, "
            "source_url TEXT NOT NULL, title TEXT, artist TEXT, cover_url TEXT, "
            "tags TEXT, playlist TEXT, added_at INTEGER NOT NULL)"
        )
        conn.execute("CREATE INDEX IF NOT EXISTS idx_library_user ON library_items(user_id, added_at)")
        conn.execute(
            "CREATE TABLE IF NOT EXISTS magic_links ("
            "token_hash TEXT PRIMARY KEY, email TEXT NOT NULL, "
            "created_at INTEGER NOT NULL, expires_at INTEGER NOT NULL, "
            "used INTEGER NOT NULL DEFAULT 0)"
        )
        # Analytics for the /web app — one row per tracked action. Powers the
        # admin "Web App" tab. event: signup|login|download|cap_hit|handoff_claimed|error.
        conn.execute(
            "CREATE TABLE IF NOT EXISTS web_events ("
            "id INTEGER PRIMARY KEY AUTOINCREMENT, event TEXT NOT NULL, "
            "platform TEXT, fmt TEXT, source TEXT, detail TEXT, "
            "user_id INTEGER, created_at INTEGER NOT NULL)"
        )
        conn.execute("CREATE INDEX IF NOT EXISTS idx_web_events_created ON web_events(created_at)")
        conn.execute("CREATE INDEX IF NOT EXISTS idx_web_events_event ON web_events(event)")


_init_users_db()


def _hash_token(token: str) -> str:
    return hashlib.sha256((token or "").encode()).hexdigest()


def _create_user(email: str, password: str):
    """Returns (user_id, error). Email normalised lowercase; password hashed."""
    email = (email or "").strip().lower()
    if not _EMAIL_RE.match(email):
        return None, "Enter a valid email address."
    if len(password or "") < 8:
        return None, "Password must be at least 8 characters."
    pw_hash = generate_password_hash(password, method="pbkdf2:sha256")
    now = int(time.time())
    try:
        with _users_lock, _users_conn() as conn:
            cur = conn.execute(
                "INSERT INTO users (email, pw_hash, tier, created_at) VALUES (?,?,?,?)",
                (email, pw_hash, "free", now),
            )
            return cur.lastrowid, None
    except sqlite3.IntegrityError:
        return None, "An account with that email already exists."
    except Exception:
        return None, "Could not create the account. Try again."


def _verify_login(email: str, password: str):
    email = (email or "").strip().lower()
    with _users_lock, _users_conn() as conn:
        row = conn.execute("SELECT id, pw_hash FROM users WHERE email=?", (email,)).fetchone()
    if not row or not check_password_hash(row[1], password or ""):
        return None
    return row[0]


def _create_session(user_id: int) -> str:
    token = secrets.token_urlsafe(32)
    now = int(time.time())
    with _users_lock, _users_conn() as conn:
        conn.execute(
            "INSERT INTO sessions (token_hash, user_id, created_at, last_seen) VALUES (?,?,?,?)",
            (_hash_token(token), user_id, now, now),
        )
    return token


def _destroy_session(token: str):
    if not token:
        return
    with _users_lock, _users_conn() as conn:
        conn.execute("DELETE FROM sessions WHERE token_hash=?", (_hash_token(token),))


def _session_token_from_request(req) -> str:
    auth = req.headers.get("Authorization", "")
    if auth.startswith("Bearer "):
        return auth[7:].strip()
    return req.cookies.get(WEB_SESSION_COOKIE, "") or ""


def _current_web_user(req):
    """Resolve the logged-in /web user from a Bearer token (the iOS app) or the
    session cookie (browser). Returns a dict or None; expires stale sessions.
    Falls back to a fixed dev account when WEB_DEV_AUTOLOGIN is set."""
    token = _session_token_from_request(req)
    if token:
        thash = _hash_token(token)
        cutoff = int(time.time()) - WEB_SESSION_TTL_DAYS * 86400
        with _users_lock, _users_conn() as conn:
            row = conn.execute(
                "SELECT s.user_id, s.created_at, u.email, u.tier "
                "FROM sessions s JOIN users u ON u.id = s.user_id WHERE s.token_hash=?",
                (thash,),
            ).fetchone()
            if row and row[1] >= cutoff:
                conn.execute("UPDATE sessions SET last_seen=? WHERE token_hash=?", (int(time.time()), thash))
                return {"id": row[0], "email": row[2], "tier": row[3]}
            if row:
                conn.execute("DELETE FROM sessions WHERE token_hash=?", (thash,))
    if WEB_DEV_AUTOLOGIN:
        uid = _find_or_create_user_by_email(WEB_DEV_USER_EMAIL)
        with _users_lock, _users_conn() as conn:
            trow = conn.execute("SELECT tier FROM users WHERE id=?", (uid,)).fetchone()
        return {"id": uid, "email": WEB_DEV_USER_EMAIL, "tier": trow[0] if trow else "free"}
    return None


def _web_user_tier(user) -> str:
    """Effective tier. Local `tier` column for now; once the payment app exposes
    a subscription check (repo 2) this consults it as the source of truth."""
    tier = (user or {}).get("tier", "free")
    return tier if tier in WEB_TIER_LIMITS else "free"


def _usage_today(user_id: int) -> int:
    day = datetime.utcnow().strftime("%Y-%m-%d")
    with _users_lock, _users_conn() as conn:
        row = conn.execute("SELECT count FROM usage WHERE user_id=? AND day=?", (user_id, day)).fetchone()
    return row[0] if row else 0


def _bump_usage(user_id: int):
    day = datetime.utcnow().strftime("%Y-%m-%d")
    with _users_lock, _users_conn() as conn:
        conn.execute(
            "INSERT INTO usage (user_id, day, count) VALUES (?,?,1) "
            "ON CONFLICT(user_id, day) DO UPDATE SET count = count + 1",
            (user_id, day),
        )


def _web_platform() -> str:
    ua = (request.headers.get("User-Agent") or "").lower()
    if any(x in ua for x in ("iphone", "ipad", "ipod")):
        return "ios"
    if "android" in ua:
        return "android"
    if any(x in ua for x in ("windows", "macintosh", "mac os", "cros", "linux")):
        return "desktop"
    return "other"


def _web_source(url: str) -> str:
    h = (urlparse(url or "").hostname or "").lower()
    if "youtu" in h:
        return "youtube"
    if "soundcloud" in h:
        return "soundcloud"
    if "spotify" in h:
        return "spotify"
    if "apple" in h:
        return "apple"
    return "other" if h else "unknown"


def _web_event(event, user_id=None, platform=None, fmt=None, source=None, detail=None):
    """Record one /web analytics row. Best-effort — never breaks a request."""
    try:
        with _users_lock, _users_conn() as conn:
            conn.execute(
                "INSERT INTO web_events (event, platform, fmt, source, detail, user_id, created_at) "
                "VALUES (?,?,?,?,?,?,?)",
                (event, platform, fmt, source, detail, user_id, int(time.time())),
            )
    except Exception:
        pass


def _set_web_cookie(resp, token: str):
    resp.set_cookie(
        WEB_SESSION_COOKIE, token, max_age=WEB_SESSION_TTL_DAYS * 86400,
        httponly=True, samesite="Lax", secure=request.is_secure, path="/",
    )
    return resp


def _create_magic_link(email: str):
    """Returns (token, error). Token is single-use and expires in WEB_MAGIC_TTL_MIN."""
    email = (email or "").strip().lower()
    if not _EMAIL_RE.match(email):
        return None, "Enter a valid email address."
    token = secrets.token_urlsafe(32)
    now = int(time.time())
    with _users_lock, _users_conn() as conn:
        conn.execute(
            "INSERT INTO magic_links (token_hash, email, created_at, expires_at, used) "
            "VALUES (?,?,?,?,0)",
            (_hash_token(token), email, now, now + WEB_MAGIC_TTL_MIN * 60),
        )
    return token, None


def _consume_magic_link(token: str):
    """Validate + burn a magic-link token. Returns the email or None."""
    if not token:
        return None
    thash = _hash_token(token)
    now = int(time.time())
    with _users_lock, _users_conn() as conn:
        row = conn.execute(
            "SELECT email, expires_at, used FROM magic_links WHERE token_hash=?", (thash,)
        ).fetchone()
        if not row or row[2] or row[1] < now:
            return None
        conn.execute("UPDATE magic_links SET used=1 WHERE token_hash=?", (thash,))
        return row[0]


def _find_or_create_user_by_email(email: str) -> int:
    """For passwordless sign-in: return the user id, creating a free account with
    an unusable random password if the email is new."""
    email = (email or "").strip().lower()
    now = int(time.time())
    with _users_lock, _users_conn() as conn:
        row = conn.execute("SELECT id FROM users WHERE email=?", (email,)).fetchone()
        if row:
            return row[0]
        pw_hash = generate_password_hash(secrets.token_urlsafe(24), method="pbkdf2:sha256")
        cur = conn.execute(
            "INSERT INTO users (email, pw_hash, tier, created_at) VALUES (?,?,?,?)",
            (email, pw_hash, "free", now),
        )
        return cur.lastrowid


def _send_login_email(email: str, link: str) -> bool:
    """Best-effort delivery of the sign-in link. Uses Resend over HTTPS when
    configured (SMTP is blocked on the droplet); otherwise logs it and returns
    False so the caller can fall back to the dev echo."""
    if not RESEND_API_KEY:
        try:
            with (_data_dir / "magic-links.log").open("a", encoding="utf-8") as f:
                f.write("%d\t%s\t%s\n" % (int(time.time()), email, link))
        except Exception:
            pass
        return False
    try:
        body = json.dumps({
            "from": WEB_MAIL_FROM,
            "to": [email],
            "subject": "Your +downloads sign-in link",
            "html": (
                "<p>Tap to sign in to +downloads:</p>"
                "<p><a href=\"%s\">Sign in</a></p>"
                "<p>This link expires in %d minutes. If you didn't request it, ignore this email.</p>"
                % (link, WEB_MAGIC_TTL_MIN)
            ),
        }).encode()
        req = urllib.request.Request(
            "https://api.resend.com/emails", data=body,
            headers={"Authorization": "Bearer " + RESEND_API_KEY, "Content-Type": "application/json",
                     # api.resend.com is behind Cloudflare, which bot-blocks the default
                     # Python-urllib UA (403 "error code: 1010"). A non-default UA passes.
                     "User-Agent": "downloads-web/1.0"},
        )
        urllib.request.urlopen(req, timeout=8).read()
        return True
    except Exception:
        return False


_COOKIE_ERROR_PATTERNS = [
    "Sign in to confirm you're not a bot",
    "Sign in to confirm you",
    "cookies expired",
    "does not look like a Netscape format cookies file",
    "Use --cookies-from-browser or --cookies",
]


def _send_admin_email(subject: str, text: str) -> bool:
    """Send an admin alert to ALERT_EMAIL over Resend (HTTPS; SMTP is DO-blocked).
    Sets a User-Agent header — api.resend.com is behind Cloudflare, which 403s the
    default Python-urllib UA ("error code: 1010"). No-op if unconfigured."""
    if not RESEND_API_KEY or not ALERT_EMAIL:
        return False
    try:
        payload = json.dumps({
            "from": WEB_MAIL_FROM,
            "to": [ALERT_EMAIL],
            "subject": subject,
            "text": text,
        }).encode()
        req = urllib.request.Request(
            "https://api.resend.com/emails", data=payload,
            headers={"Authorization": "Bearer " + RESEND_API_KEY, "Content-Type": "application/json",
                     "User-Agent": "downloads-web/1.0"},
        )
        urllib.request.urlopen(req, timeout=8).read()
        return True
    except Exception:
        return False


def _check_cookie_alert(log_output: str):
    global _last_cookie_alert
    if not RESEND_API_KEY or not ALERT_EMAIL:
        return
    if not any(pattern in log_output for pattern in _COOKIE_ERROR_PATTERNS):
        return
    with _cookie_alert_lock:
        if time.time() - _last_cookie_alert < 86400:
            return
        _last_cookie_alert = time.time()
    _send_admin_email(
        "[+downloads] YouTube cookies expired — action needed",
        "+downloads: YouTube cookies have expired or are invalid.\n\n"
        "Downloads that rely on YouTube (including Spotify/Apple Music) will fail "
        "until you upload fresh cookies.\n\n"
        "To fix:\n"
        "1. Open Chrome, go to youtube.com (make sure you're logged in)\n"
        "2. Use the 'Get cookies.txt LOCALLY' extension to export cookies\n"
        "3. Upload at https://digitaldownloads.space/admin\n\n"
        f"Error detected:\n{log_output[-500:]}"
    )


def _send_review_alert(rating, name, body):
    """Email a heads-up when a new review needs moderation, so the admin doesn't
    have to poll /admin. Sends via Resend (SMTP is DO-blocked); no-ops if unset.
    Fired on a background thread so it never slows the form submit."""
    if not RESEND_API_KEY or not ALERT_EMAIL:
        return
    _send_admin_email(
        f"[+downloads] New review ({rating}★) awaiting approval",
        "A new +downloads review is awaiting approval.\n\n"
        f"Rating: {rating}/5\n"
        f"Name:   {name or 'Anonymous'}\n"
        f"Review: {(body or '(no text)')[:1000]}\n\n"
        "Approve or hide it at https://digitaldownloads.space/admin (Reviews section)."
    )


def _is_safe_path(path: str) -> bool:
    try:
        return os.path.realpath(path).startswith(os.path.realpath(DOWNLOAD_DIR))
    except (ValueError, OSError):
        return False


ADMIN_HTML = """
<!doctype html>
<html>
<head>
  <meta charset="utf-8">
  <title>+downloads / admin</title>
  <link rel="icon" type="image/svg+xml" href="/static/favicon.svg">
  <link rel="icon" type="image/png" sizes="64x64" href="/static/favicon.png">
  <link rel="apple-touch-icon" href="/static/icon-192.png">
  <style>
    *, *::before, *::after { box-sizing: border-box; margin: 0; padding: 0; }
    body {
      font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
      background: #1a1818;
      color: #f0eef0;
      min-height: 100vh;
      padding: 32px 16px 64px;
    }
    .wrap { max-width: 860px; margin: 0 auto; }
    h1 {
      font-size: 22px; font-weight: 800; color: #db52a6;
      letter-spacing: -0.5px; margin-bottom: 24px;
    }
    .card {
      background: #242222; border: 1px solid #2e2c2c;
      border-radius: 16px; padding: 24px 28px; margin-bottom: 20px;
    }
    .card-title {
      font-size: 12px; font-weight: 700; text-transform: uppercase;
      letter-spacing: 0.08em; color: #666; margin-bottom: 16px;
    }
    label {
      display: block; font-size: 13px; font-weight: 600;
      color: #888; margin-bottom: 6px; margin-top: 14px;
    }
    label:first-of-type { margin-top: 0; }
    input[type=password], input[type=file] {
      width: 100%; background: #1a1818; border: 1.5px solid #353333;
      color: #f0eef0; padding: 11px 14px; border-radius: 10px;
      font-size: 14px; outline: none; transition: border-color 0.2s;
    }
    input[type=password]:focus { border-color: #db52a6; }
    input[type=file] { cursor: pointer; }
    input::placeholder { color: #464444; }
    .btn-row { display: flex; gap: 10px; margin-top: 18px; }
    .btn {
      flex: 1; background: #db52a6; color: #fff; border: none;
      padding: 12px; border-radius: 10px; font-size: 14px; font-weight: 700;
      cursor: pointer; transition: background 0.15s, transform 0.1s;
    }
    .btn:hover { background: #c9479a; }
    .btn:active { transform: scale(0.97); }
    .btn:disabled { opacity: 0.5; cursor: default; transform: none; }
    .btn-outline {
      flex: 1; background: #1a1818; color: #db52a6;
      border: 1.5px solid #db52a6; padding: 12px; border-radius: 10px;
      font-size: 14px; font-weight: 700; cursor: pointer;
      transition: background 0.15s;
    }
    .btn-outline:hover { background: rgba(219,82,166,0.08); }
    #upload-msg {
      margin-top: 12px; font-size: 13px; font-weight: 600;
      min-height: 18px; text-align: center;
    }
    .ok  { color: #4caf7d; }
    .err { color: #e05c5c; }

    /* Reviews moderation */
    .rev-row { padding: 13px 0; border-bottom: 1px solid #222; }
    .rev-row:last-child { border-bottom: none; }
    .rev-head { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; }
    .rev-stars { color: #bf9b3a; letter-spacing: 1px; }
    .rev-name { font-weight: 700; font-size: 13px; }
    .rev-src { font-size: 11px; color: #777; background: #222; padding: 1px 7px; border-radius: 8px; }
    .rev-time { font-size: 11px; color: #666; margin-left: auto; }
    .rev-body { font-size: 13px; color: #cfc8ce; line-height: 1.5; margin: 7px 0 0; white-space: pre-wrap; }
    .rev-actions { margin-top: 9px; display: flex; gap: 8px; }
    .rev-btn { border: none; border-radius: 7px; padding: 5px 14px; font-size: 12px; font-weight: 600; cursor: pointer; }
    .rev-btn.ok { background: #1f5d3a; color: #cdebd8; }
    .rev-btn.no { background: #2a2222; color: #e0a0a0; border: 1px solid #3a2a2a; }

    /* Summary cards */
    .stat-grid {
      display: grid; grid-template-columns: repeat(4, 1fr); gap: 12px;
      margin-bottom: 20px;
    }
    .stat-card {
      background: #242222; border: 1px solid #2e2c2c;
      border-radius: 14px; padding: 18px 20px;
    }
    .stat-label { font-size: 11px; font-weight: 700; text-transform: uppercase;
      letter-spacing: 0.07em; color: #555; margin-bottom: 6px; }
    .stat-val { font-size: 32px; font-weight: 800; line-height: 1; }
    .stat-sub { font-size: 12px; color: #666; margin-top: 4px; }
    .c-pink  { color: #db52a6; }
    .c-green { color: #4caf7d; }
    .c-red   { color: #e05c5c; }
    .c-blue  { color: #5b9cf6; }

    /* Type breakdown */
    .type-row { display: flex; flex-wrap: wrap; gap: 10px; }
    .type-pill {
      display: flex; align-items: center; gap: 8px;
      background: #1a1818; border: 1px solid #2e2c2c;
      border-radius: 99px; padding: 7px 14px; font-size: 13px; font-weight: 600;
    }
    .type-dot { width: 8px; height: 8px; border-radius: 50%; flex-shrink: 0; }
    .type-count { color: #888; font-size: 12px; margin-left: 2px; }

    /* Table */
    .tbl { width: 100%; border-collapse: collapse; font-size: 13px; }
    .tbl th {
      text-align: left; font-size: 11px; font-weight: 700;
      text-transform: uppercase; letter-spacing: 0.07em;
      color: #555; padding: 0 10px 10px 0; border-bottom: 1px solid #2e2c2c;
    }
    .tbl td {
      padding: 10px 10px 10px 0; border-bottom: 1px solid #222;
      vertical-align: middle;
    }
    .tbl tr:last-child td { border-bottom: none; }
    .tbl tr:hover td { background: rgba(255,255,255,0.02); }
    .badge {
      display: inline-block; padding: 3px 9px; border-radius: 99px;
      font-size: 11px; font-weight: 700; text-transform: uppercase;
      letter-spacing: 0.05em; white-space: nowrap;
    }
    .badge-done     { background: rgba(76,175,125,0.15); color: #4caf7d; }
    .badge-error    { background: rgba(224,92,92,0.15);  color: #e05c5c; }
    .badge-cancelled{ background: rgba(100,100,100,0.15);color: #777; }
    .badge-running  { background: rgba(91,156,246,0.15); color: #5b9cf6; }
    .badge-queued   { background: rgba(255,200,80,0.15); color: #f0b429; }
    .url-cell { max-width: 320px; overflow: hidden; text-overflow: ellipsis;
      white-space: nowrap; color: #aaa; font-size: 12px; }
    .time-cell { color: #555; font-size: 12px; white-space: nowrap; }
    #stats-section { display: none; }
    .refresh-row { display: flex; justify-content: flex-end; margin-bottom: 12px; }
    .refresh-btn {
      background: none; border: 1px solid #353333; color: #666;
      padding: 6px 14px; border-radius: 8px; font-size: 12px;
      cursor: pointer; transition: color 0.15s, border-color 0.15s;
    }
    .refresh-btn:hover { color: #f0eef0; border-color: #555; }
    .c-amber { color: #bf9b3a; }

    /* Installer builds */
    .build-row { padding: 14px 0; border-bottom: 1px solid #222; }
    .build-row:first-of-type { padding-top: 2px; }
    .build-row:last-of-type { border-bottom: none; padding-bottom: 2px; }
    .build-top { display: flex; align-items: baseline; gap: 10px; margin-bottom: 9px; }
    .build-os { font-size: 14px; font-weight: 700; color: #f0eef0; }
    .build-cur { font-size: 12px; word-break: break-all; }
    .build-cur.ok { color: #4caf7d; }
    .build-cur.none { color: #555; }
    .build-actions { display: flex; gap: 8px; align-items: center; flex-wrap: wrap; }
    .build-actions input[type=file] { flex: 1; min-width: 170px; padding: 8px 10px; font-size: 13px; }
    .build-btn { padding: 9px 16px; border-radius: 8px; font-size: 12px; font-weight: 700; cursor: pointer; border: none; }
    .build-btn.up { background: #db52a6; color: #fff; }
    .build-btn.up:hover { background: #c9479a; }
    .build-btn.del { background: #1a1818; color: #e05c5c; border: 1px solid #e05c5c; }
    .build-btn.del:hover { background: rgba(224,92,92,0.08); }
    #build-msg { margin-top: 12px; font-size: 13px; font-weight: 600; min-height: 16px; }

    /* Page-view analytics */
    .section-head { font-size: 15px; font-weight: 800; color: #f0eef0; margin: 30px 0 14px; }
    .section-head:first-of-type { margin-top: 4px; }
    .chart { display: flex; align-items: flex-end; gap: 3px; height: 150px; }
    .chart-col { flex: 1; display: flex; flex-direction: column; align-items: center;
      justify-content: flex-end; gap: 5px; height: 100%; }
    .chart-bar { width: 100%; background: #db52a6; border-radius: 3px 3px 0 0; }
    .chart-lbl { font-size: 9px; color: #555; white-space: nowrap; line-height: 1; }
    .pv-row { display: grid; grid-template-columns: 1fr 1fr; gap: 20px; }
    .bar-row { margin-bottom: 13px; }
    .bar-row:last-child { margin-bottom: 0; }
    .bar-head { display: flex; justify-content: space-between; align-items: baseline;
      font-size: 13px; margin-bottom: 5px; }
    .bar-head .bp { color: #f0eef0; font-weight: 600; word-break: break-all; }
    .bar-head .bc { color: #888; font-size: 12px; padding-left: 10px; }
    .bar-track { height: 8px; background: #1a1818; border-radius: 99px; overflow: hidden; }
    .bar-fill { height: 100%; background: #db52a6; border-radius: 99px; }
    @media (max-width: 600px) {
      .stat-grid { grid-template-columns: repeat(2, 1fr); }
      .url-cell { max-width: 140px; }
      .pv-row { grid-template-columns: 1fr; }
    }
    .admintabs { display:flex; gap:8px; margin:0 0 18px; }
    .admintab { background:#242222; border:1px solid #2e2c2c; color:#aaa; padding:9px 16px; border-radius:9px; font-weight:600; font-size:14px; cursor:pointer; }
    .admintab.active { background:#db52a6; border-color:#db52a6; color:#fff; }
    .wstat-grid { display:grid; grid-template-columns:repeat(4,1fr); gap:12px; margin-top:6px; }
    .wstat { background:#1e1c1c; border:1px solid #2e2c2c; border-radius:10px; padding:14px; }
    .wstat .n { font-size:24px; font-weight:800; color:#f0eef0; }
    .wstat .l { font-size:12px; color:#888; margin-top:2px; }
    .wbar { display:grid; grid-template-columns:100px 1fr 46px; align-items:center; gap:10px; font-size:13px; color:#ccc; margin:7px 0; }
    .wbar .track { height:8px; background:#242222; border-radius:99px; overflow:hidden; }
    .wbar .fill { height:100%; background:#db52a6; }
    .wbar .v { text-align:right; color:#f0eef0; font-weight:700; }
    .wday { display:flex; align-items:flex-end; gap:3px; height:60px; margin-top:8px; }
    .wday .c { flex:1; background:#db52a6; border-radius:2px 2px 0 0; min-height:2px; }
    .wrecent .row { display:grid; grid-template-columns:120px 64px 1fr auto; gap:8px; padding:5px 0; border-top:1px solid #2e2c2c; color:#bbb; font-size:13px; }
    @media (max-width:600px){ .wstat-grid{ grid-template-columns:repeat(2,1fr);} .wrecent .row{ grid-template-columns:1fr auto;} }
  </style>
</head>
<body>
  <div class="wrap">
    <h1>+downloads admin</h1>

    <div class="card">
      <div class="card-title">Admin</div>
      <label for="pw">Password</label>
      <input type="password" id="pw" placeholder="YT_UI_COOKIES_PASSWORD">
      <div class="btn-row">
        <button class="btn" onclick="loadStats()">Load Stats</button>
      </div>
      <div style="border-top:1px solid #2e2c2c;margin:20px 0 16px"></div>
      <label for="cfile" style="margin-top:0">cookies.txt</label>
      <div style="display:flex;gap:8px;align-items:center;margin-top:6px">
        <input type="file" id="cfile" accept=".txt" style="flex:1;margin:0">
        <button class="btn" id="upload-btn" onclick="uploadCookies()" style="flex:none;padding:11px 18px;font-size:13px">Upload Cookies</button>
      </div>
      <div style="margin-top:14px">
        <button onclick="clearHistory()" style="background:none;border:none;color:#555;font-size:12px;font-weight:600;cursor:pointer;padding:0;text-decoration:underline;text-underline-offset:2px">Clear download history…</button>
      </div>
      <div id="upload-msg" style="margin-top:10px"></div>
    </div>

    <div class="admintabs">
      <button class="admintab active" id="tab-btn-overview" onclick="showTab('overview')">Overview</button>
      <button class="admintab" id="tab-btn-webapp" onclick="showTab('webapp')">Web App</button>
    </div>

    <div id="tab-webapp" style="display:none">
      <div class="refresh-row">
        <button class="refresh-btn" onclick="loadWebStats()">&#8635; Refresh</button>
      </div>
      <div id="webstats"><div class="wstat .l" style="color:#888">Enter the password above, then this loads automatically.</div></div>
    </div>

    <div class="card" id="svc-card">
      <div class="card-title">Service Control</div>
      <div style="display:flex;align-items:center;gap:16px;flex-wrap:wrap">
        <div id="pause-status" style="font-size:14px;font-weight:600;color:#888">Status: unknown</div>
        <button class="btn" id="pause-btn" onclick="togglePause()" style="flex:none;padding:10px 22px">Toggle Pause</button>
      </div>
      <div id="pause-msg" style="margin-top:10px;font-size:13px;font-weight:600;min-height:16px"></div>
    </div>

    <div id="stats-section">
      <div class="refresh-row">
        <button class="refresh-btn" onclick="loadStats()">&#8635; Refresh</button>
      </div>

      <div class="card">
        <div class="card-title">Installer Builds</div>
        <div class="build-row">
          <div class="build-top">
            <span class="build-os">macOS</span>
            <span class="build-cur none" id="build-cur-mac">Load stats to view</span>
          </div>
          <div class="build-actions">
            <input type="file" id="bf-mac">
            <button class="build-btn up" onclick="uploadBuild('mac')">Upload</button>
            <button class="build-btn del" id="build-del-mac" onclick="deleteBuild('mac')" style="display:none">Delete</button>
          </div>
        </div>
        <div class="build-row">
          <div class="build-top">
            <span class="build-os">Windows</span>
            <span class="build-cur none" id="build-cur-win">Load stats to view</span>
          </div>
          <div class="build-actions">
            <input type="file" id="bf-win">
            <button class="build-btn up" onclick="uploadBuild('win')">Upload</button>
            <button class="build-btn del" id="build-del-win" onclick="deleteBuild('win')" style="display:none">Delete</button>
          </div>
        </div>
        <div class="build-row">
          <div class="build-top">
            <span class="build-os">Linux</span>
            <span class="build-cur none" id="build-cur-linux">Load stats to view</span>
          </div>
          <div class="build-actions">
            <input type="file" id="bf-linux">
            <button class="build-btn up" onclick="uploadBuild('linux')">Upload</button>
            <button class="build-btn del" id="build-del-linux" onclick="deleteBuild('linux')" style="display:none">Delete</button>
          </div>
        </div>
        <div id="build-msg"></div>
      </div>

      <div class="card">
        <div class="card-title">Trial Installer Builds</div>
        <div class="build-row">
          <div class="build-top">
            <span class="build-os">macOS</span>
            <span class="build-cur none" id="build-cur-trial-mac">Load stats to view</span>
          </div>
          <div class="build-actions">
            <input type="file" id="bf-trial-mac">
            <button class="build-btn up" onclick="uploadBuild('mac', 'trial')">Upload</button>
            <button class="build-btn del" id="build-del-trial-mac" onclick="deleteBuild('mac', 'trial')" style="display:none">Delete</button>
          </div>
        </div>
        <div class="build-row">
          <div class="build-top">
            <span class="build-os">Windows</span>
            <span class="build-cur none" id="build-cur-trial-win">Load stats to view</span>
          </div>
          <div class="build-actions">
            <input type="file" id="bf-trial-win">
            <button class="build-btn up" onclick="uploadBuild('win', 'trial')">Upload</button>
            <button class="build-btn del" id="build-del-trial-win" onclick="deleteBuild('win', 'trial')" style="display:none">Delete</button>
          </div>
        </div>
        <div class="build-row">
          <div class="build-top">
            <span class="build-os">Linux</span>
            <span class="build-cur none" id="build-cur-trial-linux">Load stats to view</span>
          </div>
          <div class="build-actions">
            <input type="file" id="bf-trial-linux">
            <button class="build-btn up" onclick="uploadBuild('linux', 'trial')">Upload</button>
            <button class="build-btn del" id="build-del-trial-linux" onclick="deleteBuild('linux', 'trial')" style="display:none">Delete</button>
          </div>
        </div>
        <div id="build-msg-trial"></div>
      </div>

      <div class="section-head">Reviews</div>
      <div class="card">
        <div class="card-title">Pending <span id="reviews-summary" style="color:#888; font-weight:400; font-size:12px;"></span></div>
        <div id="reviews-pending"></div>
        <div id="review-msg"></div>
      </div>
      <div class="card">
        <div class="card-title">Approved (live on the site)</div>
        <div id="reviews-approved"></div>
      </div>

      <div class="section-head">Desktop Active Installs</div>
      <div class="stat-grid" id="li-grid"></div>
      <div class="card">
        <div class="card-title">Daily Launches &middot; Last 30 Days</div>
        <div class="chart" id="li-chart"></div>
      </div>
      <div class="card">
        <div class="card-title">DAU Trend &middot; All Time<span id="li-trend-sub" style="color:#777;font-weight:400;font-size:12px"></span></div>
        <div id="li-trend"></div>
      </div>
      <div class="pv-row">
        <div class="card">
          <div class="card-title">Weekly Installs &middot; New vs Returning <span style="color:#777;font-weight:400;font-size:11px">(id-reporting builds; early weeks overstate "new")</span></div>
          <div id="li-ret-weekly"></div>
        </div>
        <div class="card">
          <div class="card-title">Retention &middot; % active in week N after first seen</div>
          <div id="li-ret-curve"></div>
        </div>
      </div>
      <div class="pv-row">
        <div class="card">
          <div class="card-title">By Version &middot; Last 30 Days</div>
          <div id="li-versions"></div>
        </div>
        <div class="card">
          <div class="card-title">By OS &middot; Last 30 Days</div>
          <div id="li-os"></div>
        </div>
      </div>

      <div class="section-head">Page Views</div>
      <div class="stat-grid" id="pv-grid"></div>
      <div class="card">
        <div class="card-title">Daily Views &middot; Last 30 Days</div>
        <div class="chart" id="pv-chart"></div>
      </div>
      <div class="pv-row">
        <div class="card">
          <div class="card-title">Top Pages &middot; Last 30 Days</div>
          <div id="pv-paths"></div>
        </div>
        <div class="card">
          <div class="card-title">Recent Views</div>
          <table class="tbl">
            <thead><tr><th>Time</th><th>Page</th></tr></thead>
            <tbody id="pv-recent"></tbody>
          </table>
        </div>
      </div>

    </div>
  </div>

  <script>
    const TYPE_COLORS = {
      video: '#db52a6', audio: '#4caf7d', soundcloud: '#ff5500',
      spotify: '#1db954', apple_music: '#fc3c44'
    };

    function pw() { return document.getElementById('pw').value; }

    function relTime(iso) {
      if (!iso) return '—';
      const diff = Math.floor((Date.now() - new Date(iso + (iso.endsWith('Z') ? '' : 'Z'))) / 1000);
      if (diff < 60)   return diff + 's ago';
      if (diff < 3600) return Math.floor(diff/60) + 'm ago';
      if (diff < 86400)return Math.floor(diff/3600) + 'h ago';
      return Math.floor(diff/86400) + 'd ago';
    }

    function statusBadge(s) {
      const cls = {done:'badge-done',error:'badge-error',cancelled:'badge-cancelled',
                   running:'badge-running',queued:'badge-queued'}[s] || 'badge-cancelled';
      return '<span class="badge ' + cls + '">' + s + '</span>';
    }

    function typePill(t, count) {
      const color = TYPE_COLORS[t] || '#888';
      return '<div class="type-pill">'
        + '<span class="type-dot" style="background:' + color + '"></span>'
        + '<span>' + t + '</span>'
        + '<span class="type-count">' + count + '</span>'
        + '</div>';
    }

    async function uploadCookies() {
      const file = document.getElementById('cfile').files[0];
      const msg  = document.getElementById('upload-msg');
      const btn  = document.getElementById('upload-btn');
      msg.textContent = ''; msg.className = '';
      if (!pw())   { msg.textContent = 'Password required.';   msg.className = 'err'; return; }
      if (!file)   { msg.textContent = 'Select a file first.'; msg.className = 'err'; return; }
      btn.disabled = true; btn.textContent = 'Uploading…';
      try {
        const fd = new FormData();
        fd.append('password', pw());
        fd.append('cookies', file);
        const r = await fetch('/upload-cookies', { method: 'POST', body: fd });
        const j = await r.json();
        if (r.ok) {
          msg.textContent = 'Uploaded successfully.'; msg.className = 'ok';
          document.getElementById('cfile').value = '';
        } else {
          msg.textContent = j.error || 'Upload failed.'; msg.className = 'err';
        }
      } catch (e) { msg.textContent = 'Network error.'; msg.className = 'err'; }
      finally { btn.disabled = false; btn.textContent = 'Upload'; }
    }

    function showTab(name) {
      var web = name === 'webapp';
      document.getElementById('svc-card').style.display = web ? 'none' : '';
      document.getElementById('stats-section').style.display = web ? 'none' : '';
      document.getElementById('tab-webapp').style.display = web ? '' : 'none';
      document.getElementById('tab-btn-overview').classList.toggle('active', !web);
      document.getElementById('tab-btn-webapp').classList.toggle('active', web);
      if (web) loadWebStats();
    }

    function wsGrid(items) {
      return '<div class="wstat-grid">' + items.map(function(it){
        return '<div class="wstat"><div class="n">' + it[1] + '</div><div class="l">' + it[0] + '</div></div>';
      }).join('') + '</div>';
    }
    function wsBars(obj) {
      var keys = Object.keys(obj || {});
      if (!keys.length) return '<div class="l" style="color:#666">no data yet</div>';
      var max = Math.max.apply(null, keys.map(function(k){ return obj[k]; }));
      return keys.sort(function(a,b){ return obj[b]-obj[a]; }).map(function(k){
        var pct = max ? Math.round(obj[k]/max*100) : 0;
        return '<div class="wbar"><span>' + k + '</span><span class="track"><span class="fill" style="width:' + pct + '%"></span></span><span class="v">' + obj[k] + '</span></div>';
      }).join('');
    }
    function renderWebStats(d) {
      var u = d.users||{}, lib = d.library||{}, dl = d.downloads||{}, act = d.activity_7d||{};
      var daily = dl.daily||[];
      var dmax = daily.reduce(function(m,x){ return Math.max(m, x.count); }, 0);
      var dayBars = daily.map(function(x){
        var h = dmax ? Math.round(x.count/dmax*100) : 0;
        return '<div class="c" style="height:' + h + '%" title="' + x.day + ': ' + x.count + '"></div>';
      }).join('');
      var recent = (d.recent||[]).map(function(r){
        var t = new Date(r.created_at*1000).toLocaleString();
        var meta = [r.fmt, r.source, r.detail].filter(Boolean).join(' / ');
        return '<div class="row"><span>' + r.event + '</span><span>' + (r.platform||'') + '</span><span>' + meta + '</span><span>' + t + '</span></div>';
      }).join('');
      return ''
        + '<div class="card"><div class="card-title">Accounts</div>'
        +   wsGrid([['Total users', u.total||0], ['New (7d)', u.new_7d||0], ['New (30d)', u.new_30d||0], ['Active (7d)', u.active_7d||0]])
        + '</div>'
        + '<div class="card"><div class="card-title">Downloads</div>'
        +   wsGrid([['Total', dl.total||0], ['Today', dl.today||0], ['Last 7d', dl.last_7d||0], ['Last 30d', dl.last_30d||0]])
        +   '<div class="wday">' + dayBars + '</div><div class="l" style="margin-top:4px">downloads/day (last 30 days)</div>'
        +   '<div style="margin-top:14px"><div class="l" style="margin-bottom:4px">By platform</div>' + wsBars(dl.by_platform) + '</div>'
        +   '<div style="margin-top:12px"><div class="l" style="margin-bottom:4px">By format</div>' + wsBars(dl.by_format) + '</div>'
        +   '<div style="margin-top:12px"><div class="l" style="margin-bottom:4px">By source</div>' + wsBars(dl.by_source) + '</div>'
        + '</div>'
        + '<div class="card"><div class="card-title">Library</div>'
        +   wsGrid([['Saved items', lib.total_items||0], ['Users w/ library', lib.users_with_items||0], ['Avg / user', lib.avg_per_user||0], ['Hit cap today', d.today_cap_hitters||0]])
        + '</div>'
        + '<div class="card"><div class="card-title">Activity (7 days)</div>'
        +   wsGrid([['Signups', act.signup||0], ['Logins', act.login||0], ['Downloads', act.download||0], ['+media pulls', act.handoff_claimed||0]])
        +   '<div class="l" style="margin-top:10px">Cap hits: <b style="color:#f0eef0">' + (act.cap_hit||0) + '</b> &nbsp; Errors: <b style="color:#f0eef0">' + (act.error||0) + '</b></div>'
        + '</div>'
        + '<div class="card"><div class="card-title">Recent activity</div><div class="wrecent">' + (recent || '<div class="l">no events yet</div>') + '</div></div>';
    }
    async function loadWebStats() {
      var pw = document.getElementById('pw').value;
      var el = document.getElementById('webstats');
      el.innerHTML = 'Loading&hellip;';
      try {
        var r = await fetch('/admin/web-stats', { method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({ password: pw }) });
        if (!r.ok) { el.innerHTML = '<div class="l" style="color:#ff6b6b">Error ' + r.status + ' &mdash; check the password above.</div>'; return; }
        el.innerHTML = renderWebStats(await r.json());
      } catch (e) { el.innerHTML = '<div class="l" style="color:#ff6b6b">Failed to load.</div>'; }
    }

    async function loadStats() {
      const msg = document.getElementById('upload-msg');
      if (!pw()) { msg.textContent = 'Enter password first.'; msg.className = 'err'; return; }
      msg.textContent = 'Loading…'; msg.className = '';
      try {
        const r = await fetch('/admin/stats', {
          method: 'POST',
          headers: {'Content-Type': 'application/json'},
          body: JSON.stringify({password: pw()})
        });
        const d = await r.json();
        if (!r.ok) { msg.textContent = d.error || 'Error loading stats.'; msg.className = 'err'; return; }
        msg.textContent = ''; renderStats(d);
      } catch (e) { msg.textContent = 'Network error.'; msg.className = 'err'; }
    }

    async function loadPauseStatus() {
      try {
        const r = await fetch('/service-status');
        const d = await r.json();
        const el = document.getElementById('pause-status');
        if (d.paused) {
          el.textContent = 'Status: PAUSED'; el.style.color = '#e05c5c';
        } else {
          el.textContent = 'Status: ACTIVE'; el.style.color = '#4caf7d';
        }
      } catch (e) {}
    }

    async function togglePause() {
      const msg = document.getElementById('pause-msg');
      if (!pw()) { msg.textContent = 'Enter password first.'; msg.className = 'err'; return; }
      const cur = document.getElementById('pause-status').textContent;
      const newPaused = !cur.includes('PAUSED');
      try {
        const r = await fetch('/admin/pause', {
          method: 'POST',
          headers: {'Content-Type': 'application/json'},
          body: JSON.stringify({password: pw(), paused: newPaused})
        });
        const d = await r.json();
        if (!r.ok) { msg.textContent = d.error || 'Error.'; msg.className = 'err'; return; }
        msg.textContent = d.paused ? 'Service paused.' : 'Service resumed.';
        msg.className = d.paused ? 'err' : 'ok';
        loadPauseStatus();
      } catch (e) { msg.textContent = 'Network error.'; msg.className = 'err'; }
    }

    loadPauseStatus();
    document.getElementById('pw').addEventListener('keydown', function(e) {
      if (e.key === 'Enter') loadStats();
    });

    async function clearHistory() {
      const msg = document.getElementById('upload-msg');
      if (!pw()) { msg.textContent = 'Enter password first.'; msg.className = 'err'; return; }
      if (!confirm('Clear all download history? This cannot be undone.')) return;
      msg.textContent = 'Clearing…'; msg.className = '';
      try {
        const r = await fetch('/admin/clear-history', {
          method: 'POST',
          headers: {'Content-Type': 'application/json'},
          body: JSON.stringify({password: pw()})
        });
        const j = await r.json();
        if (!r.ok) { msg.textContent = j.error || 'Error clearing history.'; msg.className = 'err'; return; }
        msg.textContent = 'History cleared.'; msg.className = 'ok';
        loadStats();
      } catch (e) { msg.textContent = 'Network error.'; msg.className = 'err'; }
    }

    function renderStats(d) {
      document.getElementById('stats-section').style.display = 'block';
      renderLaunch(d.launch);
      renderPageviews(d.pageviews);
      renderBuilds(d.builds, d.trial_builds);
      renderReviews(d.pending_reviews, d.approved_reviews, d.review_aggregate);

    }

    function truncUrl(url) {
      if (!url) return '—';
      try { url = decodeURIComponent(url); } catch(e) {}
      return url.length > 60 ? url.slice(0, 57) + '…' : url;
    }
    function escHtml(s) {
      return String(s||'').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
    }

    function pvCard(label, val, cls, sub) {
      return '<div class="stat-card"><div class="stat-label">' + label + '</div>'
        + '<div class="stat-val ' + cls + '">' + val + '</div>'
        + '<div class="stat-sub">' + (sub || '&nbsp;') + '</div></div>';
    }

    function relTimeTs(ts) {
      if (!ts) return '—';
      var diff = Math.floor(Date.now() / 1000 - ts);
      if (diff < 60)    return diff + 's ago';
      if (diff < 3600)  return Math.floor(diff / 60) + 'm ago';
      if (diff < 86400) return Math.floor(diff / 3600) + 'h ago';
      return Math.floor(diff / 86400) + 'd ago';
    }

    function barList(items) {
      items = items || [];
      var m = 1;
      items.forEach(function (p) { if (p.count > m) m = p.count; });
      return items.length
        ? items.map(function (p) {
            var w = Math.round((p.count / m) * 100);
            return '<div class="bar-row"><div class="bar-head">'
              + '<span class="bp">' + escHtml(p.k) + '</span>'
              + '<span class="bc">' + p.count + '</span></div>'
              + '<div class="bar-track"><div class="bar-fill" style="width:' + w + '%"></div></div></div>';
          }).join('')
        : '<span style="color:#555;font-size:13px">No launches yet</span>';
    }

    function renderLaunch(li) {
      if (!li) return;
      document.getElementById('li-grid').innerHTML =
          pvCard('Active Today', li.dau, 'c-green', 'installs pinged in 24h')
        + pvCard('Launches - 7d', li.l7, 'c-blue', 'app opens, last 7 days')
        + pvCard('Launches - 30d', li.l30, 'c-amber', 'app opens, last 30 days')
        + pvCard('Total Pings', li.total, 'c-pink', 'since tracking restored')
        + (li.uniq30 ? pvCard('Unique WAU', li.uniq7, 'c-blue', 'distinct installs, 7d (id-reporting builds only)')
                     + pvCard('Unique MAU', li.uniq30, 'c-amber', 'distinct installs, 30d (id-reporting builds only)') : '');

      var daily = li.daily || [];
      var dmax = 1;
      daily.forEach(function (d) { if (d.count > dmax) dmax = d.count; });
      document.getElementById('li-chart').innerHTML = daily.map(function (d, i) {
        var h = Math.round((d.count / dmax) * 100);
        var lbl = (i % 5 === 0) ? d.date.slice(5) : '&nbsp;';
        var bar = '<div class="chart-bar" style="height:' + h + '%' + (d.count > 0 ? ';min-height:2px' : '') + '"></div>';
        return '<div class="chart-col" title="' + d.date + ': ' + d.count + ' launches">'
          + bar + '<div class="chart-lbl">' + lbl + '</div></div>';
      }).join('');

      document.getElementById('li-versions').innerHTML = barList(li.by_version);
      document.getElementById('li-os').innerHTML = barList(li.by_os);
      renderDauTrend(li.trend || []);
      renderRetention(li.retention || {installs: 0, weekly: [], curve: []});
    }

    function renderRetention(r) {
      var wEl = document.getElementById('li-ret-weekly');
      var cEl = document.getElementById('li-ret-curve');
      if (!r.installs) {
        var wait = '<span style="color:#555;font-size:13px">Waiting for id-reporting installs &mdash; ships with the next desktop release.</span>';
        wEl.innerHTML = wait; cEl.innerHTML = wait;
        return;
      }
      var weeks = (r.weekly || []).filter(function (w) { return w.new + w.returning > 0; });
      var wmax = 1;
      weeks.forEach(function (w) { if (w.new + w.returning > wmax) wmax = w.new + w.returning; });
      wEl.innerHTML = weeks.length ? weeks.map(function (w) {
        var nw = Math.round((w.new / wmax) * 100), rw = Math.round((w.returning / wmax) * 100);
        return '<div class="bar-row"><div class="bar-head">'
          + '<span class="bp">' + w.week.slice(5) + '</span>'
          + '<span class="bc"><span style="color:#db52a6">' + w.new + ' new</span> &middot; <span style="color:#48c78e">' + w.returning + ' ret</span></span></div>'
          + '<div class="bar-track"><div style="display:flex;height:100%">'
          + '<div style="width:' + nw + '%;background:#db52a6;border-radius:3px 0 0 3px"></div>'
          + '<div style="width:' + rw + '%;background:#48c78e;border-radius:0 3px 3px 0"></div>'
          + '</div></div></div>';
      }).join('') : '<span style="color:#555;font-size:13px">No activity yet</span>';
      cEl.innerHTML = (r.curve || []).length ? r.curve.map(function (p) {
        return '<div class="bar-row"><div class="bar-head">'
          + '<span class="bp">Week ' + p.week + '</span>'
          + '<span class="bc">' + p.pct + '% <span style="color:#666">of ' + p.n + '</span></span></div>'
          + '<div class="bar-track"><div class="bar-fill" style="width:' + Math.round(p.pct) + '%"></div></div></div>';
      }).join('') : '<span style="color:#555;font-size:13px">Needs at least one full week of id data</span>';
    }

    function trendAvg(arr) {
      if (!arr.length) return 0;
      var s = 0;
      arr.forEach(function (d) { s += d.count; });
      return s / arr.length;
    }

    function renderDauTrend(t) {
      var el = document.getElementById('li-trend');
      var sub = document.getElementById('li-trend-sub');
      if (t.length < 2) {
        el.innerHTML = '<span style="color:#555;font-size:13px">Not enough history yet</span>';
        return;
      }
      var max = 1;
      t.forEach(function (d) { if (d.count > max) max = d.count; });
      var W = 640, H = 150, n = t.length;
      function x(i) { return (i / (n - 1)) * W; }
      function y(c) { return H - 6 - (c / max) * (H - 16); }
      var line = t.map(function (d, i) { return x(i).toFixed(1) + ',' + y(d.count).toFixed(1); }).join(' ');
      var avgLine = t.map(function (d, i) {
        var s = 0, k = 0;
        for (var j = Math.max(0, i - 6); j <= i; j++) { s += t[j].count; k++; }
        return x(i).toFixed(1) + ',' + y(s / k).toFixed(1);
      }).join(' ');
      var bandW = W / (n - 1);
      var hovers = t.map(function (d, i) {
        var tip = d.date + ': ' + d.count
          + ' (' + (d.full || 0) + ' full / ' + (d.trial || 0) + ' trial)'
          + (d.partial ? ' - today so far' : '');
        return '<rect x="' + (x(i) - bandW / 2).toFixed(1) + '" y="0" width="' + bandW.toFixed(1)
          + '" height="' + H + '" fill="transparent"><title>' + tip + '</title></rect>';
      }).join('');
      var grid = [0.25, 0.5, 0.75, 1].map(function (f) {
        var gy = y(max * f).toFixed(1);
        return '<line x1="0" y1="' + gy + '" x2="' + W + '" y2="' + gy
          + '" stroke="#2e2c2c" stroke-width="1" vector-effect="non-scaling-stroke"/>';
      }).join('');
      el.innerHTML =
        '<svg viewBox="0 0 ' + W + ' ' + H + '" preserveAspectRatio="none" style="width:100%;height:150px;display:block">'
        + grid
        + '<polyline points="' + line + '" fill="none" stroke="#db52a6" stroke-width="1.5" vector-effect="non-scaling-stroke"/>'
        + '<polyline points="' + avgLine + '" fill="none" stroke="#bf9b3a" stroke-width="1.5" stroke-dasharray="4 3" vector-effect="non-scaling-stroke"/>'
        + hovers
        + '</svg>'
        + '<div style="display:flex;justify-content:space-between;color:#777;font-size:11px;margin-top:4px">'
        + '<span>' + t[0].date + '</span>'
        + '<span><span style="color:#db52a6">&#9644;</span> daily &nbsp;<span style="color:#bf9b3a">&#9644;</span> 7d avg &nbsp;peak ' + max + '</span>'
        + '<span>' + t[n - 1].date + '</span></div>';
      var done = t.filter(function (d) { return !d.partial; });
      var a7 = trendAvg(done.slice(-7)), p7 = trendAvg(done.slice(-14, -7));
      var txt = ' &middot; 7d avg ' + a7.toFixed(1);
      if (p7 > 0) {
        var delta = Math.round(((a7 - p7) / p7) * 100);
        txt += ' (' + (delta >= 0 ? '+' : '') + delta + '% vs prior wk)';
      }
      sub.innerHTML = done.length ? txt : '';
    }

    function renderPageviews(pv) {
      if (!pv) return;
      document.getElementById('pv-grid').innerHTML =
          pvCard('Total Views', pv.total, 'c-pink', 'all time')
        + pvCard('Today', pv.today, 'c-green', '')
        + pvCard('This Week', pv.week, 'c-blue', 'last 7 days')
        + pvCard('This Month', pv.month, 'c-amber', 'last 30 days');

      var daily = pv.daily || [];
      var dmax = 1;
      daily.forEach(function (d) { if (d.count > dmax) dmax = d.count; });
      document.getElementById('pv-chart').innerHTML = daily.map(function (d, i) {
        var h = Math.round((d.count / dmax) * 100);
        var lbl = (i % 5 === 0) ? d.date.slice(5) : '&nbsp;';
        var bar = '<div class="chart-bar" style="height:' + h + '%' + (d.count > 0 ? ';min-height:2px' : '') + '"></div>';
        return '<div class="chart-col" title="' + d.date + ': ' + d.count + ' views">'
          + bar + '<div class="chart-lbl">' + lbl + '</div></div>';
      }).join('');

      var paths = (pv.by_path || []).slice(0, 10);
      var pmax = 1;
      paths.forEach(function (p) { if (p.count > pmax) pmax = p.count; });
      document.getElementById('pv-paths').innerHTML = paths.length
        ? paths.map(function (p) {
            var w = Math.round((p.count / pmax) * 100);
            return '<div class="bar-row"><div class="bar-head">'
              + '<span class="bp">' + escHtml(p.path) + '</span>'
              + '<span class="bc">' + p.count + '</span></div>'
              + '<div class="bar-track"><div class="bar-fill" style="width:' + w + '%"></div></div></div>';
          }).join('')
        : '<span style="color:#555;font-size:13px">No views yet</span>';

      var recent = (pv.recent || []).slice(0, 10);
      document.getElementById('pv-recent').innerHTML = recent.length
        ? recent.map(function (r) {
            return '<tr><td class="time-cell">' + relTimeTs(r.ts) + '</td>'
              + '<td class="url-cell" style="color:#f0eef0">' + escHtml(r.path) + '</td></tr>';
          }).join('')
        : '<tr><td colspan="2" style="color:#555;padding:16px 0">No views yet</td></tr>';
    }

    function fmtBytes(n) {
      if (!n) return '0 B';
      var u = ['B', 'KB', 'MB', 'GB'], i = 0;
      while (n >= 1024 && i < u.length - 1) { n /= 1024; i++; }
      return n.toFixed(i ? 1 : 0) + ' ' + u[i];
    }

    function buildKey(os, edition) {
      return (edition === 'trial' ? 'trial-' : '') + os;
    }

    function renderBuildSet(builds, edition) {
      builds = builds || {};
      ['mac', 'win', 'linux'].forEach(function (os) {
        var k = buildKey(os, edition);
        var cur = document.getElementById('build-cur-' + k);
        var del = document.getElementById('build-del-' + k);
        if (!cur) return;
        var slot = builds[os];
        if (slot) {
          cur.textContent = slot.filename + ' · ' + fmtBytes(slot.size);
          cur.className = 'build-cur ok';
          del.style.display = '';
        } else {
          cur.textContent = 'No build uploaded';
          cur.className = 'build-cur none';
          del.style.display = 'none';
        }
      });
    }

    function renderBuilds(builds, trialBuilds) {
      renderBuildSet(builds, 'full');
      renderBuildSet(trialBuilds, 'trial');
    }

    async function uploadBuild(os, edition) {
      edition = edition || 'full';
      var k = buildKey(os, edition);
      var msg = document.getElementById(edition === 'trial' ? 'build-msg-trial' : 'build-msg');
      var file = document.getElementById('bf-' + k).files[0];
      if (!pw()) { msg.textContent = 'Enter password first.'; msg.className = 'err'; return; }
      if (!file) { msg.textContent = 'Choose a ' + os + ' file first.'; msg.className = 'err'; return; }
      msg.textContent = 'Uploading ' + file.name + '…'; msg.className = '';
      try {
        var fd = new FormData();
        fd.append('password', pw());
        fd.append('os', os);
        fd.append('edition', edition);
        fd.append('build', file);
        var r = await fetch('/admin/builds/upload', { method: 'POST', body: fd });
        var j = await r.json();
        if (!r.ok) { msg.textContent = j.error || 'Upload failed.'; msg.className = 'err'; return; }
        msg.textContent = 'Uploaded ' + j.filename; msg.className = 'ok';
        document.getElementById('bf-' + k).value = '';
        loadStats();
      } catch (e) { msg.textContent = 'Network error.'; msg.className = 'err'; }
    }

    function starStr(n) { n = Math.max(0, Math.min(5, n|0)); return '★'.repeat(n) + '☆'.repeat(5 - n); }

    function renderReviews(pending, approved, agg) {
      pending = pending || []; approved = approved || [];
      var sum = document.getElementById('reviews-summary');
      if (sum) sum.textContent = (agg && agg.count) ? ('— ' + agg.avg + '★ avg · ' + agg.count + ' approved') : '';
      function row(r, approvedView) {
        return '<div class="rev-row">'
          + '<div class="rev-head"><span class="rev-stars">' + starStr(r.rating) + '</span>'
          + '<span class="rev-name">' + escHtml(r.name || 'Anonymous') + '</span>'
          + (r.source ? '<span class="rev-src">' + escHtml(r.source) + '</span>' : '')
          + '<span class="rev-time">' + relTimeTs(r.created_at) + '</span></div>'
          + (r.body ? '<div class="rev-body">' + escHtml(r.body) + '</div>' : '')
          + '<div class="rev-actions">'
          + (approvedView ? '' : '<button class="rev-btn ok" onclick="approveReview(' + r.id + ')">Approve</button>')
          + '<button class="rev-btn no" onclick="denyReview(' + r.id + ')">' + (approvedView ? 'Hide' : 'Deny') + '</button>'
          + '</div></div>';
      }
      document.getElementById('reviews-pending').innerHTML =
        pending.length ? pending.map(function(r){ return row(r, false); }).join('')
                       : '<div style="color:#555;padding:12px 0">No pending reviews.</div>';
      document.getElementById('reviews-approved').innerHTML =
        approved.length ? approved.map(function(r){ return row(r, true); }).join('')
                        : '<div style="color:#555;padding:12px 0">No approved reviews yet.</div>';
    }

    async function approveReview(id) { return _reviewAction(id, 'approve'); }
    async function denyReview(id) { return _reviewAction(id, 'deny'); }
    async function _reviewAction(id, action) {
      var msg = document.getElementById('review-msg');
      if (!pw()) { msg.textContent = 'Enter password first.'; msg.className = 'err'; return; }
      msg.textContent = 'Working…'; msg.className = '';
      try {
        var r = await fetch('/admin/review/' + id + '/' + action, {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ password: pw() })
        });
        var j = await r.json();
        if (!r.ok) { msg.textContent = j.error || 'Action failed.'; msg.className = 'err'; return; }
        msg.textContent = (action === 'approve' ? 'Approved — now live on the site.' : 'Hidden.'); msg.className = 'ok';
        loadStats();
      } catch (e) { msg.textContent = 'Network error.'; msg.className = 'err'; }
    }

    async function deleteBuild(os, edition) {
      edition = edition || 'full';
      var msg = document.getElementById(edition === 'trial' ? 'build-msg-trial' : 'build-msg');
      if (!pw()) { msg.textContent = 'Enter password first.'; msg.className = 'err'; return; }
      if (!confirm('Remove the ' + os + ' ' + edition + ' build?')) return;
      msg.textContent = 'Removing…'; msg.className = '';
      try {
        var r = await fetch('/admin/builds/delete', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ password: pw(), os: os, edition: edition })
        });
        var j = await r.json();
        if (!r.ok) { msg.textContent = j.error || 'Delete failed.'; msg.className = 'err'; return; }
        msg.textContent = 'Removed ' + os + ' ' + edition + ' build.'; msg.className = 'ok';
        loadStats();
      } catch (e) { msg.textContent = 'Network error.'; msg.className = 'err'; }
    }
  </script>
</body>
</html>
"""

HTML = r"""
<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="theme-color" content="#1a1818">
  <meta name="apple-mobile-web-app-capable" content="yes">
  <meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
  <meta name="apple-mobile-web-app-title" content="+downloads">
  <meta name="description" content="Download any audio or video from YouTube, Spotify, Apple Music, SoundCloud and more. Use it online or get the desktop app for unlimited downloads — $3.99 one-time, free updates forever. macOS, Windows and Linux.">
  <link rel="manifest" href="/static/manifest.json">
  <title>+downloads — YouTube, Spotify &amp; Apple Music Downloader for Mac &amp; PC</title>
  <link rel="icon" type="image/svg+xml" href="/static/favicon.svg">
  <link rel="icon" type="image/png" sizes="64x64" href="/static/favicon.png">
  <link rel="apple-touch-icon" href="/static/icon-192.png">
  <link rel="canonical" href="https://digitaldownloads.space/">
  <meta name="robots" content="index, follow, max-image-preview:large">
  <meta name="author" content="+downloads">
  <!-- Open Graph -->
  <meta property="og:type" content="website">
  <meta property="og:site_name" content="+downloads">
  <meta property="og:title" content="+downloads — YouTube, Spotify &amp; Apple Music Downloader for Mac &amp; PC">
  <meta property="og:description" content="Download any audio or video from YouTube, Spotify, Apple Music, SoundCloud and 1000+ more sites. Online tool or a $3.99 one-time desktop app — free updates forever, macOS, Windows and Linux.">
  <meta property="og:url" content="https://digitaldownloads.space/">
  <meta property="og:image" content="https://digitaldownloads.space/static/og-image.png">
  <meta property="og:image:width" content="1200">
  <meta property="og:image:height" content="630">
  <meta property="og:image:alt" content="digital +downloads — save anything you can stream">
  <!-- Twitter Card -->
  <meta name="twitter:card" content="summary_large_image">
  <meta name="twitter:title" content="+downloads — YouTube, Spotify &amp; Apple Music Downloader for Mac &amp; PC">
  <meta name="twitter:description" content="Download audio or video from YouTube, Spotify, Apple Music, SoundCloud and 1000+ more. $3.99 one-time desktop app, free updates forever.">
  <meta name="twitter:image" content="https://digitaldownloads.space/static/og-image.png">
  <script type="application/ld+json">
  {
    "@context": "https://schema.org",
    "@graph": [
      {
        "@type": "WebSite",
        "@id": "https://digitaldownloads.space/#website",
        "url": "https://digitaldownloads.space/",
        "name": "+downloads",
        "description": "Download any audio or video from YouTube, Spotify, Apple Music, SoundCloud and 1000+ more sites.",
        "publisher": { "@id": "https://digitaldownloads.space/#org" }
      },
      {
        "@type": "Organization",
        "@id": "https://digitaldownloads.space/#org",
        "name": "+downloads",
        "url": "https://digitaldownloads.space/",
        "logo": "https://digitaldownloads.space/static/icon-512.png"
      },
      {
        "@type": "SoftwareApplication",
        "name": "+downloads for Desktop",
        "operatingSystem": "macOS, Windows, Linux",
        "applicationCategory": "MultimediaApplication",
        "description": "A media downloader for YouTube, Spotify, Apple Music, SoundCloud and 1000+ more sites. Runs locally — files never pass through a server. One-time purchase, free updates forever.",
        "url": "https://digitaldownloads.space/",
        "downloadUrl": "https://digitaldownloads.space/desktop/buy",
        "softwareVersion": "latest",
        "screenshot": "https://digitaldownloads.space/static/og-image.png",
        "offers": {
          "@type": "Offer",
          "price": "3.99",
          "priceCurrency": "USD",
          "url": "https://digitaldownloads.space/desktop/buy",
          "availability": "https://schema.org/InStock"
        }{% if review_count %},
        "aggregateRating": {
          "@type": "AggregateRating",
          "ratingValue": "{{ avg_rating }}",
          "reviewCount": "{{ review_count }}",
          "bestRating": "5",
          "worstRating": "1"
        }{% endif %}
      },
      {
        "@type": "FAQPage",
        "mainEntity": [
          {
            "@type": "Question",
            "name": "What's the difference between the online tool and the desktop app?",
            "acceptedAnswer": { "@type": "Answer", "text": "The online tool is metered — each token gives you a few downloads, billed instantly. The desktop app is unlimited: one $3.99 purchase, every download you want, forever. Plus it runs locally, so files never pass through our server." }
          },
          {
            "@type": "Question",
            "name": "Are updates really free forever?",
            "acceptedAnswer": { "@type": "Answer", "text": "Yes. You buy once and every future version is included — new site support, new formats, new UI. No subscriptions, no upgrade fees." }
          },
          {
            "@type": "Question",
            "name": "What happens after I buy the desktop app?",
            "acceptedAnswer": { "@type": "Answer", "text": "The moment payment confirms, the installer for your operating system (macOS, Windows or Linux) starts downloading directly from digitaldownloads.space. No email link, no waiting room." }
          },
          {
            "@type": "Question",
            "name": "Which sites are supported?",
            "acceptedAnswer": { "@type": "Answer", "text": "YouTube, Spotify, Apple Music, SoundCloud, Vimeo, Twitter/X, Facebook, TikTok, Twitch, Bandcamp, Mixcloud, Dailymotion, plus ~1000 others. If a site streams audio or video, there's a good chance we support it." }
          },
          {
            "@type": "Question",
            "name": "Is the audio lossless?",
            "acceptedAnswer": { "@type": "Answer", "text": "Only where the source actually has lossless audio. Bandcamp gives real FLAC when the release offers it. Spotify and Apple Music don't let anyone download their files, so +downloads finds each track on YouTube and saves the best audio there (high-quality AAC/Opus, or MP3 if you choose). We never convert lossy audio into a FLAC file and call it lossless. Dolby Atmos and other DRM-protected formats aren't supported." }
          },
          {
            "@type": "Question",
            "name": "Is it legal?",
            "acceptedAnswer": { "@type": "Answer", "text": "+downloads is a tool — what you do with it is on you. We expect downloads only for content you own, content licensed under permissive terms, or content where the source platform permits download." }
          },
          {
            "@type": "Question",
            "name": "Do you collect my data?",
            "acceptedAnswer": { "@type": "Answer", "text": "No third-party analytics, no tracking SDKs. The desktop app runs entirely on your machine — we never see your URLs, files, or activity." }
          }
        ]
      }
    ]
  }
  </script>
  <script async src="https://pagead2.googlesyndication.com/pagead/js/adsbygoogle.js?client=ca-pub-4379748602104921"
     crossorigin="anonymous"></script>
  <style>
    *, *::before, *::after { box-sizing: border-box; margin: 0; padding: 0; }
    html { scroll-behavior: smooth; }
    body {
      font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
      background: #1a1818;
      color: #f0eef0;
      min-height: 100vh;
      overflow-x: hidden;
    }
    a { color: inherit; }

    /* ── HEADER ───────────────────────────────────────────── */
    .header {
      background: rgba(26,24,24,0.85);
      backdrop-filter: blur(12px);
      -webkit-backdrop-filter: blur(12px);
      border-bottom: 1px solid #2e2c2c;
      padding: 0 32px;
      height: 64px;
      display: flex; align-items: center; gap: 14px;
      position: sticky; top: 0; z-index: 50;
    }
    .logo { font-size: 24px; font-weight: 800; color: #db52a6; letter-spacing: -0.5px; text-decoration: none; white-space: nowrap; }
    .logo .lo-prefix { color: #f0eef0; font-weight: 700; margin-right: 4px; }
    .nav { margin-left: auto; display: flex; align-items: center; gap: 10px; }
    .nav a, .nav .nav-link {
      font-size: 13px; font-weight: 600; color: #888; text-decoration: none;
      padding: 8px 12px; border-radius: 8px; transition: color 0.15s, background 0.15s;
      cursor: pointer; background: transparent; border: none;
    }
    .nav a:hover, .nav .nav-link:hover { color: #f0eef0; background: #242222; }
    .nav .pill {
      color: #1a1818; background: #bf9b3a; font-weight: 700;
      padding: 8px 14px;
    }
    .nav .pill:hover { background: #d4ad42; color: #1a1818; }
    .nav .buy-pill {
      color: #fff; background: #db52a6; font-weight: 700;
      padding: 8px 14px;
    }
    .nav .buy-pill:hover { background: #c9479a; color: #fff; }

    /* ── HERO ─────────────────────────────────────────────── */
    .hero {
      position: relative;
      padding: 56px 20px 48px;
      text-align: center;
      overflow: hidden;
    }
    .hero::before {
      content: ''; position: absolute; inset: 0;
      background:
        radial-gradient(circle at 25% 15%, rgba(219,82,166,0.18), transparent 45%),
        radial-gradient(circle at 80% 35%, rgba(155,58,219,0.14), transparent 50%),
        radial-gradient(circle at 50% 90%, rgba(191,155,58,0.10), transparent 55%);
      pointer-events: none;
      z-index: 0;
    }
    .hero-inner { position: relative; z-index: 1; max-width: 720px; margin: 0 auto; }
    .hero-eyebrow {
      display: inline-block; font-size: 12px; font-weight: 700;
      color: #db52a6; letter-spacing: 0.12em; text-transform: uppercase;
      background: rgba(219,82,166,0.10); border: 1px solid rgba(219,82,166,0.25);
      padding: 5px 12px; border-radius: 999px; margin-bottom: 18px;
    }
    .hero-title {
      font-size: clamp(34px, 5.2vw, 52px);
      font-weight: 800; letter-spacing: -1.2px; line-height: 1.05;
      color: #f0eef0; margin-bottom: 14px;
    }
    .hero-title .grad {
      background: linear-gradient(95deg, #db52a6 0%, #c44e9a 40%, #bf9b3a 100%);
      -webkit-background-clip: text; background-clip: text;
      color: transparent;
    }
    .hero-sub {
      font-size: clamp(15px, 1.8vw, 17px); color: #aaa6aa;
      line-height: 1.55; margin: 0 auto 28px; max-width: 520px;
    }

    /* ── DOWNLOADER (in hero) ─────────────────────────────── */
    .downloader {
      max-width: 640px; margin: 0 auto;
      background: #242222; border: 1px solid #2e2c2c;
      border-radius: 18px; padding: 22px;
      box-shadow: 0 18px 48px rgba(0,0,0,0.45), 0 0 0 1px rgba(219,82,166,0.05);
      text-align: left;
    }
    .url-row { display: flex; gap: 10px; }
    input[type=text] {
      background: #1a1818; border: 1.5px solid #353333; color: #f0eef0;
      padding: 14px 16px; border-radius: 11px; font-size: 15px;
      flex: 1; min-width: 0; outline: none;
      transition: border-color 0.2s, box-shadow 0.2s;
    }
    input[type=text]:focus { border-color: #db52a6; box-shadow: 0 0 0 3px rgba(219,82,166,0.12); }
    input::placeholder { color: #555; }
    .btn-primary {
      background: #db52a6; color: #fff; border: none;
      padding: 14px 24px; border-radius: 11px; font-size: 15px; font-weight: 700;
      cursor: pointer; white-space: nowrap; flex-shrink: 0;
      transition: background 0.15s, transform 0.1s, box-shadow 0.15s;
      display: inline-flex; align-items: center; gap: 8px;
    }
    .btn-primary:hover { background: #c9479a; box-shadow: 0 6px 18px rgba(219,82,166,0.32); }
    .btn-primary:active { transform: scale(0.97); }
    .btn-primary:disabled { opacity: 0.55; cursor: default; transform: none; box-shadow: none; }
    .btn-token {
      background: #2a2828; color: #f0eef0; border: 1.5px solid #353333;
    }
    .btn-token:hover { background: #2e2c2c; border-color: #db52a6; color: #db52a6; box-shadow: none; }
    .btn-cancel {
      background: transparent; color: #666; border: 1px solid #353333;
      padding: 5px 14px; border-radius: 8px; font-size: 13px; cursor: pointer;
      transition: color 0.15s, border-color 0.15s;
    }
    .btn-cancel:hover { color: #ff6b6b; border-color: #ff6b6b; }
    .type-row { display: flex; gap: 10px; margin-top: 12px; }
    select {
      background: #1a1818; border: 1.5px solid #353333; color: #f0eef0;
      padding: 12px 36px 12px 14px; border-radius: 10px; font-size: 14px;
      flex: 1; min-width: 0; outline: none; cursor: pointer;
      appearance: none; -webkit-appearance: none;
      background-image: url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='12' height='7' viewBox='0 0 12 7'%3E%3Cpath d='M1 1l5 5 5-5' stroke='%23666' stroke-width='1.5' fill='none' stroke-linecap='round' stroke-linejoin='round'/%3E%3C/svg%3E");
      background-repeat: no-repeat; background-position: right 13px center;
      transition: border-color 0.2s;
    }
    select:focus { border-color: #db52a6; }
    #scOptions { display: none; margin-top: 12px; gap: 14px; align-items: center; flex-wrap: wrap; }
    #scOptions label { font-size: 13px; color: #888; display: flex; align-items: center; gap: 7px; cursor: pointer; }
    #scOptions select { padding: 8px 32px 8px 12px; font-size: 13px; flex: none; width: auto; }
    .note-pill {
      display: none; margin-top: 10px;
      background: rgba(191,155,58,0.07); border: 1px solid rgba(191,155,58,0.18);
      border-radius: 8px; padding: 9px 14px; font-size: 13px; color: #bf9b3a; line-height: 1.5;
    }

    /* ── Token entry (collapsible) ─────────────────────────── */
    .token-area { margin-top: 12px; }
    #token-input-row {
      display: none; gap: 8px; align-items: center; margin-top: 4px;
      animation: tokenSlide 0.25s ease-out;
    }
    #token-input-row.open { display: flex; }
    @keyframes tokenSlide {
      from { opacity: 0; transform: translateY(-4px); }
      to   { opacity: 1; transform: translateY(0); }
    }
    #token-field {
      flex: 1; background: #1a1818; border: 1.5px solid #2e2c2c;
      border-radius: 10px; padding: 11px 14px; font-size: 13px;
      font-family: 'SF Mono', monospace; color: #f0eef0; outline: none;
      transition: border-color 0.15s;
    }
    #token-field:focus { border-color: #db52a6; }
    #token-submit-btn {
      background: #db52a6; color: #fff; border: none;
      border-radius: 10px; padding: 11px 18px; font-size: 13px; font-weight: 700;
      cursor: pointer; white-space: nowrap; transition: background 0.15s;
    }
    #token-submit-btn:hover { background: #c9479a; }
    #token-submit-btn:disabled { opacity: 0.55; cursor: default; }
    #token-error { display: none; font-size: 12px; color: #ff6b6b; margin-top: 8px; }
    #token-unlocked {
      display: none; align-items: center; gap: 10px;
      background: rgba(72,199,142,0.07); border: 1px solid rgba(72,199,142,0.22);
      border-radius: 10px; padding: 9px 14px; margin-top: 4px;
    }
    #token-unlocked span.lab {
      font-size: 13px; color: #48c78e; font-weight: 600;
    }
    #token-unlocked span#token-remaining { font-size: 12px; color: #888; }
    #token-unlocked button {
      margin-left: auto; background: transparent; border: none; color: #666;
      font-size: 11px; cursor: pointer; padding: 4px 8px; border-radius: 6px;
    }
    #token-unlocked button:hover { color: #e05c5c; }

    /* ── Status / progress (collapsible) ───────────────────── */
    .status-block { display: none; margin-top: 18px; padding-top: 18px; border-top: 1px solid #2a2828; }
    .status-block.active { display: block; }
    .status-row { display: flex; align-items: center; gap: 10px; margin-bottom: 14px; }
    #statusPill {
      padding: 5px 14px; border-radius: 999px;
      font-size: 11px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.7px;
      background: #252323; color: #555; transition: background 0.2s, color 0.2s;
    }
    #queuePos { font-size: 13px; color: #bf9b3a; }
    #progressWrap { display: none; margin-bottom: 14px; }
    #progressTrack {
      background: #1a1818; border-radius: 10px; height: 22px; overflow: hidden;
      position: relative; border: 1px solid #242222;
    }
    #progressBar {
      height: 100%; width: 0%; border-radius: 10px;
      background: linear-gradient(90deg, #db52a6, #c44e9a, #bf9b3a);
      background-size: 200% 100%;
      animation: shimmer 2s linear infinite;
      transition: width 0.4s ease;
      box-shadow: 0 0 12px rgba(219,82,166,0.3);
    }
    @keyframes shimmer { 0%{background-position:200% 0} 100%{background-position:-200% 0} }
    #progressBar.indeterminate {
      width: 30%; background: linear-gradient(90deg, transparent, #db52a6, transparent);
      background-size: 200% 100%;
      animation: barslide 1.5s infinite ease-in-out;
      box-shadow: 0 0 12px rgba(219,82,166,0.3);
    }
    @keyframes barslide { 0%{transform:translateX(-200%)} 100%{transform:translateX(500%)} }
    #progressLabel {
      position: absolute; inset: 0; display: flex; align-items: center; justify-content: center;
      font-size: 11px; font-weight: 600; color: #f0eef0; text-shadow: 0 1px 3px rgba(0,0,0,0.5);
      pointer-events: none; z-index: 1;
    }
    #progressText { font-size: 12px; color: #777; margin-top: 8px; display: block; }
    .phase-label { font-size: 14px; font-weight: 600; color: #f0eef0; margin: 6px 0 2px; }
    .phase-note { font-size: 12px; color: #9a8f9a; margin-bottom: 8px; }
    .phase-note.err { color: #ff8f8f; }
    pre#log {
      background: #141212; border: 1px solid #242222; border-radius: 10px;
      color: #776f77; padding: 10px 14px;
      font-size: 11px; font-family: 'SF Mono', 'Fira Code', monospace;
      max-height: 120px; overflow-y: auto;
      white-space: pre-wrap; word-break: break-all; line-height: 1.55; margin: 0;
      display: none;
    }
    pre#log.visible { display: block; }
    #meta { font-size: 13px; color: #777; margin-top: 10px; }
    #meta a { color: #db52a6; text-decoration: none; }
    #meta a:hover { text-decoration: underline; }

    /* ── Interactive demo: full app screen, mini (canned) ─── */
    .demo { max-width: 940px; margin: 0 auto 40px; }
    .demo-eyebrow { display: block; text-align: center; font-size: 12px; font-weight: 700; color: #bf9b3a; letter-spacing: 0.14em; text-transform: uppercase; margin-bottom: 16px; }
    .demo-window { border-radius: 14px; overflow: hidden; border: 1px solid #2e2c2c; box-shadow: 0 30px 70px rgba(0,0,0,0.55); background: #151313; }
    .demo-titlebar { display: flex; align-items: center; gap: 8px; padding: 10px 13px; background: #211f1f; border-bottom: 1px solid #2e2c2c; }
    .demo-dot { width: 11px; height: 11px; border-radius: 50%; }
    .demo-dot.r { background: #ff5f57; } .demo-dot.y { background: #febc2e; } .demo-dot.g { background: #28c840; }
    .demo-titletext { flex: 1; text-align: center; font-size: 11px; font-weight: 600; color: #8a828a; margin-right: 33px; }
    .demo-app { padding: 14px; background: #161414; }
    .demo-apphead { display: flex; align-items: center; gap: 8px; margin-bottom: 12px; flex-wrap: wrap; }
    .demo-applogo { font-size: 17px; font-weight: 800; color: #db52a6; letter-spacing: -0.4px; }
    .demo-appbadge { font-size: 9px; color: #777; }
    .demo-appspacer { flex: 1; }
    .demo-hlink { font-size: 10px; color: #5a555a; }
    .demo-hlink.gold { color: #bf9b3a; }
    .demo-pill { font-size: 10px; font-weight: 700; color: #fff; padding: 4px 9px; border-radius: 7px; }
    .demo-pill.sub { background: linear-gradient(135deg, #db52a6, #bf9b3a); }
    .demo-pill.pay { background: linear-gradient(135deg, #f5a623, #f0782a); }
    .demo-body { display: grid; grid-template-columns: minmax(0, 33%) minmax(0, 1fr); gap: 11px; }
    .demo-col { display: flex; flex-direction: column; gap: 11px; min-width: 0; }
    .demo-panel { background: #1c1a1a; border: 1px solid #2a2828; border-radius: 11px; padding: 12px; }
    .demo-plabel { font-size: 9px; font-weight: 700; letter-spacing: 0.1em; text-transform: uppercase; color: #bf9b3a; margin-bottom: 8px; }
    .demo-approw { display: flex; gap: 7px; }
    .demo-appurl { flex: 1; min-width: 0; background: #141212; border: 1px solid #2e2c2c; border-radius: 8px; padding: 9px 11px; font-size: 11px; color: #cbb8c6; outline: none; cursor: default; }
    .demo-appdl { background: #db52a6; color: #fff; border: none; border-radius: 8px; padding: 0 14px; font-size: 11px; font-weight: 700; cursor: pointer; white-space: nowrap; transition: background 0.15s; }
    .demo-appdl:hover { background: #c9479a; } .demo-appdl:disabled { opacity: 0.55; cursor: default; }
    .demo-selrow { display: flex; gap: 7px; margin-top: 8px; }
    .demo-sel { flex: 1; min-width: 0; background: #141212; border: 1px solid #2e2c2c; color: #cbb8c6; padding: 7px 10px; border-radius: 8px; font-size: 10px; outline: none; cursor: pointer; }
    .demo-empty { font-size: 10px; color: #5a555a; }
    .demo-job { display: none; margin-top: 8px; background: #211f1f; border: 1px solid #2e2c2c; border-radius: 9px; padding: 10px; }
    .demo-job.show { display: block; }
    .demo-job-top { display: flex; align-items: center; gap: 8px; }
    .demo-job-ico { color: #db52a6; flex-shrink: 0; display: flex; }
    .demo-job-name { font-size: 11px; font-weight: 600; color: #f0eef0; flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    .demo-job-pct { font-size: 10px; color: #bf9b3a; }
    .demo-job-track { margin-top: 8px; height: 7px; background: #141212; border-radius: 5px; overflow: hidden; }
    .demo-job-bar { height: 100%; width: 0%; border-radius: 5px; background: linear-gradient(90deg, #db52a6, #bf9b3a); transition: width 0.3s ease; }
    .demo-job-phase { font-size: 10px; color: #8a828a; margin-top: 6px; }
    .demo-job-check { display: none; color: #48c78e; font-weight: 800; }
    .demo-job.done .demo-job-phase { color: #48c78e; } .demo-job.done .demo-job-track { display: none; } .demo-job.done .demo-job-check { display: inline; } .demo-job.done .demo-job-pct { display: none; }
    .demo-mp-top { display: flex; align-items: center; gap: 9px; }
    .demo-mp-art { width: 30px; height: 30px; border-radius: 6px; background: linear-gradient(135deg, #3a2a34, #2e2c2c); display: flex; align-items: center; justify-content: center; color: #db52a6; flex-shrink: 0; }
    .demo-mp-t { font-size: 11px; font-weight: 600; color: #cbb8c6; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    .demo-mp-s { font-size: 10px; color: #5a555a; }
    .demo-mp-seek { margin: 10px 0; height: 4px; background: #141212; border-radius: 3px; position: relative; }
    .demo-mp-knob { position: absolute; left: 0; top: 50%; transform: translate(-2px,-50%); width: 9px; height: 9px; border-radius: 50%; background: #db52a6; transition: left 0.3s ease; }
    .demo-mp-ctrls { display: flex; align-items: center; justify-content: center; gap: 13px; color: #7a727a; }
    .demo-mp-play { width: 28px; height: 28px; border-radius: 50%; background: #db52a6; color: #fff; display: flex; align-items: center; justify-content: center; }
    .demo-burn { display: flex; align-items: center; gap: 9px; }
    .demo-burn-disc { width: 26px; height: 26px; border-radius: 50%; background: conic-gradient(from 0deg, #db52a6, #bf9b3a, #9b3adb, #db52a6); flex-shrink: 0; }
    .demo-burn-t { font-size: 12px; font-weight: 700; color: #f0eef0; }
    .demo-burn-s { font-size: 10px; color: #e0685e; }
    .demo-video { background: #0a0808; border-radius: 9px; aspect-ratio: 16 / 9; display: flex; align-items: center; justify-content: center; }
    .demo-video-play { width: 46px; height: 46px; border-radius: 50%; background: rgba(255,255,255,0.9); display: flex; align-items: center; justify-content: center; }
    .demo-vq { display: flex; justify-content: space-between; font-size: 9px; color: #5a555a; margin-top: 8px; }
    .demo-libtabs { display: flex; align-items: center; gap: 6px; margin-bottom: 9px; }
    .demo-tab { font-size: 11px; font-weight: 600; color: #7a727a; padding: 5px 11px; border-radius: 7px; }
    .demo-tab.on { background: #db52a6; color: #fff; }
    .demo-libspacer { flex: 1; }
    .demo-sortbtn { font-size: 10px; color: #888; border: 1px solid #2e2c2c; border-radius: 7px; padding: 5px 9px; }
    .demo-search { width: 100%; box-sizing: border-box; background: #141212; border: 1px solid #2e2c2c; border-radius: 8px; padding: 9px 12px; font-size: 11px; color: #7a727a; margin-bottom: 6px; }
    .demo-alb { display: flex; align-items: center; gap: 10px; padding: 8px 0; border-top: 1px solid #221f1f; }
    .demo-alb-art { width: 38px; height: 38px; border-radius: 6px; flex-shrink: 0; }
    .demo-alb-meta { flex: 1; min-width: 0; }
    .demo-alb-t { font-size: 12px; font-weight: 600; color: #f0eef0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    .demo-alb-s { font-size: 10px; color: #6a656a; }
    .demo-alb-s .src { color: #9b3adb; }
    .demo-alb-btns { display: flex; gap: 5px; flex-shrink: 0; }
    .demo-alb-btn { font-size: 9px; color: #8a828a; border: 1px solid #2e2c2c; border-radius: 6px; padding: 4px 7px; white-space: nowrap; }
    @media (max-width: 720px) { .demo-body { grid-template-columns: 1fr; } .demo-alb-btns { display: none; } }
    .demo-cta-wrap { text-align: center; margin-top: 18px; }
    .demo-cta-copy { font-size: 13px; color: #aaa; margin: 0 0 12px; line-height: 1.5; }
    .demo-ctas { display: flex; flex-direction: column; align-items: center; gap: 10px; }
    .demo-cta-alt { font-size: 13px; color: #bf9b3a; text-decoration: none; }
    .demo-cta-alt:hover { text-decoration: underline; }
    .demo-foot { font-size: 11px; color: #666; text-align: center; margin: 12px 0 0; }
    .demo-window { position: relative; }
    .demo-tourbar { text-align: center; margin-bottom: 16px; }
    .demo-tourbtn { display: inline-flex; align-items: center; gap: 7px; padding: 8px 16px; background: #211f1f; border: 1px solid #2e2c2c; border-radius: 999px; color: #f0eef0; font-size: 12px; font-weight: 600; cursor: pointer; transition: border-color 0.15s, color 0.15s; }
    .demo-tourbtn:hover { border-color: #db52a6; color: #db52a6; }
    .demo-tourbtn .tb-ico { color: #db52a6; font-size: 10px; }
    .demo-tour-on .demo-panel { transition: opacity 0.25s, box-shadow 0.25s; }
    .demo-tour-on .demo-panel:not(.tour-spot) { opacity: 0.3; }
    .demo-panel.tour-spot { position: relative; opacity: 1 !important; box-shadow: 0 0 0 2px #db52a6, 0 0 0 6px rgba(219,82,166,0.18), 0 14px 40px rgba(0,0,0,0.5); z-index: 3; }
    .demo-tourcap { position: absolute; left: 14px; right: 14px; bottom: 14px; z-index: 5; display: none; background: #241f23; border: 1px solid #db52a6; border-radius: 12px; padding: 14px 16px; box-shadow: 0 16px 44px rgba(0,0,0,0.6); }
    .demo-tourcap.show { display: block; }
    .demo-tourcap-step { font-size: 10px; font-weight: 700; letter-spacing: 0.1em; text-transform: uppercase; color: #bf9b3a; margin-bottom: 5px; }
    .demo-tourcap-title { font-size: 14px; font-weight: 700; color: #f0eef0; margin-bottom: 4px; }
    .demo-tourcap-body { font-size: 12px; color: #c8c0c8; line-height: 1.5; }
    .demo-tourcap-nav { display: flex; align-items: center; gap: 10px; margin-top: 12px; }
    .demo-tourcap-dots { display: flex; gap: 5px; flex: 1; }
    .demo-tourcap-dot { width: 6px; height: 6px; border-radius: 50%; background: #4a444a; }
    .demo-tourcap-dot.on { background: #db52a6; }
    .demo-tourcap-skip { background: transparent; border: none; color: #8a828a; font-size: 12px; cursor: pointer; }
    .demo-tourcap-next { background: #db52a6; color: #fff; border: none; border-radius: 8px; padding: 7px 16px; font-size: 12px; font-weight: 700; cursor: pointer; }
    .demo-tourcap-next:hover { background: #c9479a; }
    .demo-overlay { position: absolute; inset: 0; z-index: 8; display: flex; align-items: center; justify-content: center; padding: 24px; text-align: center; background: rgba(16,13,13,0.84); backdrop-filter: blur(2px); -webkit-backdrop-filter: blur(2px); }
    .demo-overlay.hide { display: none; }
    .ov-inner { max-width: 360px; }
    .ov-play { width: 60px; height: 60px; border-radius: 50%; border: none; background: #db52a6; color: #fff; display: inline-flex; align-items: center; justify-content: center; cursor: pointer; box-shadow: 0 10px 30px rgba(219,82,166,0.5); transition: transform 0.15s; margin-bottom: 16px; padding-left: 3px; }
    .ov-play:hover { transform: scale(1.06); }
    .ov-h { font-size: 20px; font-weight: 800; color: #f0eef0; margin-bottom: 6px; }
    .ov-p { font-size: 13px; color: #c8c0c8; line-height: 1.55; margin-bottom: 18px; }
    .ov-cta { background: #db52a6; color: #fff; border: none; border-radius: 10px; padding: 12px 26px; font-size: 14px; font-weight: 700; cursor: pointer; transition: background 0.15s; }
    .ov-cta:hover { background: #c9479a; }
    .ov-dismiss { display: block; margin: 14px auto 0; background: transparent; border: none; color: #9a8f9a; font-size: 12px; cursor: pointer; }
    .ov-dismiss:hover { color: #cbb8c6; }
    .ov-alt { display: block; margin-top: 12px; color: #bf9b3a; font-size: 13px; text-decoration: none; }
    .ov-alt:hover { text-decoration: underline; }

    /* Paused banner */
    .paused-banner {
      display: none; background: #2a1a1a; border: 1.5px solid #e05c5c;
      border-radius: 14px; padding: 18px 22px; margin-bottom: 14px; text-align: center;
    }
    .paused-banner h2 { font-size: 16px; font-weight: 800; color: #e05c5c; margin-bottom: 6px; }
    .paused-banner p { font-size: 13px; color: #aaa; margin-bottom: 14px; line-height: 1.5; }
    .btn-get-app {
      display: inline-block; background: #db52a6; color: #fff;
      padding: 11px 24px; border-radius: 10px; font-size: 14px; font-weight: 700;
      text-decoration: none; transition: background 0.15s;
    }
    .btn-get-app:hover { background: #c9479a; }

    /* ── Token purchase cards (under URL box) ──────────────── */
    .token-buy-wrap { max-width: 640px; margin: 22px auto 0; }
    .token-buy-label {
      text-align: center; font-size: 12px; font-weight: 700;
      color: #555; letter-spacing: 0.12em; text-transform: uppercase; margin-bottom: 12px;
    }
    .token-buy-grid {
      display: grid; grid-template-columns: 1fr 1fr; gap: 12px;
    }
    .token-buy {
      display: flex; flex-direction: column; align-items: flex-start;
      background: #242222; border: 1.5px solid #2e2c2c; border-radius: 14px;
      padding: 18px 22px; text-decoration: none; color: #f0eef0;
      transition: transform 0.15s, border-color 0.15s, box-shadow 0.15s;
      position: relative;
    }
    .token-buy:hover {
      transform: translateY(-2px); border-color: #db52a6;
      box-shadow: 0 10px 28px rgba(219,82,166,0.18);
    }
    .token-buy.alt:hover { border-color: #9b3adb; box-shadow: 0 10px 28px rgba(155,58,219,0.20); }
    .token-buy .tag {
      position: absolute; top: 10px; right: 10px;
      font-size: 10px; font-weight: 700; letter-spacing: 0.06em;
      color: #1a1818; background: #bf9b3a; padding: 3px 9px; border-radius: 999px;
    }
    .token-buy .price {
      font-size: 28px; font-weight: 800; letter-spacing: -0.5px;
      color: #db52a6; line-height: 1; margin-bottom: 4px;
    }
    .token-buy.alt .price { color: #9b3adb; }
    .token-buy .qty { font-size: 14px; font-weight: 700; color: #f0eef0; }
    .token-buy .sub { font-size: 12px; color: #888; margin-top: 6px; line-height: 1.4; }
    .token-buy .arrow {
      align-self: flex-end; margin-top: 10px; font-size: 13px; font-weight: 700;
      color: #db52a6; display: inline-flex; align-items: center; gap: 4px;
    }
    .token-buy.alt .arrow { color: #9b3adb; }
    /* Offline state: visually grayed but still clickable so the click opens
       an explainer modal (online-tool-offline-modal). Don't use pointer-events:none —
       we want the click. */
    .token-buy.offline {
      filter: grayscale(1); opacity: 0.5;
      border-color: #2a2828; background: #1e1c1e;
      position: relative;
    }
    .token-buy.offline:hover {
      transform: none; box-shadow: none; border-color: #2a2828;
      filter: grayscale(0.85); opacity: 0.7;
    }
    .token-buy.offline .arrow, .token-buy.offline .price { color: #888; }
    .token-buy.offline .offline-pill {
      position: absolute; top: 10px; right: 10px;
      background: rgba(255,107,107,0.15); color: #ff6b6b;
      font-size: 10px; font-weight: 800; letter-spacing: 0.08em; text-transform: uppercase;
      padding: 4px 8px; border-radius: 6px; border: 1px solid rgba(255,107,107,0.30);
    }

    /* Online-offline modal (shown when a grayed-out token card is clicked) */
    .oo-overlay {
      display: none; position: fixed; inset: 0; z-index: 2200;
      background: rgba(0,0,0,0.78); align-items: center; justify-content: center;
      padding: 20px;
    }
    .oo-overlay.show { display: flex; }
    .oo-card {
      background: #1a1818; border: 1px solid #2e2c2c; border-radius: 16px;
      padding: 32px 30px 28px; max-width: 440px; width: 100%;
      box-shadow: 0 18px 50px rgba(0,0,0,0.6);
    }
    .oo-card h2 { font-size: 20px; font-weight: 800; color: #f0eef0; margin-bottom: 10px; letter-spacing: -0.3px; }
    .oo-card p  { font-size: 14px; color: #aaa6aa; line-height: 1.6; margin-bottom: 18px; }
    .oo-card p strong { color: #f0eef0; }
    .oo-actions { display: flex; flex-direction: column; gap: 10px; }
    .oo-actions a {
      display: block; text-align: center; padding: 13px 18px; border-radius: 11px;
      font-size: 14px; font-weight: 700; text-decoration: none;
    }
    .oo-primary { background: linear-gradient(95deg,#db52a6 0%,#c44e9a 100%); color: #fff; box-shadow: 0 8px 22px rgba(219,82,166,0.28); }
    .oo-primary:hover { background: linear-gradient(95deg,#c9479a 0%,#b34388 100%); }
    .oo-secondary { background: #242222; border: 1px solid #353333; color: #f0eef0; }
    .oo-secondary:hover { border-color: #bf9b3a; color: #d6b34d; }
    .oo-dismiss {
      display: block; width: 100%; margin-top: 14px; background: none; border: none;
      color: #666; font-size: 12px; cursor: pointer; padding: 6px;
    }
    .oo-dismiss:hover { color: #aaa; }

    /* ── PRODUCT SECTION ──────────────────────────────────── */
    .product {
      background: linear-gradient(180deg, #1a1818 0%, #1e1c1e 100%);
      padding: 80px 20px 60px;
      border-top: 1px solid #242222;
      position: relative;
    }
    .container { max-width: 1080px; margin: 0 auto; }
    .product-hero { text-align: center; max-width: 720px; margin: 0 auto 56px; }
    .product-eyebrow {
      display: inline-block; font-size: 12px; font-weight: 700;
      color: #bf9b3a; letter-spacing: 0.12em; text-transform: uppercase;
      background: rgba(191,155,58,0.10); border: 1px solid rgba(191,155,58,0.25);
      padding: 5px 12px; border-radius: 999px; margin-bottom: 18px;
    }
    .product-hero h2 {
      font-size: clamp(30px, 4.4vw, 44px); font-weight: 800; letter-spacing: -1px;
      line-height: 1.1; margin-bottom: 14px;
    }
    .product-hero h2 .grad {
      background: linear-gradient(95deg, #db52a6 0%, #bf9b3a 100%);
      -webkit-background-clip: text; background-clip: text; color: transparent;
    }
    .product-hero p {
      font-size: 17px; color: #aaa6aa; line-height: 1.6; margin: 0 auto 24px; max-width: 580px;
    }
    .trust-row {
      display: flex; gap: 18px; justify-content: center; flex-wrap: wrap;
      font-size: 13px; color: #888; margin-top: 18px;
    }
    .trust-row .trust { display: inline-flex; align-items: center; gap: 6px; }
    .trust-row .trust svg { color: #48c78e; }
    .rating-summary {
      display: inline-flex; align-items: center; gap: 9px; margin-top: 16px;
      text-decoration: none; color: #c9c2c8; font-size: 14px;
    }
    .rating-summary .rs-stars { color: #bf9b3a; font-size: 17px; letter-spacing: 1px; }
    .rating-summary:hover .rs-text { color: #f0eef0; }
    /* Reviews section */
    .reviews { margin: 0 0 64px; }
    .reviews-frame {
      position: relative; border: 1px solid #2e2c2c; border-radius: 18px;
      padding: 46px 38px 40px; text-align: center;
      background: linear-gradient(180deg, rgba(219,82,166,0.05), rgba(191,155,58,0.02) 60%, rgba(0,0,0,0));
    }
    .rf-corner { position: absolute; width: 24px; height: 24px; border: 2px solid #bf9b3a; pointer-events: none; }
    .rf-corner.tl { top: -1px; left: -1px; border-right: none; border-bottom: none; border-top-left-radius: 18px; }
    .rf-corner.tr { top: -1px; right: -1px; border-left: none; border-bottom: none; border-top-right-radius: 18px; }
    .rf-corner.bl { bottom: -1px; left: -1px; border-right: none; border-top: none; border-bottom-left-radius: 18px; }
    .rf-corner.br { bottom: -1px; right: -1px; border-left: none; border-top: none; border-bottom-right-radius: 18px; }
    .reviews-eyebrow {
      display: inline-block; font-size: 12px; font-weight: 700; color: #bf9b3a;
      letter-spacing: 0.14em; text-transform: uppercase; margin-bottom: 8px;
    }
    .reviews-title { font-size: 26px; margin: 0 0 26px; }
    .reviews-grid {
      display: grid; grid-template-columns: repeat(3, 1fr); gap: 14px; text-align: left;
      align-items: start;
    }
    .review-card {
      background: #242222; border: 1px solid #2e2c2c; border-radius: 14px; padding: 20px;
    }
    .review-stars { color: #bf9b3a; font-size: 15px; letter-spacing: 1px; margin-bottom: 10px; }
    .review-body { font-size: 14px; color: #cfc8ce; line-height: 1.55; margin: 0 0 12px; }
    .review-body.clamp {
      display: -webkit-box; -webkit-line-clamp: 8; -webkit-box-orient: vertical; overflow: hidden;
    }
    .review-card.open .review-body.clamp { display: block; -webkit-line-clamp: unset; }
    .review-more {
      background: none; border: none; padding: 0; margin: -6px 0 12px; cursor: pointer;
      color: #db52a6; font-size: 13px; font-weight: 600; font-family: inherit;
    }
    .review-more:hover { text-decoration: underline; }
    .review-name { font-size: 13px; color: #8a828a; font-weight: 600; }
    .review-date { color: #5f585e; font-weight: 400; margin-left: 8px; }
    .reviews-cta {
      display: inline-block; margin-top: 26px; color: #db52a6; text-decoration: none;
      font-size: 14px; font-weight: 600;
    }
    .reviews-cta:hover { text-decoration: underline; }
    @media (max-width: 1000px) { .reviews-grid { grid-template-columns: repeat(2, 1fr); } }
    @media (max-width: 720px) { .reviews-grid { grid-template-columns: 1fr; } }
    /* Download social-proof counter (under reviews) */
    .dl-proof {
      display: flex; align-items: baseline; justify-content: center; gap: 12px;
      flex-wrap: wrap; margin: -40px 0 64px; text-align: center;
    }
    .dl-proof-num {
      font-size: 40px; font-weight: 900; line-height: 1;
      color: #db52a6; letter-spacing: -0.01em;
    }
    .dl-proof-label {
      font-size: 15px; font-weight: 600; color: #8a828a;
      text-transform: uppercase; letter-spacing: 0.08em;
    }
    @media (max-width: 720px) { .dl-proof { margin-top: -24px; } .dl-proof-num { font-size: 34px; } }
    .trial-cta { margin-top: 16px; }
    .btn-trial {
      display: inline-flex; align-items: center; gap: 10px;
      background: linear-gradient(95deg, #c9a53e 0%, #ad8c30 100%);
      color: #1a1818; padding: 16px 32px; border-radius: 12px;
      font-size: 16px; font-weight: 800; text-decoration: none;
      box-shadow: 0 10px 28px rgba(191,155,58,0.26);
      transition: transform 0.15s, box-shadow 0.15s;
      border: none;
    }
    .btn-trial:hover { transform: translateY(-2px); box-shadow: 0 16px 36px rgba(191,155,58,0.40); }
    .btn-trial:active { transform: translateY(0); }
    .btn-buy {
      display: inline-flex; align-items: center; gap: 10px;
      background: linear-gradient(95deg, #db52a6 0%, #c44e9a 100%);
      color: #fff; padding: 16px 32px; border-radius: 12px;
      font-size: 16px; font-weight: 800; text-decoration: none;
      box-shadow: 0 10px 28px rgba(219,82,166,0.28);
      transition: transform 0.15s, box-shadow 0.15s;
      border: none; cursor: pointer;
    }
    .btn-buy:hover { transform: translateY(-2px); box-shadow: 0 16px 36px rgba(219,82,166,0.40); }
    .btn-buy:active { transform: translateY(0); }
    .btn-buy.large { padding: 18px 38px; font-size: 17px; }

    /* Feature grid */
    .features {
      display: grid; grid-template-columns: repeat(3, 1fr); gap: 14px;
      margin-bottom: 64px;
    }
    .feature {
      background: #242222; border: 1px solid #2e2c2c; border-radius: 14px;
      padding: 22px 22px; transition: border-color 0.15s, transform 0.15s;
    }
    .feature:hover { border-color: #353333; transform: translateY(-2px); }
    .feature-icon {
      width: 38px; height: 38px; border-radius: 10px;
      background: rgba(219,82,166,0.12);
      display: inline-flex; align-items: center; justify-content: center;
      color: #db52a6; margin-bottom: 14px;
    }
    .feature h3 { font-size: 16px; font-weight: 800; color: #f0eef0; margin-bottom: 6px; letter-spacing: -0.2px; }
    .feature p { font-size: 13.5px; color: #999; line-height: 1.55; }

    /* Screenshot gallery */
    .shots { margin-bottom: 64px; }
    .shots-label {
      display: block; text-align: center; font-size: 12px; font-weight: 700;
      color: #bf9b3a; letter-spacing: 0.12em; text-transform: uppercase; margin-bottom: 20px;
    }
    .shot-hero {
      background: #1c1a1c; border: 1px solid #2e2c2c; border-radius: 16px;
      overflow: hidden; margin-bottom: 14px;
    }
    .shot-hero img { display: block; width: 100%; height: auto; }
    .shot-grid { display: grid; grid-template-columns: repeat(3, 1fr); gap: 14px; }
    .shot { margin: 0; }
    .shot-frame {
      background: #1c1a1c; border: 1px solid #2e2c2c; border-radius: 14px;
      aspect-ratio: 3 / 4; display: flex; align-items: center; justify-content: center;
      overflow: hidden; padding: 10px;
    }
    .shot-frame img { width: 100%; height: 100%; object-fit: contain; display: block; }
    .shot figcaption {
      text-align: center; font-size: 13px; color: #999; font-weight: 600; margin-top: 10px;
    }

    /* iOS companion promo */
    .ios-promo {
      display: flex; align-items: center; gap: 22px;
      background: #242222; border: 1px solid #2e2c2c; border-radius: 16px;
      padding: 22px 26px; margin: 0 auto 56px; max-width: 620px;
    }
    .ios-qr {
      flex-shrink: 0; width: 116px; height: 116px; background: #fff;
      border-radius: 12px; padding: 9px;
    }
    .ios-qr img { width: 100%; height: 100%; image-rendering: pixelated; }
    .ios-copy { flex: 1; }
    .ios-eyebrow {
      display: inline-block; font-size: 11px; font-weight: 700; color: #bf9b3a;
      letter-spacing: 0.1em; text-transform: uppercase; margin-bottom: 5px;
    }
    .ios-copy h3 { font-size: 19px; font-weight: 800; color: #f0eef0; margin-bottom: 6px; }
    .ios-copy p { font-size: 13.5px; color: #999; line-height: 1.55; margin-bottom: 13px; }
    .ios-btn {
      display: inline-block; font-size: 13px; font-weight: 700; color: #f0eef0;
      text-decoration: none; background: #1a1818; border: 1px solid #353333;
      padding: 9px 16px; border-radius: 10px; transition: border-color 0.15s, color 0.15s;
    }
    .ios-btn:hover { border-color: #db52a6; color: #db52a6; }
    @media (max-width: 600px) {
      .shot-grid { grid-template-columns: 1fr; }
      .ios-promo { flex-direction: column; text-align: center; }
    }

    /* Supported sites */
    .sites { text-align: center; padding: 40px 0 60px; }
    .sites-label {
      font-size: 12px; font-weight: 700; color: #555;
      letter-spacing: 0.14em; text-transform: uppercase; margin-bottom: 18px;
    }
    .sites-pills {
      display: flex; flex-wrap: wrap; gap: 8px; justify-content: center;
      max-width: 820px; margin: 0 auto;
    }
    .site-pill {
      background: #242222; border: 1px solid #2e2c2c;
      padding: 8px 14px; border-radius: 999px;
      font-size: 13px; font-weight: 600; color: #c8c4c8;
      transition: border-color 0.15s, color 0.15s;
    }
    .site-pill:hover { border-color: #db52a6; color: #db52a6; }

    /* How it works */
    .how { padding: 40px 0; }
    .how-title {
      text-align: center; font-size: 28px; font-weight: 800; letter-spacing: -0.6px;
      margin-bottom: 36px;
    }
    .how-steps {
      display: grid; grid-template-columns: repeat(3, 1fr); gap: 14px;
    }
    .how-step {
      background: #242222; border: 1px solid #2e2c2c; border-radius: 14px;
      padding: 26px 22px; position: relative;
    }
    .how-num {
      position: absolute; top: 18px; right: 22px;
      font-size: 44px; font-weight: 800; color: rgba(219,82,166,0.18);
      letter-spacing: -2px; line-height: 1;
    }
    .how-step h3 { font-size: 17px; font-weight: 800; margin-bottom: 6px; color: #f0eef0; }
    .how-step p { font-size: 13.5px; color: #999; line-height: 1.55; }

    /* FAQ */
    .faq { padding: 60px 0 40px; max-width: 760px; margin: 0 auto; }
    .faq-title {
      text-align: center; font-size: 28px; font-weight: 800; letter-spacing: -0.6px;
      margin-bottom: 32px;
    }
    .faq details {
      background: #242222; border: 1px solid #2e2c2c; border-radius: 12px;
      padding: 0; margin-bottom: 10px; overflow: hidden;
    }
    .faq summary {
      cursor: pointer; padding: 18px 22px; font-size: 15px; font-weight: 700;
      color: #f0eef0; list-style: none; display: flex; align-items: center; gap: 12px;
      transition: background 0.15s;
    }
    .faq summary:hover { background: #2a2828; }
    .faq summary::-webkit-details-marker { display: none; }
    .faq summary::before {
      content: '+'; color: #db52a6; font-size: 22px; font-weight: 400; line-height: 1;
      width: 16px; text-align: center; transition: transform 0.2s;
    }
    .faq details[open] summary::before { content: '−'; }
    .faq-body { padding: 0 22px 18px 50px; font-size: 14px; color: #aaa6aa; line-height: 1.65; }

    /* Final CTA */
    .final-cta {
      text-align: center; padding: 60px 24px 40px;
      background: radial-gradient(circle at 50% 50%, rgba(219,82,166,0.12), transparent 60%);
      margin-top: 30px; border-radius: 18px;
    }
    .final-cta h3 {
      font-size: clamp(24px, 3.4vw, 34px); font-weight: 800; letter-spacing: -0.6px;
      margin-bottom: 10px;
    }
    .final-cta p { font-size: 15px; color: #aaa6aa; margin-bottom: 24px; }

    /* Modal */
    #dlModal {
      display: none; position: fixed; inset: 0; z-index: 999;
      background: rgba(0,0,0,0.55); backdrop-filter: blur(4px);
      align-items: center; justify-content: center;
    }
    .modal-inner {
      background: #1e1c1c; border: 1px solid #333; border-radius: 14px;
      padding: 28px 32px; max-width: 420px; width: 90%; text-align: center;
    }
    /* Footer */
    .site-footer {
      text-align: center; padding: 36px 16px 28px;
      font-size: 12px; color: #555; border-top: 1px solid #242222; margin-top: 40px;
    }
    .footer-guides { margin-bottom: 12px; line-height: 2; }
    .site-footer a { color: #888; text-decoration: none; }
    .site-footer a:hover { color: #db52a6; }
    .site-footer .sep { margin: 0 8px; color: #3a3838; }

    ::-webkit-scrollbar { width: 6px; }
    ::-webkit-scrollbar-track { background: transparent; }
    ::-webkit-scrollbar-thumb { background: #353333; border-radius: 3px; }

    /* ── Responsive ────────────────────────────────────────── */
    @media (max-width: 800px) {
      .features, .how-steps { grid-template-columns: 1fr 1fr; }
    }
    @media (max-width: 600px) {
      .header { padding: 0 14px; height: 56px; gap: 8px; }
      .nav a, .nav .nav-link { padding: 7px 10px; font-size: 12px; }
      .nav .pill, .nav .buy-pill { padding: 7px 12px; }
      .logo { font-size: 20px; }
      .hero { padding: 36px 14px 32px; }
      .downloader { padding: 16px; border-radius: 14px; }
      .url-row { flex-wrap: wrap; }
      .url-row .btn-primary { width: 100%; padding: 13px; font-size: 15px; justify-content: center; }
      .token-buy-grid { grid-template-columns: 1fr; }
      .product { padding: 56px 16px 40px; }
      .features, .how-steps { grid-template-columns: 1fr; }
      .how-num { font-size: 36px; }
    }
  </style>
</head>
<body>

  <header class="header">
    <a class="logo" href="/"><span class="lo-prefix">digital</span>+downloads</a>
    <nav class="nav">
      <a href="/web">Web</a>
      <a href="#features">Features</a>
      <a href="#faq">FAQ</a>
      <a href="/troubleshooting">Help</a>
      <a href="https://www.reddit.com/r/digitaldownloads_app/" target="_blank" rel="noopener noreferrer">Community</a>
      <a class="pill" href="/desktop/buy">Buy Desktop · $3.99</a>
    </nav>
  </header>

  <!-- ─── PRODUCT SECTION (Desktop) ────────────────────── -->
  <section class="product" id="features">
    <div class="container">
      <div class="product-hero">
        <span class="product-eyebrow">+downloads for Desktop</span>
        <h2>Own the tool. <span class="grad">No subscriptions.</span></h2>
        <p>Unlimited downloads, batch jobs, 4K video and the best audio each source offers — all running locally on your Mac or PC. No tokens, no waits, no limits.</p>
        <div>
          <a class="btn-buy large" href="/desktop/buy">
            <svg width="18" height="18" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 20h16" stroke="#fff" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg>
            Buy +downloads — $3.99
          </a>
        </div>
        <div class="trial-cta" style="text-align: center; margin: 14px auto 0;">
          <a class="btn-trial" href="/trial">
            <svg width="18" height="18" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 20h16" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg>
            Try the <span class="tg">free trial</span> &mdash; no payment
          </a>
        </div>
        <div class="trust-row">
          <span class="trust"><svg width="14" height="14" viewBox="0 0 24 24" fill="none"><path d="M5 12l5 5L20 7" stroke="currentColor" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/></svg>Free updates forever</span>
          <span class="trust"><svg width="14" height="14" viewBox="0 0 24 24" fill="none"><path d="M5 12l5 5L20 7" stroke="currentColor" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/></svg>macOS, Windows &amp; Linux</span>
          <span class="trust"><svg width="14" height="14" viewBox="0 0 24 24" fill="none"><path d="M5 12l5 5L20 7" stroke="currentColor" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/></svg>Auto-download after checkout</span>
        </div>
        {% if review_count %}
        <a class="rating-summary" href="/review" title="Read &amp; leave reviews">
          <span class="rs-stars">{{ avg_stars }}</span>
          <span class="rs-text">{{ avg_rating }} &middot; {{ review_count }} review{{ 's' if review_count != 1 else '' }}</span>
        </a>
        {% endif %}
      </div>

      <!-- ===== Interactive demo: full app screen, mini (canned) ===== -->
      <div class="demo" id="demo">
        <span class="demo-eyebrow">See it in action</span>
        <div class="demo-window">
          <div class="demo-titlebar">
            <span class="demo-dot r"></span><span class="demo-dot y"></span><span class="demo-dot g"></span>
            <span class="demo-titletext">+downloads</span>
          </div>
          <div class="demo-app">
            <div class="demo-apphead">
              <span class="demo-applogo">+downloads</span>
              <span class="demo-appbadge">v3.1.0</span>
              <span class="demo-appspacer"></span>
              <span class="demo-hlink">Instructions</span>
              <span class="demo-hlink">Terms</span>
              <span class="demo-hlink gold">&#9733; Review</span>
              <span class="demo-pill sub">&#9993; Subscribe</span>
              <span class="demo-pill pay">&#9829; Proud 2 Pay</span>
            </div>

            <div class="demo-body">
              <div class="demo-col">
                <div class="demo-panel">
                  <div class="demo-approw">
                    <input class="demo-appurl" id="demoUrl" value="https://youtube.com/watch?v=aqz-KE-bpKQ" readonly spellcheck="false" aria-label="Example link">
                    <button class="demo-appdl" id="demoBtn" onclick="demoStart()">Download</button>
                  </div>
                  <div class="demo-selrow">
                    <select class="demo-sel" id="demoType" onchange="demoReset()">
                      <option value="video">Video (MP4)</option>
                      <option value="audio">Audio (MP3)</option>
                    </select>
                    <select class="demo-sel"><option>Best quality</option></select>
                  </div>
                </div>

                <div class="demo-panel">
                  <div class="demo-plabel" style="color:#8a828a;">Downloads</div>
                  <div class="demo-empty" id="demoEmpty">Paste one or more links above to start downloading.</div>
                  <div class="demo-job" id="demoJob">
                    <div class="demo-job-top">
                      <span class="demo-job-ico"><svg width="15" height="15" viewBox="0 0 24 24" fill="none" aria-hidden="true"><path d="M14 3H6a1 1 0 00-1 1v16a1 1 0 001 1h12a1 1 0 001-1V8l-5-5z" stroke="currentColor" stroke-width="2" stroke-linejoin="round"/><path d="M14 3v5h5" stroke="currentColor" stroke-width="2" stroke-linejoin="round"/></svg></span>
                      <span class="demo-job-name" id="demoJobName">Big Buck Bunny.mp4</span>
                      <span class="demo-job-pct" id="demoJobPct">0%</span>
                      <span class="demo-job-check">&#10003;</span>
                    </div>
                    <div class="demo-job-track"><div class="demo-job-bar" id="demoJobBar"></div></div>
                    <div class="demo-job-phase" id="demoJobPhase">Fetching&hellip;</div>
                  </div>
                </div>

                <div class="demo-panel">
                  <div class="demo-plabel">+Music</div>
                  <div class="demo-mp-top">
                    <span class="demo-mp-art"><svg width="14" height="14" viewBox="0 0 24 24" fill="currentColor"><path d="M12 3v10.55A4 4 0 1 0 14 17V7h4V3h-6z"/></svg></span>
                    <div style="flex:1; min-width:0;">
                      <div class="demo-mp-t" id="demoMpT">No track loaded</div>
                      <div class="demo-mp-s" id="demoMpS">Add songs from the Library &rarr;</div>
                    </div>
                  </div>
                  <div class="demo-mp-seek"><span class="demo-mp-knob" id="demoMpKnob"></span></div>
                  <div class="demo-mp-ctrls">
                    <svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M18 4l3 3-3 3M3 7h18M6 14l-3 3 3 3M21 17H3"/></svg>
                    <svg width="13" height="13" viewBox="0 0 24 24" fill="currentColor"><path d="M6 6h2v12H6zm3.5 6l8.5 6V6z"/></svg>
                    <span class="demo-mp-play"><svg width="11" height="11" viewBox="0 0 24 24" fill="#fff"><path d="M8 5v14l11-7z"/></svg></span>
                    <svg width="13" height="13" viewBox="0 0 24 24" fill="currentColor"><path d="M16 6h2v12h-2zM6 6l8.5 6L6 18z"/></svg>
                    <svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M17 2l4 4-4 4M7 22l-4-4 4-4M21 6H8a5 5 0 00-5 5M3 18h13a5 5 0 005-5"/></svg>
                  </div>
                </div>

                <div class="demo-panel">
                  <div class="demo-burn">
                    <span class="demo-burn-disc"></span>
                    <div style="flex:1; min-width:0;">
                      <div class="demo-burn-t">Burn a CD</div>
                      <div class="demo-burn-s">No optical drive found</div>
                    </div>
                  </div>
                </div>
              </div>

              <div class="demo-col">
                <div class="demo-panel">
                  <div class="demo-plabel">+Video</div>
                  <div class="demo-video"><span class="demo-video-play"><svg width="18" height="18" viewBox="0 0 24 24" fill="#161414"><path d="M8 5v14l11-7z"/></svg></span></div>
                  <div class="demo-vq"><span>QUEUE</span><span>0 videos</span></div>
                </div>

                <div class="demo-panel">
                  <div class="demo-libtabs">
                    <span class="demo-tab on">Albums</span>
                    <span class="demo-tab">Songs</span>
                    <span class="demo-tab">Videos</span>
                    <span class="demo-libspacer"></span>
                    <span class="demo-sortbtn">Newest first</span>
                  </div>
                  <div class="demo-search">Search library&hellip;</div>
                  <div class="demo-alb" style="border-top:none;">
                    <span class="demo-alb-art" style="background:linear-gradient(135deg,#1c1c1c,#3a3a3a);"></span>
                    <div class="demo-alb-meta"><div class="demo-alb-t">Late Night Mix</div><div class="demo-alb-s"><span class="src">spotify</span> &middot; 14 tracks &middot; 2026-06-30</div></div>
                    <div class="demo-alb-btns"><span class="demo-alb-btn">Reveal</span><span class="demo-alb-btn">ZIP</span><span class="demo-alb-btn">+ Queue</span></div>
                  </div>
                  <div class="demo-alb">
                    <span class="demo-alb-art" style="background:linear-gradient(135deg,#e8622a,#f0a500);"></span>
                    <div class="demo-alb-meta"><div class="demo-alb-t">Summer Roadtrip</div><div class="demo-alb-s"><span class="src">spotify</span> &middot; 27 tracks &middot; 2026-06-04</div></div>
                    <div class="demo-alb-btns"><span class="demo-alb-btn">Reveal</span><span class="demo-alb-btn">ZIP</span><span class="demo-alb-btn">+ Queue</span></div>
                  </div>
                  <div class="demo-alb">
                    <span class="demo-alb-art" style="background:linear-gradient(135deg,#222,#555);"></span>
                    <div class="demo-alb-meta"><div class="demo-alb-t">Chill Focus Beats</div><div class="demo-alb-s"><span class="src">spotify</span> &middot; 14 tracks &middot; 2026-06-04</div></div>
                    <div class="demo-alb-btns"><span class="demo-alb-btn">Reveal</span><span class="demo-alb-btn">ZIP</span><span class="demo-alb-btn">+ Queue</span></div>
                  </div>
                  <div class="demo-alb">
                    <span class="demo-alb-art" style="background:linear-gradient(135deg,#db52a6,#9b3adb);"></span>
                    <div class="demo-alb-meta"><div class="demo-alb-t">Live Session Vol. 1</div><div class="demo-alb-s"><span class="src">youtube</span> &middot; 9 tracks &middot; 2026-05-28</div></div>
                    <div class="demo-alb-btns"><span class="demo-alb-btn">Reveal</span><span class="demo-alb-btn">ZIP</span><span class="demo-alb-btn">+ Queue</span></div>
                  </div>
                </div>
              </div>
            </div>
          </div>
          <div class="demo-tourcap" id="demoTourCap">
            <div class="demo-tourcap-step" id="demoTourStep">Step 1 of 5</div>
            <div class="demo-tourcap-title" id="demoTourTitle"></div>
            <div class="demo-tourcap-body" id="demoTourBody"></div>
            <div class="demo-tourcap-nav">
              <div class="demo-tourcap-dots" id="demoTourDots"></div>
              <button class="demo-tourcap-skip" onclick="demoTourEnd()">Skip</button>
              <button class="demo-tourcap-next" id="demoTourNext" onclick="demoTourNext()">Next</button>
            </div>
          </div>
          <div class="demo-overlay" id="demoOverlay">
            <div class="ov-inner" id="ovStart">
              <button class="ov-play" onclick="demoTourStart()" aria-label="Take the tour"><svg width="26" height="26" viewBox="0 0 24 24" fill="#fff"><path d="M8 5v14l11-7z"/></svg></button>
              <div class="ov-h">Take a quick tour</div>
              <div class="ov-p">See the whole app &mdash; download, play, library &mdash; in 20 seconds.</div>
              <button class="ov-cta" onclick="demoTourStart()">Start the tour</button>
              <button class="ov-dismiss" onclick="demoOverlayHide()">or explore on your own</button>
            </div>
            <div class="ov-inner" id="ovEnd" style="display:none;">
              <div class="ov-h">That&rsquo;s +downloads.</div>
              <div class="ov-p">The whole app, yours for a one-time <b>$3.99</b>. No subscriptions, no limits.</div>
              <a class="btn-buy" href="/desktop/buy" onclick="demoRef('demo-buy')">Get +downloads &mdash; $3.99</a>
              <a class="ov-alt" href="/trial" onclick="demoRef('demo-trial')">Or grab the free edition first</a>
              <button class="ov-dismiss" onclick="demoTourStart()">&#8635; Replay tour</button>
            </div>
          </div>
        </div>

        <div class="demo-cta-wrap">
          <p class="demo-cta-copy">The whole app &mdash; downloader, music &amp; video players, and your library &mdash; running on your own computer.</p>
          <div class="demo-ctas">
            <a class="btn-buy" href="/desktop/buy" onclick="demoRef('demo-buy')">Get +downloads &mdash; $3.99</a>
            <a class="demo-cta-alt" href="/trial" onclick="demoRef('demo-trial')">Or grab the free edition first</a>
          </div>
        </div>
        <p class="demo-foot">Interactive demo &mdash; nothing downloads in your browser. The desktop app saves real files to your computer.</p>
      </div>
      <script>
        (function(){
          function beacon(t){ try{ fetch('/?ref=' + t, {method:'GET', keepalive:true}); }catch(e){} }
          window.demoRef = beacon;
          function el(id){ return document.getElementById(id); }
          var started = false;
          window.demoReset = function(){
            el('demoJob').className = 'demo-job';
            el('demoEmpty').style.display = '';
            el('demoJobBar').style.width = '0%';
            el('demoJobPct').textContent = '0%';
            el('demoMpT').textContent = 'No track loaded';
            el('demoMpS').textContent = 'Add songs from the Library →';
            el('demoMpKnob').style.left = '0%';
            el('demoBtn').disabled = false;
          };
          window.demoStart = function(){
            var btn = el('demoBtn'); if (btn.disabled) return; btn.disabled = true;
            if (!started) { beacon('demo-start'); started = true; }
            var audio = el('demoType').value === 'audio';
            var name = audio ? 'Big Buck Bunny.mp3' : 'Big Buck Bunny.mp4';
            el('demoJobName').textContent = name;
            el('demoEmpty').style.display = 'none';
            el('demoJob').className = 'demo-job show';
            var bar = el('demoJobBar'), pct = el('demoJobPct'), phase = el('demoJobPhase');
            var steps = audio
              ? [[22,'Fetching track info…'],[72,'Downloading audio…'],[93,'Converting to MP3…'],[100,'Done']]
              : [[16,'Fetching video info…'],[52,'Downloading video (1080p)…'],[82,'Downloading audio…'],[96,'Merging streams…'],[100,'Done']];
            var p = 0, i = 0;
            (function run(){
              if (i >= steps.length) { finish(audio); return; }
              phase.textContent = steps[i][1];
              (function grow(){
                if (p < steps[i][0]) { p = Math.min(steps[i][0], p + Math.random()*6 + 2); bar.style.width = p + '%'; pct.textContent = Math.round(p) + '%'; setTimeout(grow, 80 + Math.random()*100); }
                else { i++; setTimeout(run, 240); }
              })();
            })();
          };
          function finish(audio){
            el('demoJob').className = 'demo-job show done';
            el('demoJobPhase').textContent = audio ? 'Done · saved to your Downloads folder · 320 kbps' : 'Done · saved to your Downloads folder · 1080p';
            el('demoMpT').textContent = 'Big Buck Bunny';
            el('demoMpS').textContent = audio ? 'MP3 · 320 kbps · now in your library' : 'MP4 · 1080p · now in your library';
            el('demoMpKnob').style.left = '18%';
            el('demoBtn').disabled = false;
          }

          var TOUR = [
            { find: function(){ return el('demoUrl').closest('.demo-panel'); }, step: 'Step 1 of 5', title: 'Paste a link', body: 'Drop any link — YouTube, Spotify, Apple Music, SoundCloud — choose a format, and hit Download.' },
            { find: function(){ return el('demoJob').closest('.demo-panel'); }, step: 'Step 2 of 5', title: 'It downloads here', body: 'Every download tracks live in the queue. Paste a whole list and each one lines up on its own.', enter: function(){ if (!started) window.demoStart(); } },
            { find: function(){ return el('demoMpT').closest('.demo-panel'); }, step: 'Step 3 of 5', title: 'Built-in music player', body: 'Finished songs load straight into the player — shuffle, repeat, and your own queue.' },
            { find: function(){ return document.querySelector('.demo-video').closest('.demo-panel'); }, step: 'Step 4 of 5', title: 'Watch videos in-app', body: 'Downloaded videos play right inside +downloads — no other app needed.' },
            { find: function(){ return document.querySelector('.demo-libtabs').closest('.demo-panel'); }, step: 'Step 5 of 5', title: 'Your whole library', body: 'Everything organizes into albums, songs and videos — offline and yours forever. One-time $3.99.' }
          ];
          var tourIdx = -1;
          function clearSpots(){ var ps = document.querySelectorAll('.demo-panel'); for (var k = 0; k < ps.length; k++) ps[k].classList.remove('tour-spot'); }
          window.demoOverlayHide = function(){ el('demoOverlay').classList.add('hide'); };
          window.demoTourStart = function(){
            el('demoOverlay').classList.add('hide');
            el('ovEnd').style.display = 'none'; el('ovStart').style.display = '';
            beacon('demo-tour');
            window.demoTour(0);
          };
          window.demoTour = function(i){
            document.querySelector('.demo-app').classList.add('demo-tour-on');
            clearSpots();
            var s = TOUR[i]; tourIdx = i;
            var panel = s.find(); panel.classList.add('tour-spot');
            el('demoTourStep').textContent = s.step;
            el('demoTourTitle').textContent = s.title;
            el('demoTourBody').textContent = s.body;
            var dots = ''; for (var d = 0; d < TOUR.length; d++) dots += '<span class="demo-tourcap-dot' + (d === i ? ' on' : '') + '"></span>';
            el('demoTourDots').innerHTML = dots;
            el('demoTourNext').textContent = (i === TOUR.length - 1) ? 'Done' : 'Next';
            var cap = el('demoTourCap'); cap.classList.add('show');
            if (s.enter) s.enter();
            var win = document.querySelector('.demo-window');
            var ch = cap.offsetHeight, wh = win.clientHeight;
            var top = panel.offsetTop + panel.offsetHeight + 10;
            if (top + ch + 14 > wh) top = panel.offsetTop - ch - 10;
            if (top < 14) top = 14;
            cap.style.top = top + 'px'; cap.style.bottom = 'auto';
          };
          window.demoTourNext = function(){ if (tourIdx >= TOUR.length - 1) demoTourFinish(); else window.demoTour(tourIdx + 1); };
          window.demoTourEnd = function(){
            document.querySelector('.demo-app').classList.remove('demo-tour-on');
            clearSpots(); el('demoTourCap').classList.remove('show'); tourIdx = -1;
          };
          function demoTourFinish(){
            document.querySelector('.demo-app').classList.remove('demo-tour-on');
            clearSpots(); el('demoTourCap').classList.remove('show'); tourIdx = -1;
            beacon('demo-tour-done');
            el('ovStart').style.display = 'none'; el('ovEnd').style.display = '';
            el('demoOverlay').classList.remove('hide');
          }
        })();
      </script>

      {% if reviews_html %}
      <div class="reviews">
        <div class="reviews-frame">
          <span class="rf-corner tl"></span><span class="rf-corner tr"></span>
          <span class="rf-corner bl"></span><span class="rf-corner br"></span>
          <span class="reviews-eyebrow">★ {{ avg_rating }} from {{ review_count }} review{{ 's' if review_count != 1 else '' }}</span>
          <h2 class="reviews-title">What people are saying</h2>
          <div class="reviews-grid">{{ reviews_html|safe }}</div>
          <a class="reviews-cta" href="/review">★ Leave a review</a>
        </div>
      </div>
      <script>
        document.querySelector('.reviews-grid').addEventListener('click', function(e){
          var btn = e.target.closest('.review-more');
          if (!btn) return;
          var card = btn.closest('.review-card');
          card.classList.toggle('open');
          btn.textContent = card.classList.contains('open') ? 'less' : 'more';
        });
      </script>
      {% endif %}

      {% if total_downloads %}
      <div class="dl-proof">
        <span class="dl-proof-num">{{ total_downloads }}+</span>
        <span class="dl-proof-label">downloads and counting</span>
      </div>
      {% endif %}

      <!-- Screenshots -->
      <div class="shots">
        <span class="shots-label">A look inside the app</span>
        <div class="shot-hero">
          <picture><source srcset="/static/shot-app-v4.webp?v=2" type="image/webp"><img src="/static/shot-app-v4.png" alt="The +downloads desktop app — downloader, video player and music library in one window" width="2000" height="1062" loading="lazy"></picture>
        </div>
        <div class="shot-grid">
          <figure class="shot">
            <div class="shot-frame"><picture><source srcset="/static/shot-download-v4.webp?v=2" type="image/webp"><img src="/static/shot-download-v4.png" alt="Download from YouTube or SoundCloud — paste a link or search by name" width="814" height="910" loading="lazy"></picture></div>
            <figcaption>Paste a link, or search by name</figcaption>
          </figure>
          <figure class="shot">
            <div class="shot-frame"><picture><source srcset="/static/shot-music-v4.webp?v=2" type="image/webp"><img src="/static/shot-music-v4.png" alt="Built-in music player with synced lyrics, queue and loudness normalization" width="580" height="773" loading="lazy"></picture></div>
            <figcaption>Music player with synced lyrics</figcaption>
          </figure>
          <figure class="shot">
            <div class="shot-frame"><picture><source srcset="/static/shot-cd-v4.webp?v=2" type="image/webp"><img src="/static/shot-cd-v4.png" alt="Burn and rip CDs (beta) and pair the +media iOS companion" width="704" height="939" loading="lazy"></picture></div>
            <figcaption>Burn &amp; rip CDs (beta)</figcaption>
          </figure>
        </div>
      </div>

      <div class="features">
        <div class="feature">
          <div class="feature-icon"><svg width="20" height="20" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 20h16" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg></div>
          <h3>Unlimited downloads</h3>
          <p>No queue, no per-day cap, no token counter. Run as many jobs as your bandwidth can handle.</p>
        </div>
        <div class="feature">
          <div class="feature-icon"><svg width="20" height="20" viewBox="0 0 24 24" fill="none"><path d="M3 7h18M3 12h18M3 17h12" stroke="currentColor" stroke-width="2" stroke-linecap="round"/></svg></div>
          <h3>Batch queue</h3>
          <p>Paste a list, hit go. Channel rips, playlists, and albums process in parallel in the background.</p>
        </div>
        <div class="feature">
          <div class="feature-icon"><svg width="20" height="20" viewBox="0 0 24 24" fill="none"><rect x="3" y="5" width="18" height="14" rx="2" stroke="currentColor" stroke-width="2"/><path d="M10 9l5 3-5 3V9z" fill="currentColor"/></svg></div>
          <h3>4K video + honest audio</h3>
          <p>Highest available video resolution. Real FLAC from Bandcamp when the release offers it; Spotify &amp; Apple Music tracks come via YouTube as high-quality lossy audio — never fake-upconverted FLAC.</p>
        </div>
        <div class="feature">
          <div class="feature-icon"><svg width="20" height="20" viewBox="0 0 24 24" fill="none"><path d="M12 22s8-4 8-12V5l-8-3-8 3v5c0 8 8 12 8 12z" stroke="currentColor" stroke-width="2" stroke-linejoin="round"/></svg></div>
          <h3>Runs locally</h3>
          <p>Files never touch our server. Nothing logged, nothing uploaded, nothing tracked.</p>
        </div>
        <div class="feature">
          <div class="feature-icon"><svg width="20" height="20" viewBox="0 0 24 24" fill="none"><circle cx="12" cy="12" r="9" stroke="currentColor" stroke-width="2"/><path d="M12 7v5l3 2" stroke="currentColor" stroke-width="2" stroke-linecap="round"/></svg></div>
          <h3>Resume + retry</h3>
          <p>Interrupted downloads pick up where they left off. Flaky network? No re-pay, no re-queue.</p>
        </div>
        <div class="feature">
          <div class="feature-icon"><svg width="20" height="20" viewBox="0 0 24 24" fill="none"><path d="M20 6L9 17l-5-5" stroke="currentColor" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/></svg></div>
          <h3>Updates free forever</h3>
          <p>One purchase, every future version. New site support, new formats, new features — all included.</p>
        </div>
      </div>

      <!-- Supported sites -->
      <div class="sites">
        <div class="sites-label">Works with</div>
        <div class="sites-pills">
          <a class="site-pill" href="/youtube-to-mp3" style="color:inherit;text-decoration:none;">YouTube</a>
          <a class="site-pill" href="/spotify-to-mp3" style="color:inherit;text-decoration:none;">Spotify</a>
          <a class="site-pill" href="/apple-music-downloader" style="color:inherit;text-decoration:none;">Apple Music</a>
          <a class="site-pill" href="/soundcloud-downloader" style="color:inherit;text-decoration:none;">SoundCloud</a>
          <span class="site-pill">Vimeo</span>
          <span class="site-pill">Twitter / X</span>
          <span class="site-pill">Facebook</span>
          <span class="site-pill">TikTok</span>
          <span class="site-pill">Twitch</span>
          <a class="site-pill" href="/bandcamp-downloader" style="color:inherit;text-decoration:none;">Bandcamp</a>
          <span class="site-pill">Mixcloud</span>
          <span class="site-pill">Dailymotion</span>
          <span class="site-pill">+1000 more</span>
        </div>
      </div>

      <!-- How it works -->
      <div class="how">
        <h2 class="how-title">How it works</h2>
        <div class="how-steps">
          <div class="how-step">
            <span class="how-num">1</span>
            <h3>Buy &amp; download</h3>
            <p>Hit Buy, complete checkout, and the installer downloads automatically — no email links, no waiting.</p>
          </div>
          <div class="how-step">
            <span class="how-num">2</span>
            <h3>Paste a URL</h3>
            <p>Drop any video or track link into the app. It auto-detects the site and picks the best format.</p>
          </div>
          <div class="how-step">
            <span class="how-num">3</span>
            <h3>Save the file</h3>
            <p>Files land in your Downloads folder. Keep them, send them, archive them. They're yours.</p>
          </div>
        </div>
      </div>

      <!-- FAQ -->
      <div class="faq" id="faq">
        <h2 class="faq-title">Common questions</h2>
        <details>
          <summary>What's the difference between the online tool and the desktop app?</summary>
          <div class="faq-body">The online tool is metered — each token gives you a few downloads, billed instantly. The desktop app is unlimited: one $3.99 purchase, every download you want, forever. Plus it runs locally, so files never pass through our server.</div>
        </details>
        <details>
          <summary>Are updates really free forever?</summary>
          <div class="faq-body">Yes. You buy once and every future version is included — new site support, new formats, new UI. No subscriptions, no upgrade fees.</div>
        </details>
        <details>
          <summary>What happens after I buy the desktop app?</summary>
          <div class="faq-body">The moment payment confirms, the installer for your operating system (macOS, Windows or Linux) starts downloading directly from digitaldownloads.space. No email link, no waiting room.</div>
        </details>
        <details>
          <summary>Which sites are supported?</summary>
          <div class="faq-body">YouTube, Spotify, Apple Music, SoundCloud, Vimeo, Twitter/X, Facebook, TikTok, Twitch, Bandcamp, Mixcloud, Dailymotion, plus ~1000 others. If a site streams audio or video, there's a good chance we support it.</div>
        </details>
        <details>
          <summary>Is the audio lossless?</summary>
          <div class="faq-body">Only where the source actually has lossless audio. Bandcamp gives real FLAC when the release offers it. Spotify and Apple Music don't let anyone download their files, so +downloads finds each track on YouTube and saves the best audio there (high-quality AAC/Opus, or MP3 if you choose). We never convert lossy audio into a FLAC file and call it lossless. Dolby Atmos and other DRM-protected formats aren't supported.</div>
        </details>
        <details>
          <summary>Is it legal?</summary>
          <div class="faq-body">+downloads is a tool — what you do with it is on you. We expect downloads only for content you own, content licensed under permissive terms, or content where the source platform permits download. See our <a href="/terms" style="color:#bf9b3a;">Terms</a>.</div>
        </details>
        <details>
          <summary>Do you collect my data?</summary>
          <div class="faq-body">No third-party analytics, no tracking SDKs. The desktop app runs entirely on your machine — we never see your URLs, files, or activity. See our <a href="/privacy" style="color:#bf9b3a;">Privacy policy</a>.</div>
        </details>
      </div>

      <!-- iOS companion -->
      <div class="ios-promo">
        <div class="ios-qr">
          <img src="/static/ios-app-qr.png" alt="Scan to get + Media Player on the App Store" width="330" height="330">
        </div>
        <div class="ios-copy">
          <span class="ios-eyebrow">New iOS companion</span>
          <h3>+ Media Player</h3>
          <p>Scan with your iPhone to play your synced +downloads library on the go — pairs with the desktop app over Wi-Fi.</p>
          <a class="ios-btn" href="/r/ios-qr?s=digitaldownloads-home" target="_blank" rel="noopener noreferrer">Open in App Store &rsaquo;</a>
        </div>
      </div>

      <!-- Final CTA -->
      <div class="final-cta">
        <h3>Two bucks. Every future update. Done.</h3>
        <p>Stop fighting with free-trial walls and per-download tokens.</p>
        <a class="btn-buy large" href="/desktop/buy">
          <svg width="18" height="18" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 20h16" stroke="#fff" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg>
          Get +downloads — $3.99
        </a>
      </div>
    </div>
  </section>

  <!-- ─── HERO ─────────────────────────────────────────── -->
  <section class="hero">
    <div class="hero-inner">
      <span class="hero-eyebrow">Web app · free on iPhone &amp; iPad</span>
      <h1 class="hero-title">Save anything you can <span class="grad">stream</span>.</h1>
      <p class="hero-sub">Download from YouTube, Spotify, Apple Music and SoundCloud straight to your phone — free. Or get the desktop app for unlimited downloads and video.</p>

      <div style="display:flex; gap:12px; justify-content:center; flex-wrap:wrap; margin-top:28px;">
        <a href="/web" style="display:inline-flex; align-items:center; gap:8px; padding:14px 30px; background:#db52a6; color:#fff; font-size:15px; font-weight:700; border-radius:10px; text-decoration:none;">Open the web app &rarr;</a>
        <a href="/desktop/buy" style="display:inline-flex; align-items:center; gap:8px; padding:14px 30px; background:transparent; border:1px solid #2e2c2c; color:#f0eef0; font-size:15px; font-weight:700; border-radius:10px; text-decoration:none;">Get the desktop app &middot; $3.99</a>
      </div>
    </div>
  </section>

  <!-- download-complete modal -->
  <div id="dlModal">
    <div class="modal-inner">
      <svg width="48" height="48" viewBox="0 0 24 24" fill="none" style="margin-bottom:12px;">
        <circle cx="12" cy="12" r="10" fill="rgba(72,199,142,0.15)"/>
        <path d="M8 12l3 3 5-6" stroke="#48c78e" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/>
      </svg>
      <div id="dlModalTitle" style="font-size:15px; font-weight:600; color:#f0eef0; margin-bottom:6px;"></div>
      <div id="dlModalSub" style="font-size:12px; color:#777; margin-bottom:20px;"></div>
      <div style="display:flex; gap:10px; justify-content:center;">
        <a id="dlModalBtn" href="#" style="display:inline-flex; align-items:center; gap:6px; padding:10px 28px; background:#db52a6; color:#fff; font-size:14px; font-weight:600; border-radius:8px; text-decoration:none;">
          <svg width="16" height="16" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 18h16" stroke="#fff" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg>
          Download
        </a>
        <button onclick="closeDlModal()" style="padding:10px 20px; background:transparent; border:1px solid #333; color:#999; font-size:13px; border-radius:8px; cursor:pointer;">Close</button>
      </div>
    </div>
  </div>

  <footer class="site-footer">
    <nav class="footer-guides" aria-label="Guides">
      Guides:
      <a href="/youtube-to-mp3">YouTube to MP3</a><span class="sep">·</span>
      <a href="/youtube-video-downloader">YouTube video downloader</a><span class="sep">·</span>
      <a href="/spotify-to-mp3">Spotify to MP3</a><span class="sep">·</span>
      <a href="/apple-music-downloader">Apple Music downloader</a><span class="sep">·</span>
      <a href="/soundcloud-downloader">SoundCloud downloader</a><span class="sep">·</span>
      <a href="/bandcamp-downloader">Bandcamp downloader</a><span class="sep">·</span>
      <a href="/4k-video-downloader-alternative">4K Video Downloader alternative</a>
    </nav>
    <a href="/terms">Terms of Service</a>
    <span class="sep">·</span>
    <a href="/privacy">Privacy Policy</a>
    <span class="sep">·</span>
    <a href="/troubleshooting">Troubleshooting</a>
    <span class="sep">·</span>
    <a href="mailto:digitalsov2026@gmail.com?subject=+downloads%20Bug%20Report">Bug Report</a>
    <span class="sep">·</span>
    <a href="https://joshuaisaiah.art/payment/tip/573083b1f69f451c903db55d1a22ef2b" target="_blank" rel="noopener noreferrer">Tip Jar</a>
  </footer>

<script>
let currentJob = null;
let _tokenUnlocked = false;

function showStatusBlock() {
  document.getElementById('statusBlock').classList.add('active');
}
function hideStatusBlock() {
  document.getElementById('statusBlock').classList.remove('active');
}

// Online-offline modal — fired by the two grayed-out token-buy cards while
// the online downloader is hard-paused. Routes users to the desktop app.
function showOnlineOfflineModal() {
  const ov = document.getElementById('onlineOfflineOverlay');
  if (ov) ov.classList.add('show');
}
function hideOnlineOfflineModal() {
  const ov = document.getElementById('onlineOfflineOverlay');
  if (ov) ov.classList.remove('show');
}

function onInsertToken() {
  const row = document.getElementById('token-input-row');
  row.classList.add('open');
  const f = document.getElementById('token-field');
  f.focus();
  // small pulse to draw attention
  f.style.boxShadow = '0 0 0 3px rgba(219,82,166,0.18)';
  setTimeout(() => { f.style.boxShadow = ''; }, 600);
}

function setPrimaryToDownload() {
  document.getElementById('btnInsertToken').style.display = 'none';
  document.getElementById('btnDownload').style.display = 'inline-flex';
}
function setPrimaryToInsertToken() {
  document.getElementById('btnInsertToken').style.display = 'inline-flex';
  document.getElementById('btnDownload').style.display = 'none';
}

async function validateStoredToken() {
  const token = localStorage.getItem('access_token');
  if (!token) return false;
  try {
    const r = await fetch('/token-unlock', {
      method: 'POST',
      headers: {'Content-Type': 'application/json'},
      body: JSON.stringify({token})
    });
    const d = await r.json();
    if (d.valid) {
      _tokenUnlocked = true;
      showTokenUnlocked(d.remaining);
      return true;
    } else {
      localStorage.removeItem('access_token');
      return false;
    }
  } catch (e) { return false; }
}

function showTokenUnlocked(remaining) {
  document.getElementById('token-input-row').classList.remove('open');
  document.getElementById('token-error').style.display = 'none';
  const row = document.getElementById('token-unlocked');
  row.style.display = 'flex';
  if (remaining !== undefined) {
    document.getElementById('token-remaining').textContent = `(${remaining} download${remaining !== 1 ? 's' : ''} remaining)`;
  }
  setPrimaryToDownload();
}

function clearToken() {
  localStorage.removeItem('access_token');
  _tokenUnlocked = false;
  document.getElementById('token-unlocked').style.display = 'none';
  setPrimaryToInsertToken();
  checkPaused();
}

async function unlockWithToken() {
  const token = document.getElementById('token-field').value.trim();
  const errEl = document.getElementById('token-error');
  const btn = document.getElementById('token-submit-btn');
  if (!token) return;
  errEl.style.display = 'none';
  btn.textContent = 'Checking…';
  btn.disabled = true;
  try {
    const r = await fetch('/token-unlock', {
      method: 'POST',
      headers: {'Content-Type': 'application/json'},
      body: JSON.stringify({token})
    });
    const d = await r.json();
    if (d.valid) {
      localStorage.setItem('access_token', token);
      _tokenUnlocked = true;
      showTokenUnlocked(d.remaining);
      document.getElementById('paused-banner').style.display = 'none';
      document.getElementById('url').disabled = false;
    } else {
      errEl.textContent = d.reason === 'exhausted'
        ? 'This token has no downloads remaining.'
        : 'Token not recognised. Please check and try again.';
      errEl.style.display = 'block';
    }
  } catch (e) {
    errEl.textContent = 'Could not validate token. Please try again.';
    errEl.style.display = 'block';
  } finally {
    btn.textContent = 'Unlock';
    btn.disabled = false;
  }
}

async function checkPaused() {
  try {
    const r = await fetch('/service-status');
    const d = await r.json();
    const banner = document.getElementById('paused-banner');
    if (d.paused && !_tokenUnlocked) {
      banner.style.display = 'block';
      document.getElementById('url').disabled = true;
      document.getElementById('btnDownload').disabled = true;
      document.getElementById('btnInsertToken').disabled = false;
    } else {
      banner.style.display = 'none';
      document.getElementById('url').disabled = false;
      document.getElementById('btnDownload').disabled = false;
      document.getElementById('btnInsertToken').disabled = false;
    }
  } catch (e) {}
}


function escHtml(s) {
  return String(s == null ? '' : s)
    .replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;')
    .replace(/"/g,'&quot;').replace(/'/g,'&#39;');
}

function syncScOptions() {
  const t = document.getElementById('type').value;
  document.getElementById('scOptions').style.display = t === 'soundcloud' ? 'flex' : 'none';
  document.getElementById('spNote').style.display = t === 'spotify' ? 'block' : 'none';
  document.getElementById('amNote').style.display = t === 'apple_music' ? 'block' : 'none';
}

function renderPhase(phase, note, tail) {
  const phEl = document.getElementById('phase');
  const noteEl = document.getElementById('phaseNote');
  const logEl = document.getElementById('log');
  phEl.textContent = phase || '';
  noteEl.textContent = note || '';
  noteEl.className = 'phase-note' + ((phase && /fail|error|timed out|lost/i.test(phase)) ? ' err' : '');
  if (tail && tail.length) {
    logEl.textContent = tail;
    logEl.classList.add('visible');
  } else {
    logEl.textContent = '';
    logEl.classList.remove('visible');
  }
}

function lastMeaningfulLines(log, n) {
  if (!log) return '';
  const lines = log.split('\n').map(s => s.trimEnd()).filter(s => s.length > 0);
  return lines.slice(-n).join('\n');
}

async function start() {
  const url = document.getElementById('url').value.trim();
  if (!url) return;
  showStatusBlock();
  if (url.includes('open.spotify.com') || url.includes('spotify.com/')) {
    document.getElementById('type').value = 'spotify';
    syncScOptions();
  }
  if (url.includes('music.apple.com/')) {
    document.getElementById('type').value = 'apple_music';
    syncScOptions();
  }
  const type = document.getElementById('type').value;
  const scQuality = document.getElementById('scQuality').value;
  const scPlaylist = document.getElementById('scPlaylist').checked;
  renderPhase('Starting…', '', '');
  document.getElementById('meta').textContent = '';
  setStatus('queued');
  let res;
  try {
    res = await fetch('/start', {
      method: 'POST',
      headers: {'Content-Type':'application/json'},
      body: JSON.stringify({
        url, type,
        sc_quality: scQuality, sc_playlist: scPlaylist,
        token: localStorage.getItem('access_token') || undefined
      })
    });
  } catch (e) {
    renderPhase('Could not reach server', '', 'Check your internet connection and try again.');
    setStatus('error');
    return;
  }
  if (!res.ok) {
    const err = await res.json().catch(() => ({}));
    if (err.paused) {
      checkPaused();
      renderPhase('Service paused', '', 'The downloader is paused for maintenance. Purchase or enter an access token to continue.');
      setStatus('error');
      return;
    }
    renderPhase('Couldn’t start download', '', err.error || ('Server returned HTTP ' + res.status));
    setStatus('error');
    return;
  }
  const data = await res.json();
  if (data.token_remaining !== undefined) {
    showTokenUnlocked(data.token_remaining);
    if (data.token_remaining <= 0) {
      localStorage.removeItem('access_token');
      _tokenUnlocked = false;
    }
  }
  currentJob = data.job_id;
  _pollFailCount = 0;
  document.getElementById('cancelBtn').style.display = 'inline-block';
  poll();
}

let _pollFailCount = 0;

async function poll() {
  if (!currentJob) return;
  const jobAtRequest = currentJob;
  let data;
  try {
    const res = await fetch('/status/' + currentJob);
    if (!res.ok) throw new Error('HTTP ' + res.status);
    data = await res.json();
    _pollFailCount = 0;
  } catch (e) {
    _pollFailCount++;
    if (jobAtRequest !== currentJob) return;
    if (_pollFailCount >= 5) {
      renderPhase('Lost connection', '', 'We couldn’t reach the server after several tries. Refresh the page to check the job.');
      setStatus('error');
      return;
    }
    renderPhase('Reconnecting…', 'Attempt ' + _pollFailCount + '/5', '');
    const backoff = Math.min(5000, 500 * Math.pow(2, _pollFailCount));
    setTimeout(poll, backoff);
    return;
  }
  const phase = data.phase || (data.status === 'queued' ? 'Queued' : (data.status === 'running' ? 'Working…' : (data.status || '')));
  const note = data.phase_note || '';
  const errMsg = (data.status === 'error') ? (data.error_message || '') : '';
  const rawTail = lastMeaningfulLines(data.log || '', 3);
  renderPhase(phase, note || errMsg, rawTail);
  setStatus(data.status);
  updateProgress(data.status, data.log || '', data);
  if ((data.type === 'spotify' || data.type === 'apple_music') && data.total_items > 0) {
    const done = data.current_index || 0;
    const tot = data.total_items;
    const n = (data.output_paths || []).length;
    let meta = done + '/' + tot + ' tracks';
    if (data.status === 'done' && n > 0) {
      meta += ' — <a href="/download/' + currentJob + '" target="_blank">Download ZIP</a>';
    }
    meta += ' | <a href="/job-log/' + currentJob + '?tail=200" target="_blank">View log</a>';
    document.getElementById('meta').innerHTML = meta;
  } else if (data.output_paths && data.output_paths.length > 1) {
    const n = data.output_paths.length;
    document.getElementById('meta').innerHTML =
      n + ' files — <a href="/download/' + currentJob + '" target="_blank">Download ZIP</a>'
      + ' | <a href="/job-log/' + currentJob + '?tail=200" target="_blank">View full log</a>';
  } else if (data.file || data.output_path) {
    const name = data.file || data.output_path.split('/').pop();
    document.getElementById('meta').innerHTML =
      'File: <a href="/download/' + currentJob + '" target="_blank">' + escHtml(name) + '</a>'
      + ' | <a href="/job-log/' + currentJob + '?tail=200" target="_blank">View full log</a>';
  }
  if (data.status === 'done') {
    document.getElementById('cancelBtn').style.display = 'none';
    showDlModal(data);
    setTimeout(resetUI, 1500);
    return;
  }
  if (data.status === 'error' || data.status === 'cancelled') {
    document.getElementById('cancelBtn').style.display = 'none';
    return;
  }
  setTimeout(poll, 700);
}

function extractPercent(log) {
  const lines = log.split('\n');
  for (let i = lines.length - 1; i >= 0; i--) {
    const m = lines[i].match(/\[download\]\s+([\d.]+)%/);
    if (m) return parseFloat(m[1]);
  }
  return null;
}

function updateProgress(status, log, data) {
  data = data || {};
  const wrap = document.getElementById('progressWrap');
  const bar = document.getElementById('progressBar');
  const text = document.getElementById('progressText');
  const label = document.getElementById('progressLabel');
  if (status === 'queued') {
    wrap.style.display = 'block';
    bar.className = 'indeterminate';
    bar.style.width = '';
    label.textContent = '';
    const pos = data.queue_position != null ? data.queue_position + 1 : null;
    const qLen = data.queue_length || 0;
    let qText = 'Waiting in queue…';
    if (pos != null) qText = 'Queue position: ' + pos + ' of ' + qLen;
    if (data.active_count > 0) qText += ' · ' + data.active_count + ' downloading now';
    text.textContent = qText;
  } else if (status === 'running') {
    wrap.style.display = 'block';
    if (data && (data.type === 'spotify' || data.type === 'apple_music') && data.total_items > 0) {
      const pct = data.progress_pct || 0;
      const cur = (data.current_index || 0) + 1;
      const tot = data.total_items;
      bar.className = '';
      bar.style.width = pct + '%';
      label.textContent = pct > 8 ? Math.round(pct) + '%' : '';
      text.textContent = cur + ' / ' + tot + ' tracks';
    } else {
      const pct = extractPercent(log);
      if (pct !== null) {
        bar.className = '';
        bar.style.width = pct + '%';
        label.textContent = pct > 8 ? pct.toFixed(1) + '%' : '';
        text.textContent = pct.toFixed(1) + '% downloaded';
      } else {
        bar.className = 'indeterminate';
        bar.style.width = '';
        label.textContent = '';
        text.textContent = 'Processing…';
      }
    }
  } else if (status === 'done') {
    wrap.style.display = 'block';
    bar.className = '';
    bar.style.width = '100%';
    label.textContent = '100%';
    bar.style.boxShadow = '0 0 16px rgba(72,199,142,0.4)';
    bar.style.background = 'linear-gradient(90deg, #48c78e, #3ab882)';
    text.textContent = 'Complete';
  } else {
    wrap.style.display = 'none';
    bar.className = '';
    bar.style.width = '0%';
    bar.style.boxShadow = '';
    bar.style.background = '';
    label.textContent = '';
    text.textContent = '';
  }
}

function showDlModal(data) {
  const modal = document.getElementById('dlModal');
  const title = document.getElementById('dlModalTitle');
  const sub = document.getElementById('dlModalSub');
  const btn = document.getElementById('dlModalBtn');
  const multi = data.output_paths && data.output_paths.length > 1;
  if (multi) {
    const paths = data.output_paths;
    const stem = (paths[0].split('/').pop() || '').replace(/\.[^.]+$/, '').trim();
    title.textContent = stem + (paths.length > 1 ? ' + ' + (paths.length - 1) + ' more' : '');
    sub.textContent = paths.length + ' files — zipped together';
    btn.textContent = ' Download ZIP';
    btn.href = '/download/' + currentJob;
  } else {
    const name = data.file || (data.output_path ? data.output_path.split('/').pop() : 'file');
    title.textContent = name;
    sub.textContent = (data.type || 'video').toUpperCase();
    btn.innerHTML = '<svg width="16" height="16" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 18h16" stroke="#fff" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg> Download';
    btn.href = '/download/' + currentJob;
  }
  modal.style.display = 'flex';
}

function closeDlModal() {
  document.getElementById('dlModal').style.display = 'none';
}
document.getElementById('dlModal').addEventListener('click', function(e) {
  if (e.target === this) closeDlModal();
});

function resetUI() {
  currentJob = null;
  _pollFailCount = 0;
  document.getElementById('url').value = '';
  renderPhase('Idle…', '', '');
  document.getElementById('meta').innerHTML = '';
  document.getElementById('progressWrap').style.display = 'none';
  const rBar = document.getElementById('progressBar');
  rBar.style.width = '0%';
  rBar.style.boxShadow = '';
  rBar.style.background = '';
  rBar.className = '';
  document.getElementById('progressLabel').textContent = '';
  document.getElementById('progressText').textContent = '';
  setStatus('idle');
  hideStatusBlock();
}

function setStatus(status) {
  const pill = document.getElementById('statusPill');
  const pos = document.getElementById('queuePos');
  pill.textContent = status || 'idle';
  const colors = {
    queued:    ['rgba(191,155,58,0.15)',  '#bf9b3a'],
    running:   ['rgba(219,82,166,0.15)',  '#db52a6'],
    done:      ['rgba(72,199,142,0.15)',  '#48c78e'],
    error:     ['rgba(255,107,107,0.15)', '#ff6b6b'],
    cancelled: ['#252323',               '#555'],
  };
  const [bg, color] = colors[status] || ['#252323', '#555'];
  pill.style.background = bg;
  pill.style.color = color;
  pos.textContent = '';
}

async function cancel() {
  if (!currentJob) return;
  await fetch('/cancel', {
    method: 'POST',
    headers: {'Content-Type':'application/json'},
    body: JSON.stringify({job_id: currentJob})
  });
  poll();
}
</script>
</body>
</html>
"""

_LEGAL_PAGE_TEMPLATE = """<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="theme-color" content="#1a1818">
  <title>{{ page_title }} · +downloads</title>
  <meta name="description" content="{{ meta_desc }}">
  <link rel="canonical" href="{{ canonical }}">
  <meta name="robots" content="index, follow">
  <meta property="og:type" content="website">
  <meta property="og:site_name" content="+downloads">
  <meta property="og:title" content="{{ page_title }} · +downloads">
  <meta property="og:description" content="{{ meta_desc }}">
  <meta property="og:url" content="{{ canonical }}">
  <meta property="og:image" content="https://digitaldownloads.space/static/og-image.png">
  <link rel="icon" type="image/svg+xml" href="/static/favicon.svg">
  <link rel="icon" type="image/png" sizes="64x64" href="/static/favicon.png">
  <link rel="apple-touch-icon" href="/static/icon-192.png">
  <style>
    *, *::before, *::after { box-sizing: border-box; margin: 0; padding: 0; }
    body {
      font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
      background: #1a1818; color: #f0eef0; min-height: 100vh; line-height: 1.6;
    }
    .header {
      background: #242222; border-bottom: 1px solid #2e2c2c;
      padding: 0 32px; height: 62px; display: flex; align-items: center; gap: 12px;
    }
    .logo { font-size: 24px; font-weight: 800; color: #db52a6; letter-spacing: -0.5px; text-decoration: none; white-space: nowrap; }
    .logo .lo-prefix { color: #f0eef0; font-weight: 700; margin-right: 4px; }
    .header a.logo:hover { color: #c9479a; }
    .header a.logo:hover .lo-prefix { color: #f0eef0; }
    .legal-wrap { max-width: 720px; margin: 0 auto; padding: 36px 24px 80px; }
    h1 { font-size: 28px; font-weight: 800; color: #f0eef0; margin-bottom: 6px; letter-spacing: -0.4px; }
    .updated { font-size: 12px; color: #666; margin-bottom: 28px;
      text-transform: uppercase; letter-spacing: 0.08em; }
    h2 { font-size: 17px; font-weight: 700; color: #db52a6; margin: 28px 0 8px; }
    h3 { font-size: 14px; font-weight: 700; color: #bf9b3a; margin: 18px 0 4px; }
    p, li { font-size: 14px; color: #c8c4c8; margin-bottom: 12px; }
    ul, ol { padding-left: 22px; margin-bottom: 12px; }
    li { margin-bottom: 6px; }
    strong { color: #f0eef0; font-weight: 600; }
    a { color: #bf9b3a; }
    a:hover { color: #d6b34d; }
    .callout {
      background: rgba(191,155,58,0.07); border: 1px solid rgba(191,155,58,0.18);
      border-radius: 10px; padding: 14px 16px; font-size: 13px; color: #c8c4c8;
      margin: 16px 0;
    }
    .nav-back {
      display: inline-block; margin-top: 36px; padding: 10px 18px;
      background: #242222; border: 1px solid #353333; border-radius: 10px;
      color: #f0eef0; text-decoration: none; font-size: 13px;
    }
    .nav-back:hover { background: #2e2c2c; color: #db52a6; border-color: #db52a6; }
    footer { text-align: center; padding: 22px 16px; font-size: 12px; color: #555; }
    footer a { color: #555; text-decoration: underline; text-underline-offset: 3px; }
    footer .sep { margin: 0 8px; color: #3a3838; }
  </style>
</head>
<body>
  <div class="header">
    <a class="logo" href="/"><span class="lo-prefix">digital</span>+downloads</a>
  </div>
  <main class="legal-wrap">
    <h1>{{ page_title }}</h1>
    <div class="updated">Last updated: {{ updated }}</div>
    {{ body|safe }}
    <a class="nav-back" href="/">← Back to +downloads</a>
  </main>
  <footer>
    <a href="/terms">Terms of Service</a>
    <span class="sep">·</span>
    <a href="/privacy">Privacy Policy</a>
    <span class="sep">·</span>
    <a href="/troubleshooting">Troubleshooting</a>
  </footer>
</body>
</html>
"""

_PRIVACY_BODY = """
<p><strong>+downloads</strong> is operated as a personal-use service at <a href="https://digitaldownloads.space">digitaldownloads.space</a>, with a companion iOS app distributed through the Apple App Store. This Privacy Policy describes what information we receive, how it is used, and the choices you have.</p>

<div class="callout">We do not sell, rent, or share personal information with advertisers or data brokers. We do not run user-tracking analytics. Aside from anonymous server logs and standard ad serving, the service is designed to operate without collecting identifying data.</div>

<h2>1. Information We Collect</h2>

<h3>Web service (digitaldownloads.space)</h3>
<ul>
  <li><strong>Submitted URLs.</strong> When you paste a URL to download, that URL is processed by the server and the corresponding media is fetched on your behalf. URLs are kept in a short-lived job queue and recent-history list while a download is active.</li>
  <li><strong>Generated files.</strong> Audio and video files produced by your downloads are stored temporarily on the server so you can retrieve them, then automatically removed.</li>
  <li><strong>Server logs.</strong> Standard web server logs may record IP address, user agent, request path, and timestamps for security and abuse prevention. Logs are rotated and not used to build user profiles.</li>
  <li><strong>Cookies.</strong> The site uses functional cookies only (e.g., to remember UI preferences and to maintain your session for the duration of an active download). No cross-site tracking cookies are set by us.</li>
  <li><strong>Advertising.</strong> The site loads Google AdSense scripts. Google may use cookies and similar technologies to serve ads; please refer to <a href="https://policies.google.com/technologies/ads">Google's Ads policy</a> for details. You can opt out of personalized ads at <a href="https://www.google.com/settings/ads">google.com/settings/ads</a>.</li>
  <li><strong>Free-trial email.</strong> To download the free trial of the desktop app, you provide an email address. That address is added to our mailing list, operated by <a href="https://kit.com">Kit</a> (formerly ConvertKit), so we can let you know when a new version of the app is available. Providing an email is required only for the free trial; you can unsubscribe at any time using the link in any email we send.</li>
</ul>

<h3>iOS app (+downloads)</h3>
<ul>
  <li><strong>Local files.</strong> The app reads audio and video files from a folder you explicitly choose with the iOS file picker. The files themselves are never transmitted to us.</li>
  <li><strong>iCloud Drive (optional).</strong> If the folder you choose lives in iCloud Drive, files that are not yet downloaded to your device are fetched on demand by Apple's iCloud Drive service when you press play. iCloud Drive operates directly between your device and Apple under Apple's privacy policy.</li>
  <li><strong>Apple Music library.</strong> If you choose to connect Apple Music, the app uses Apple's MusicKit framework to read your library and play tracks. A copy of your library's track metadata is kept locally on your device so the app opens quickly; that cache is deleted when you tap Disconnect in Settings.</li>
  <li><strong>Favorites and playlists.</strong> Your favorites and playlists are stored in your private iCloud Key-Value Store so they sync between your own devices. We never see this data.</li>
  <li><strong>Diagnostics.</strong> Crash and performance diagnostics are produced on-device by Apple's MetricKit framework and saved locally for your reference. Nothing is uploaded to us.</li>
  <li><strong>Wi-Fi desktop sync (optional).</strong> The app can pair with the +downloads desktop application over your local network using Apple's Bonjour service discovery and a PIN-gated HTTP connection. Audio and video files transfer directly between your device and your desktop computer; the data does not pass through any server we operate.</li>
  <li><strong>Track identification (optional, AcoustID).</strong> When you tap "Identify this track" in the tag editor, an acoustic fingerprint of the audio plus its duration is sent to the public <a href="https://acoustid.org">AcoustID</a> service to look up the recording. The fingerprint is derived from the audio content; the audio file itself is not uploaded. AcoustID may log requests; see their site for details.</li>
  <li><strong>Lyrics (optional, LRClib).</strong> When you open the lyrics view for a track, the artist name, track title, album, and duration are sent to the public <a href="https://lrclib.net">LRClib</a> service to look up lyrics. LRClib may log requests; see their site for details.</li>
  <li><strong>pCloud (optional).</strong> If you connect a pCloud account in Settings, the app authenticates with pCloud via their hosted sign-in page (OAuth), reads a list of audio files from your pCloud account, and streams playback directly from pCloud when you press play. Your access token is stored only in the iOS Keychain on your device. Your interactions with pCloud are governed by pCloud's own privacy policy.</li>
  <li><strong>Instagram Stories share.</strong> When you tap Share to Instagram Stories from the player, the app generates a share-card image on your device and places it on the iOS system pasteboard for the Instagram app to read. Nothing is sent to a server by us; the handoff happens locally between your device and the Instagram app.</li>
</ul>

<h2>2. How Information Is Used</h2>
<ul>
  <li>To process the downloads and playback you request.</li>
  <li>To deliver completed files back to your browser or device.</li>
  <li>To detect, prevent, and respond to abuse, fraud, or technical issues.</li>
  <li>To comply with legal obligations.</li>
</ul>

<h2>3. Information We Do Not Collect</h2>
<p>We do not collect names, phone numbers, payment information, contacts, microphone input, or camera input. The only personal information we collect is the email address you voluntarily submit to download the free trial, as described above. The iOS app does not include a third-party analytics SDK and does not implement Apple's App Tracking Transparency tracking.</p>

<h2>4. Sharing</h2>
<p>We do not sell or rent personal information. Limited disclosure may occur in the following cases:</p>
<ul>
  <li><strong>Service providers.</strong> Hosting and DNS providers process traffic on our behalf to operate the website.</li>
  <li><strong>Advertising partners.</strong> Google AdSense receives request information necessary to serve ads, as described above.</li>
  <li><strong>Email provider.</strong> Email addresses submitted for the free-trial signup are stored and processed by Kit (ConvertKit), our mailing-list provider, under their own privacy policy.</li>
  <li><strong>Apple platform services.</strong> The iOS app uses MusicKit, MetricKit, iCloud Drive, and iCloud Key-Value Store, which exchange data directly between your device and Apple under Apple's privacy policy.</li>
  <li><strong>Optional third-party services.</strong> When you use the iOS app's optional features for track identification (AcoustID), lyrics (LRClib), or pCloud playback, your device communicates directly with those services. We do not relay or intermediate that traffic, and each provider's own privacy policy applies to the data they receive.</li>
  <li><strong>Legal compliance.</strong> Information may be disclosed when required by law, subpoena, or to protect rights, safety, or property.</li>
</ul>

<h2>5. Retention</h2>
<ul>
  <li>Downloaded files: removed automatically after a short delivery window, typically within hours.</li>
  <li>Job queue entries: removed when the job completes or is cancelled.</li>
  <li>Server logs: retained for a short period for abuse prevention, then rotated.</li>
  <li>iCloud-synced favorites/playlists: retained on your iCloud account until you remove them.</li>
</ul>

<h2>6. Children's Privacy</h2>
<p>+downloads is not directed to children under 13, and we do not knowingly collect personal information from children. If you believe a child has provided information through the service, please contact us so we can remove it.</p>

<h2>7. International Use</h2>
<p>The service may be accessed from outside the country where it is hosted. By using it you understand that any limited information described above may be processed in jurisdictions with different data protection laws.</p>

<h2>8. Your Choices</h2>
<ul>
  <li>You can stop using the service at any time.</li>
  <li>In iOS Settings, you can revoke Apple Music, location, or iCloud permissions for the app individually.</li>
  <li>You can clear locally saved diagnostic reports from inside the iOS app's Settings screen.</li>
  <li>You can opt out of personalized advertising via Google's controls noted above.</li>
  <li>You can unsubscribe from the free-trial mailing list at any time using the link in any email we send.</li>
</ul>

<h2>9. Security</h2>
<p>We use commercially reasonable technical and organizational measures to protect the service. However, no system is perfectly secure, and we cannot guarantee absolute security of any data transmitted over the internet.</p>

<h2>10. Changes</h2>
<p>This Privacy Policy may be updated from time to time. Material changes will be reflected in the "Last updated" date above. Continued use of the service after a change indicates acceptance of the revised policy.</p>

<h2>11. Contact</h2>
<p>Questions or requests related to this Privacy Policy can be sent through the contact form on <a href="https://digitaldownloads.space">digitaldownloads.space</a>.</p>
"""

_TERMS_BODY = """
<p>These Terms of Service ("Terms") govern your access to and use of <strong>+downloads</strong> at <a href="https://digitaldownloads.space">digitaldownloads.space</a> and the +downloads iOS application (collectively, the "Service"). By using the Service you agree to these Terms in full. If you do not agree, do not use the Service.</p>

<div class="callout">USE AT YOUR OWN RISK. The Service is provided for personal, private use only. You are responsible for ensuring that your use complies with all applicable laws.</div>

<h2>1. The Service</h2>
<p>The web service lets you submit a public media URL and receive back the corresponding audio or video file. The iOS application is a media player that plays files from a folder you choose, songs in your Apple Music library, and live internet radio streams from public directories.</p>

<h2>2. Eligibility</h2>
<p>You must be at least 13 years old, or the minimum age of digital consent in your jurisdiction, to use the Service. By using the Service you represent that you meet this requirement.</p>

<h2>3. Acceptable Use</h2>
<p>You agree not to:</p>
<ul>
  <li>Use the Service to download or distribute content you do not have the right to download or distribute, including copyrighted material without authorization.</li>
  <li>Circumvent technical protection measures or terms of any third-party platform.</li>
  <li>Use the Service to harass, defame, or harm any person.</li>
  <li>Submit automated, abusive, or excessive requests, or otherwise attempt to overload the Service.</li>
  <li>Reverse engineer, decompile, or attempt to extract source code, except to the extent expressly permitted by law.</li>
  <li>Use the Service in violation of any applicable law, regulation, or third-party terms.</li>
</ul>

<h2>4. Your Responsibility for Content</h2>
<p>You are solely responsible for the URLs you submit and any media you download, store, share, or play through the Service. Downloading copyrighted material without authorization may be illegal in your jurisdiction. The operator does not review submitted URLs and does not condone or encourage any unlawful activity.</p>

<h2>5. Third-Party Platforms and Trademarks</h2>
<p>The Service is not affiliated with, endorsed by, or sponsored by YouTube, Google, SoundCloud, Spotify, Apple, Bandcamp, radio-browser.info, or any other third-party service. All trademarks and source platforms remain the property of their respective owners. Any references to such platforms are nominative only.</p>

<h2>6. Intellectual Property</h2>
<p>The Service, including its software, design, and branding, is owned by the operator and protected by intellectual property laws. You are granted a limited, non-exclusive, non-transferable, revocable license to use the Service for personal, non-commercial purposes consistent with these Terms.</p>

<h2>7. App Store Terms (iOS)</h2>
<p>If you obtain the iOS app through the Apple App Store, you also agree to Apple's Licensed Application End User License Agreement. Apple is not a party to these Terms and is not responsible for the app or any claims relating to it. To the extent there is a conflict between these Terms and Apple's EULA, Apple's EULA will govern, but only to the extent of that conflict.</p>

<h2>8. No Warranty</h2>
<p>THE SERVICE IS PROVIDED "AS IS" AND "AS AVAILABLE" WITHOUT WARRANTIES OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING WITHOUT LIMITATION WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE, NON-INFRINGEMENT, OR UNINTERRUPTED OR ERROR-FREE OPERATION. We make no warranty regarding the accuracy, completeness, reliability, or availability of any download or playback.</p>

<h2>9. Limitation of Liability</h2>
<p>TO THE FULLEST EXTENT PERMITTED BY LAW, IN NO EVENT WILL THE OPERATOR BE LIABLE FOR ANY INDIRECT, INCIDENTAL, SPECIAL, CONSEQUENTIAL, EXEMPLARY, OR PUNITIVE DAMAGES, OR FOR ANY LOSS OF PROFITS, REVENUE, DATA, OR GOODWILL, ARISING OUT OF OR RELATING TO YOUR USE OF OR INABILITY TO USE THE SERVICE, WHETHER BASED ON CONTRACT, TORT, STRICT LIABILITY, OR ANY OTHER LEGAL THEORY, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGES. THE OPERATOR'S TOTAL LIABILITY FOR ANY CLAIM RELATING TO THE SERVICE WILL NOT EXCEED ONE HUNDRED U.S. DOLLARS (US$100).</p>

<h2>10. Indemnification</h2>
<p>You agree to indemnify, defend, and hold harmless the operator and its affiliates from any claims, damages, liabilities, costs, or expenses (including reasonable legal fees) arising out of or related to your use of the Service, your violation of these Terms, or your violation of any law or third-party right.</p>

<h2>11. Termination</h2>
<p>We may suspend or terminate your access to the Service at any time, with or without notice, for any reason, including suspected violation of these Terms. You may stop using the Service at any time. Sections that by their nature should survive termination will survive.</p>

<h2>12. Changes</h2>
<p>We may modify these Terms at any time. Material changes will be reflected in the "Last updated" date above. Continued use of the Service after a change constitutes acceptance of the revised Terms.</p>

<h2>13. Governing Law and Disputes</h2>
<p>These Terms are governed by the laws of the United States and the State of California, without regard to conflict-of-laws principles. Any dispute arising out of or relating to these Terms or the Service will be brought in the state or federal courts located in California, and you consent to the personal jurisdiction of those courts.</p>

<h2>14. Severability</h2>
<p>If any provision of these Terms is held unenforceable, the remaining provisions will remain in full force and effect, and the unenforceable provision will be modified only to the extent necessary to make it enforceable.</p>

<h2>15. Contact</h2>
<p>Questions about these Terms can be sent through the contact form on <a href="https://digitaldownloads.space">digitaldownloads.space</a>.</p>
"""

_LEGAL_LAST_UPDATED = "May 21, 2026"

# Troubleshooting page body. Renders inside _LEGAL_PAGE_TEMPLATE (same dark
# header/footer chrome as /privacy and /terms). Plain-language instructions
# aimed at users with no terminal experience — explicitly covers the
# trial→full upgrade case that bit our first paying customer in early June
# 2026 (the trial app stays running on port 5055, full app silently delegates
# to it). v3.0.1 of the desktop app fixes this automatically, but anyone on a
# pre-3.0.1 trial still has to close it once by hand.
_TROUBLESHOOTING_LAST_UPDATED = "September 4, 2026"
_TROUBLESHOOTING_BODY = """
<div class="callout">
  <strong>Quick fix:</strong> if you bought the full version but your browser still shows the trial, the trial app is still running in the background. Closing it fully (instructions below) lets the full app take over. The latest +downloads (v3.0.1, June 2026) handles this automatically — these steps are for older installs.
</div>

<h2>"I bought the full version but it still shows the trial"</h2>
<p>This almost always means the free trial app is still running quietly in the background. Both apps use the same address inside your computer to talk to your browser, so until the trial steps out of the way, your browser keeps showing it. The fix takes about 30 seconds.</p>

<h3>How can I tell which one I'm looking at?</h3>
<ul>
  <li>The <strong>trial</strong> version has a pink banner across the top of the page that says <strong>TRIAL EDITION</strong>. The browser tab title says <em>+downloads · Trial Edition</em>.</li>
  <li>The <strong>full</strong> version has no banner. The browser tab title is just <em>+downloads</em>.</li>
</ul>

<h2>Mac &mdash; how to close the trial</h2>
<ol>
  <li>Look at your <strong>Dock</strong> (the row of icons at the bottom of your screen). Find the icon labeled <strong>+downloads Trial</strong>.</li>
  <li><strong>Right-click</strong> it (or hold the <strong>Control</strong> key and click).</li>
  <li>Choose <strong>Quit</strong> from the menu that appears.</li>
  <li>Now open the regular <strong>+downloads</strong> app from your Applications folder — your browser will open onto the full version.</li>
</ol>
<div class="callout"><strong>Important:</strong> just closing the browser tab does <em>not</em> quit the app. You have to use <strong>Quit</strong> from the Dock menu.</div>
<p><strong>If the +downloads Trial icon isn't in the Dock:</strong></p>
<ol>
  <li>Press <strong>Command + Space</strong>, type <strong>Activity Monitor</strong>, hit Return.</li>
  <li>In the search box at the top right, type <strong>+downloads Trial</strong>.</li>
  <li>Click the row that appears, then click the small <strong>X</strong> button at the top-left of the Activity Monitor window and choose <strong>Quit</strong>.</li>
</ol>

<h2>Windows &mdash; how to close the trial</h2>
<ol>
  <li>Press <strong>Ctrl + Shift + Esc</strong> at the same time to open <strong>Task Manager</strong>.</li>
  <li>If you see a small window, click <strong>More details</strong> at the bottom to expand it.</li>
  <li>In the <strong>Processes</strong> tab, scroll down to find <strong>+downloads Trial</strong>.</li>
  <li>Click that row, then click <strong>End task</strong> in the bottom-right corner.</li>
  <li>Now double-click your <strong>+downloads</strong> shortcut (Desktop or Start menu) to launch the full version.</li>
</ol>

<h2>Linux &mdash; how to close the trial</h2>
<ol>
  <li>Open a Terminal window.</li>
  <li>Type the following and press Enter:<br><code>pkill -f '+downloads Trial'</code></li>
  <li>Now launch your full <strong>+downloads</strong> AppImage by double-clicking it (or running it from the terminal).</li>
</ol>

<h2>Mac &mdash; "security wants to use your confidential information stored in Chrome Safe Storage"</h2>
<p>The first time you start a download on a Mac, macOS may pop a system password prompt that says something like:</p>
<blockquote style="border-left:3px solid #2e2c2c;padding:8px 14px;margin:10px 0;color:#c8c4c8;font-size:14px;">&ldquo;security&rdquo; wants to use your confidential information stored in &ldquo;Chrome Safe Storage&rdquo; in your keychain.</blockquote>
<p>This prompt is legitimate &mdash; it's coming from macOS itself, not from a website or anything malicious. <strong>&ldquo;security&rdquo; is the name of Apple's built-in keychain command-line tool</strong> (<code>/usr/bin/security</code>), which ships with every Mac. It is not a sketchy app name.</p>
<p>Here's what's happening: when +downloads runs a download, it reads cookies from your installed browser so it can grab things that require you to be logged in &mdash; your own SoundCloud Go+ tracks, age-gated YouTube videos, members-only content, etc. On macOS, Chrome encrypts its cookies with a key stored in your login keychain under &ldquo;Chrome Safe Storage&rdquo;. To read that key, +downloads asks Apple's <code>security</code> tool, and macOS pops the prompt to ask your permission.</p>
<p>You have three options on that prompt &mdash; any of them is fine:</p>
<ul>
  <li><strong>Allow</strong> &mdash; grants access for that one download.</li>
  <li><strong>Always Allow</strong> &mdash; grants it permanently for +downloads so you never see the prompt again. Recommended if you plan to use the app regularly.</li>
  <li><strong>Deny</strong> &mdash; also fine. Public YouTube videos will still work. Downloads that need a Chrome login (SoundCloud Go+, YouTube age-gated, etc.) may fail.</li>
</ul>
<p>Nothing is uploaded, exfiltrated, or sent off your machine. The cookies are used locally on disk for that download and that's it. +downloads is a fully local app &mdash; the only network traffic it makes is to the sites you're downloading from.</p>

<h2>The app opens then immediately closes</h2>
<p>You double-click +downloads, it bounces once in the Dock or taskbar, and then it disappears &mdash; no window, no error, no crash report. This almost always means an <strong>earlier copy of +downloads is still stuck running in the background</strong>, holding the connection the new one needs. Each time you open the app it hands off to the stuck copy and quietly closes.</p>
<div class="callout"><strong>The permanent fix:</strong> update to the latest +downloads (<strong>v4.3.1 or newer</strong>) &mdash; it clears the stuck copy automatically on launch. Grab it free at <a href="/desktop/update">digitaldownloads.space/desktop/update</a>. You only need the steps below to open the app <em>this</em> time so you can update.</p>

<h3>Easiest fix (any computer)</h3>
<p>Fully <strong>restart your computer</strong>, then open +downloads. Restarting clears the stuck copy, and the app will launch normally.</p>

<h3>Mac &mdash; free it without restarting everything</h3>
<ol>
  <li>Press <strong>Command + Space</strong>, type <strong>Terminal</strong>, and press Return.</li>
  <li>Paste this line and press Return:<br><code>lsof -ti tcp:5055 -sTCP:LISTEN | xargs kill</code></li>
  <li>Open <strong>+downloads</strong> again &mdash; it should launch straight into your browser.</li>
</ol>

<h3>Windows &mdash; free it without restarting</h3>
<ol>
  <li>Press <strong>Ctrl + Shift + Esc</strong> to open <strong>Task Manager</strong> (click <strong>More details</strong> if it's small).</li>
  <li>In the <strong>Processes</strong> tab, find any <strong>+downloads</strong> entry, click it, and click <strong>End task</strong>. Do this for every +downloads row you see.</li>
  <li>Launch your <strong>+downloads</strong> shortcut again.</li>
</ol>

<h3>Linux &mdash; free it without restarting</h3>
<ol>
  <li>Open a Terminal window.</li>
  <li>Type this and press Enter:<br><code>pkill -f '+downloads'</code></li>
  <li>Launch your <strong>+downloads</strong> AppImage again.</li>
</ol>
<p>Once it opens, head to <a href="/desktop/update">the update page</a> and install the latest version so this doesn't happen again.</p>

<h2>Still stuck?</h2>
<p>Email <a href="mailto:digitalsov2026@gmail.com?subject=+downloads%20help">digitalsov2026@gmail.com</a> with a short description of the problem and a screenshot if you can. We answer every email and we're glad to help.</p>
"""


_DESKTOP_REDEEM_HTML = """<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="theme-color" content="#1a1818">
  <title>Your purchase &middot; +downloads</title>
  <meta name="robots" content="noindex, follow">
  <link rel="icon" type="image/svg+xml" href="/static/favicon.svg">
  <link rel="icon" type="image/png" sizes="64x64" href="/static/favicon.png">
  <link rel="apple-touch-icon" href="/static/icon-192.png">
  <style>
    *, *::before, *::after { box-sizing: border-box; margin: 0; padding: 0; }
    body {
      font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
      background: #1a1818; color: #f0eef0; min-height: 100vh;
    }
    .header {
      background: #242222; border-bottom: 1px solid #2e2c2c;
      padding: 0 32px; height: 62px; display: flex; align-items: center; gap: 12px;
    }
    .logo { font-size: 24px; font-weight: 800; color: #db52a6; text-decoration: none; letter-spacing: -0.5px; white-space: nowrap; }
    .logo .lo-prefix { color: #f0eef0; font-weight: 700; margin-right: 4px; }
    .wrap { max-width: 560px; margin: 0 auto; padding: 64px 24px 80px; text-align: center; }
    .icon-badge {
      width: 64px; height: 64px; border-radius: 50%;
      display: flex; align-items: center; justify-content: center; margin: 0 auto 22px;
    }
    .icon-ok { background: rgba(72,199,142,0.12); border: 1px solid rgba(72,199,142,0.30); }
    .icon-err { background: rgba(255,107,107,0.10); border: 1px solid rgba(255,107,107,0.28); }
    h1 { font-size: 28px; font-weight: 800; letter-spacing: -0.6px; margin-bottom: 12px; }
    .sub { font-size: 15px; color: #aaa6aa; line-height: 1.65; margin-bottom: 18px; }
    .sub strong { color: #f0eef0; font-weight: 600; }
    .card {
      background: #242222; border: 1px solid #2e2c2c; border-radius: 14px;
      padding: 18px 22px; margin: 22px auto 0; max-width: 420px; text-align: left;
    }
    .feat { display: flex; align-items: center; gap: 10px; font-size: 14px; color: #c8c4c8; margin: 8px 0; }
    .feat svg { color: #48c78e; flex-shrink: 0; }
    .dl-btns { display: flex; flex-direction: column; gap: 10px; max-width: 340px; margin: 6px auto 0; }
    .dl-btn {
      display: flex; align-items: center; justify-content: center; gap: 9px;
      padding: 14px 20px; border-radius: 12px; font-size: 15px; font-weight: 700;
      text-decoration: none; background: #242222; border: 1px solid #353333; color: #f0eef0;
      transition: border-color 0.15s, transform 0.1s;
    }
    .dl-btn:hover { border-color: #db52a6; }
    .dl-btn:active { transform: scale(0.98); }
    .dl-btn.primary {
      background: linear-gradient(95deg, #db52a6 0%, #c44e9a 100%);
      border-color: transparent; color: #fff; box-shadow: 0 8px 22px rgba(219,82,166,0.26);
    }
    .dl-btn svg { flex-shrink: 0; }
    .spinner {
      width: 42px; height: 42px; margin: 0 auto 22px;
      border: 3px solid #2e2c2c; border-top-color: #db52a6; border-radius: 50%;
      animation: spin 0.8s linear infinite;
    }
    @keyframes spin { to { transform: rotate(360deg); } }
    .helper { font-size: 13px; color: #777; margin-top: 22px; line-height: 1.6; }
    .helper a { color: #bf9b3a; }
    .cros-note {
      max-width: 400px; margin: 16px auto 4px; padding: 12px 14px; text-align: left;
      background: rgba(191,155,58,.08); border: 1px solid rgba(191,155,58,.35);
      border-radius: 10px; font-size: 13px; color: #d8c48a; line-height: 1.6;
    }
    .cros-note a { color: #bf9b3a; }
    .back {
      display: inline-block; margin-top: 30px; padding: 10px 18px;
      background: #242222; border: 1px solid #353333; border-radius: 10px;
      color: #aaa; text-decoration: none; font-size: 13px;
    }
    .back:hover { color: #db52a6; border-color: #db52a6; }
    footer { text-align: center; padding: 22px 16px; font-size: 12px; color: #555; }
    footer a { color: #888; text-decoration: none; }
    footer .sep { margin: 0 8px; color: #3a3838; }
  </style>
</head>
<body>
  <header class="header">
    <a class="logo" href="/"><span class="lo-prefix">digital</span>+downloads</a>
  </header>
  <main class="wrap">
    {% if state == 'confirmed' %}
    <div class="icon-badge icon-ok">
      <svg width="30" height="30" viewBox="0 0 24 24" fill="none"><path d="M5 12l5 5L20 7" stroke="#48c78e" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/></svg>
    </div>
    <h1>Purchase confirmed</h1>
    {% if detected_os == 'cros' %}
    <div class="cros-note">Heads up &mdash; this looks like a <strong>Chromebook</strong>. +downloads is a desktop app for macOS, Windows and Linux, and ChromeOS can't run any of those installers unless the optional <strong>Linux environment</strong> is turned on (Settings &rarr; About ChromeOS &rarr; Linux development environment). Stuck, or bought by mistake? <a href="mailto:digitalsov2026@gmail.com?subject=Chromebook%20help">Email support</a> &mdash; we'll help you get set up or refund you.</div>
    {% endif %}
    {% if builds %}
    <p class="sub">Thanks for buying <strong>+downloads for Desktop</strong>. Pick your platform to download the installer.</p>
    <div class="dl-btns">
      {% for b in builds %}
      <a class="dl-btn {% if b.os == detected_os %}primary{% endif %}" href="/desktop/redeem/download?token={{ token|urlencode }}&amp;os={{ b.os }}">
        <svg width="18" height="18" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 20h16" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg>
        Download for {{ b.label }}
      </a>
      {% endfor %}
    </div>
    <p class="helper">Your purchase works on every platform &mdash; bookmark this link to grab the others or re-download later. The link is also in your confirmation email.</p>
    <p class="helper">Already had the free trial installed? Quit it before opening the full app &mdash; see our <a href="/troubleshooting">quick troubleshooting guide</a>.</p>
    {% else %}
    <p class="sub">Thanks for buying <strong>+downloads for Desktop</strong>. Your installer download link has been emailed to you &mdash; check your inbox (and your spam folder, just in case).</p>
    <p class="helper">Didn't get the email within a few minutes? <a href="mailto:digitalsov2026@gmail.com?subject=Desktop%20installer%20link">Contact support</a> and we'll resend your download link.</p>
    {% endif %}
    {% elif state == 'update' %}
    <div class="icon-badge icon-ok">
      <svg width="30" height="30" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 20h16" stroke="#48c78e" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/></svg>
    </div>
    <h1>Download the latest +downloads</h1>
    {% if detected_os == 'cros' %}
    <div class="cros-note">Heads up &mdash; this looks like a <strong>Chromebook</strong>. +downloads is a desktop app for macOS, Windows and Linux, and ChromeOS can't run any of those installers unless the optional <strong>Linux environment</strong> is turned on (Settings &rarr; About ChromeOS &rarr; Linux development environment). Need a hand? <a href="mailto:digitalsov2026@gmail.com?subject=Chromebook%20help">Email support</a>.</div>
    {% endif %}
    {% if builds %}
    <p class="sub">You're an existing customer &mdash; updates are always free. Pick your platform to grab the newest version.</p>
    <div class="dl-btns">
      {% for b in builds %}
      <a class="dl-btn {% if b.os == detected_os %}primary{% endif %}" href="/desktop/update?os={{ b.os }}">
        <svg width="18" height="18" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 20h16" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg>
        Download for {{ b.label }}
      </a>
      {% endfor %}
    </div>
    <p class="helper">Free updates forever &mdash; bookmark this link or watch your inbox when a new version ships.</p>
    <p class="helper">Trouble installing or switching from the trial? See our <a href="/troubleshooting">troubleshooting guide</a>.</p>
    {% else %}
    <p class="sub">No builds are available right now &mdash; please check back shortly.</p>
    {% endif %}
    {% elif state == 'pending' %}
    <div class="spinner" id="spinner"></div>
    <h1 id="pending-title">Finalizing your purchase</h1>
    <p class="sub" id="pending-sub">This only takes a few seconds &mdash; hang tight while we confirm your payment.</p>
    <p class="helper" id="pending-help"></p>
    {% else %}
    <div class="icon-badge icon-err">
      <svg width="28" height="28" viewBox="0 0 24 24" fill="none"><path d="M12 8v5m0 3.5h.01M10.3 3.86 1.82 18a2 2 0 0 0 1.71 3h16.94a2 2 0 0 0 1.71-3L13.7 3.86a2 2 0 0 0-3.4 0Z" stroke="#ff6b6b" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"/></svg>
    </div>
    <h1>Something's not right</h1>
    <p class="sub">{{ message }}</p>
    <p class="helper">Think this is a mistake? <a href="mailto:digitalsov2026@gmail.com?subject=Desktop%20redeem%20issue">Contact support</a> with the link from your purchase email and we'll sort it out.</p>
    {% endif %}
    <a class="back" href="/">&larr; Back to digitaldownloads.space</a>
  </main>
  <footer>
    <a href="/terms">Terms of Service</a>
    <span class="sep">&middot;</span>
    <a href="/privacy">Privacy Policy</a>
    <span class="sep">&middot;</span>
    <a href="/troubleshooting">Troubleshooting</a>
  </footer>
  {% if state == 'pending' %}
  <script>
    var TOKEN = {{ token|tojson }};
    var deadline = Date.now() + 30000;
    function settle(msg) {
      var sp = document.getElementById('spinner');
      if (sp) { sp.style.display = 'none'; }
      document.getElementById('pending-title').textContent = 'Still processing';
      document.getElementById('pending-sub').textContent = msg;
    }
    function poll() {
      if (Date.now() > deadline) {
        settle('We could not confirm a download for this link yet. If you just purchased, wait a moment and refresh this page. If you have already downloaded +downloads, your purchase is still complete — email digitalsov2026@gmail.com to get the installer again.');
        return;
      }
      fetch('/desktop/redeem/status?token=' + encodeURIComponent(TOKEN))
        .then(function (r) { return r.json(); })
        .then(function (d) {
          if (d.state === 'confirmed' || d.state === 'error') { window.location.reload(); }
          else { setTimeout(poll, 1500); }
        })
        .catch(function () { setTimeout(poll, 1500); });
    }
    setTimeout(poll, 1500);
  </script>
  {% endif %}
</body>
</html>
"""


# Free-trial download page — public, token-less (same access model as
# /desktop/update). Sells the upgrade: trial framing + a prominent buy-page CTA.
_DESKTOP_TRIAL_HTML = """<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="theme-color" content="#1a1818">
  <title>Free YouTube Downloader for Mac &amp; Windows — +downloads</title>
  <meta name="description" content="Try +downloads for Desktop free — a no-cost, YouTube-only edition of the media downloader for macOS, Windows and Linux. Upgrade any time for 1000+ supported sites.">
  <link rel="canonical" href="https://digitaldownloads.space/trial">
  <meta name="robots" content="index, follow, max-image-preview:large">
  <meta property="og:type" content="website">
  <meta property="og:site_name" content="+downloads">
  <meta property="og:title" content="Try +downloads for Desktop — free">
  <meta property="og:description" content="A free, YouTube-only edition of the +downloads desktop app for macOS, Windows and Linux. No payment, no card — just download and go.">
  <meta property="og:url" content="https://digitaldownloads.space/trial">
  <meta property="og:image" content="https://digitaldownloads.space/static/og-image.png">
  <meta property="og:image:width" content="1200">
  <meta property="og:image:height" content="630">
  <meta name="twitter:card" content="summary_large_image">
  <meta name="twitter:title" content="Try +downloads for Desktop — free">
  <meta name="twitter:description" content="A free, YouTube-only edition of the +downloads desktop app for macOS, Windows and Linux.">
  <meta name="twitter:image" content="https://digitaldownloads.space/static/og-image.png">
  <link rel="icon" type="image/svg+xml" href="/static/favicon.svg">
  <link rel="icon" type="image/png" sizes="64x64" href="/static/favicon.png">
  <link rel="apple-touch-icon" href="/static/icon-192.png">
  <style>
    *, *::before, *::after { box-sizing: border-box; margin: 0; padding: 0; }
    body {
      font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
      background: #1a1818; color: #f0eef0; min-height: 100vh;
    }
    .header {
      background: #242222; border-bottom: 1px solid #2e2c2c;
      padding: 0 32px; height: 62px; display: flex; align-items: center; gap: 12px;
    }
    .logo { font-size: 24px; font-weight: 800; color: #db52a6; text-decoration: none; letter-spacing: -0.5px; white-space: nowrap; }
    .logo .lo-prefix { color: #f0eef0; font-weight: 700; margin-right: 4px; }
    .wrap { max-width: 560px; margin: 0 auto; padding: 56px 24px 80px; text-align: center; }
    .badge {
      display: inline-block; font-size: 12px; font-weight: 700; letter-spacing: 0.6px;
      text-transform: uppercase; color: #bf9b3a; background: rgba(191,155,58,0.12);
      border: 1px solid rgba(191,155,58,0.32); border-radius: 999px; padding: 5px 14px; margin-bottom: 18px;
    }
    h1 { font-size: 28px; font-weight: 800; letter-spacing: -0.6px; margin-bottom: 12px; }
    .sub { font-size: 15px; color: #aaa6aa; line-height: 1.65; margin-bottom: 6px; }
    .sub strong { color: #f0eef0; font-weight: 600; }
    .dl-btns { display: flex; flex-direction: column; gap: 10px; max-width: 340px; margin: 24px auto 0; }
    .dl-btn {
      display: flex; align-items: center; justify-content: center; gap: 9px;
      padding: 14px 20px; border-radius: 12px; font-size: 15px; font-weight: 700;
      text-decoration: none; background: #242222; border: 1px solid #353333; color: #f0eef0;
      transition: border-color 0.15s, transform 0.1s;
    }
    .dl-btn:hover { border-color: #db52a6; }
    .dl-btn:active { transform: scale(0.98); }
    .dl-btn.primary {
      background: linear-gradient(95deg, #db52a6 0%, #c44e9a 100%);
      border-color: transparent; color: #fff; box-shadow: 0 8px 22px rgba(219,82,166,0.26);
    }
    .dl-btn svg { flex-shrink: 0; }
    .gate { display: flex; flex-direction: column; gap: 10px; max-width: 340px; margin: 24px auto 0; }
    .gate input {
      width: 100%; padding: 13px 16px; border-radius: 11px; font-size: 15px;
      background: #1f1d1d; border: 1px solid #353333; color: #f0eef0; outline: none;
      transition: border-color 0.15s;
    }
    .gate input::placeholder { color: #6c686c; }
    .gate input:focus { border-color: #db52a6; }
    .gate button {
      padding: 14px 20px; border-radius: 12px; font-size: 15px; font-weight: 800;
      border: none; cursor: pointer; color: #fff;
      background: linear-gradient(95deg, #db52a6 0%, #c44e9a 100%);
      box-shadow: 0 8px 22px rgba(219,82,166,0.26); transition: transform 0.1s;
    }
    .gate button:active { transform: scale(0.98); }
    .gate-note { font-size: 12px; color: #777; line-height: 1.5; }
    .gate-err { font-size: 13px; color: #ff6b6b; font-weight: 600; }
    .limits {
      background: #242222; border: 1px solid #2e2c2c; border-radius: 14px;
      padding: 16px 20px; margin: 26px auto 0; max-width: 420px; text-align: left;
    }
    .limits .lt { font-size: 13px; font-weight: 700; color: #f0eef0; margin-bottom: 8px; }
    .limit { display: flex; align-items: flex-start; gap: 9px; font-size: 13.5px; color: #c8c4c8; margin: 6px 0; line-height: 1.5; }
    .limit svg { flex-shrink: 0; margin-top: 2px; }
    .limit strong { color: #f0eef0; font-weight: 600; }
    .upgrade {
      background: linear-gradient(160deg, #2a2026 0%, #242222 100%);
      border: 1px solid #3a2e36; border-radius: 16px;
      padding: 24px 22px; margin: 30px auto 0; max-width: 440px;
    }
    .upgrade h2 { font-size: 19px; font-weight: 800; letter-spacing: -0.3px; margin-bottom: 8px; }
    .upgrade p { font-size: 14px; color: #aaa6aa; line-height: 1.6; margin-bottom: 16px; }
    .btn-buy {
      display: inline-flex; align-items: center; justify-content: center; gap: 8px;
      padding: 14px 26px; border-radius: 12px; font-size: 15px; font-weight: 800;
      text-decoration: none; background: linear-gradient(95deg, #db52a6 0%, #c44e9a 100%);
      color: #fff; box-shadow: 0 8px 22px rgba(219,82,166,0.30);
      transition: transform 0.1s;
    }
    .btn-buy:active { transform: scale(0.98); }
    .upgrade .price { font-size: 13px; color: #777; margin-top: 12px; }
    .helper { font-size: 13px; color: #777; margin-top: 24px; line-height: 1.6; }
    .helper a { color: #bf9b3a; }
    .cros-note {
      max-width: 400px; margin: 16px auto 4px; padding: 12px 14px; text-align: left;
      background: rgba(191,155,58,.08); border: 1px solid rgba(191,155,58,.35);
      border-radius: 10px; font-size: 13px; color: #d8c48a; line-height: 1.6;
    }
    .cros-note a { color: #bf9b3a; }
    .back {
      display: inline-block; margin-top: 28px; padding: 10px 18px;
      background: #242222; border: 1px solid #353333; border-radius: 10px;
      color: #aaa; text-decoration: none; font-size: 13px;
    }
    .back:hover { color: #db52a6; border-color: #db52a6; }
    footer { text-align: center; padding: 22px 16px; font-size: 12px; color: #555; }
    footer a { color: #888; text-decoration: none; }
    footer .sep { margin: 0 8px; color: #3a3838; }
  </style>
</head>
<body>
  <header class="header">
    <a class="logo" href="/"><span class="lo-prefix">digital</span>+downloads</a>
  </header>
  <main class="wrap">
    <span class="badge">Free Trial</span>
    <h1>Try +downloads for Desktop &mdash; free</h1>
    {% if detected_os == 'cros' %}
    <div class="cros-note">Heads up &mdash; this looks like a <strong>Chromebook</strong>. +downloads is a desktop app for macOS, Windows and Linux, and ChromeOS can't run any of those installers unless the optional <strong>Linux environment</strong> is turned on (Settings &rarr; About ChromeOS &rarr; Linux development environment).</div>
    {% endif %}
    {% if unlocked and builds %}
    <p class="sub">You're in &mdash; the free trial downloads from <strong>YouTube</strong> at no cost. Pick your platform to get started.</p>
    <div class="dl-btns">
      {% for b in builds %}
      <a class="dl-btn {% if b.os == detected_os %}primary{% endif %}" href="/trial?os={{ b.os }}">
        <svg width="18" height="18" viewBox="0 0 24 24" fill="none"><path d="M12 4v12m0 0l-4-4m4 4l4-4M4 20h16" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg>
        Download for {{ b.label }}
      </a>
      {% endfor %}
    </div>
    {% elif unlocked and not builds %}
    <p class="sub">The free trial installer isn't available right now &mdash; please check back shortly.</p>
    {% else %}
    <p class="sub">A free, <strong>YouTube-only</strong> taste of the desktop app. Enter your email and we'll unlock the download.</p>
    <form class="gate" method="post" action="/trial/unlock">
      <input type="email" name="email" placeholder="you@example.com" required autocomplete="email" autofocus>
      <button type="submit">Get the free trial &rarr;</button>
      {% if error %}<div class="gate-err">Please enter a valid email address.</div>{% endif %}
      <div class="gate-note">We'll email you when a new version ships. No spam &mdash; unsubscribe anytime.</div>
    </form>
    {% endif %}
    <div class="limits">
      <div class="lt">Free trial &mdash; what to expect</div>
      <div class="limit">
        <svg width="16" height="16" viewBox="0 0 24 24" fill="none"><path d="M5 12l5 5L20 7" stroke="#48c78e" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/></svg>
        <span>Download video &amp; audio from <strong>YouTube</strong></span>
      </div>
      <div class="limit">
        <svg width="16" height="16" viewBox="0 0 24 24" fill="none"><path d="M18 6 6 18M6 6l12 12" stroke="#ff6b6b" stroke-width="2.2" stroke-linecap="round"/></svg>
        <span>YouTube only &mdash; SoundCloud, Spotify &amp; Apple Music need the full app</span>
      </div>
      <div class="limit">
        <svg width="16" height="16" viewBox="0 0 24 24" fill="none"><circle cx="12" cy="12" r="9" stroke="#bf9b3a" stroke-width="2"/><path d="M12 7.5v5l3.5 2" stroke="#bf9b3a" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg>
        <span>Works for <strong>7 days</strong> from first launch</span>
      </div>
      <div class="limit">
        <svg width="16" height="16" viewBox="0 0 24 24" fill="none"><path d="M5 19V11M12 19V5M19 19v-7" stroke="#bf9b3a" stroke-width="2.2" stroke-linecap="round"/></svg>
        <span>Up to <strong>5 downloads per day</strong></span>
      </div>
    </div>
    <div class="upgrade">
      <h2>Want every supported site?</h2>
      <p>The full +downloads desktop app unlocks every supported site &mdash; no 7-day limit, no daily cap, plus auto-tagging, organizing &amp; iOS sync. One payment, free updates forever.</p>
      <a class="btn-buy" href="/?ref=trial-page">Get the full app &rarr;</a>
      <div class="price">One-time purchase &middot; works on macOS, Windows &amp; Linux</div>
    </div>
    <p class="helper">The trial is free to download and share. Bookmark this page to grab it again later.</p>
    <a class="back" href="/">&larr; Back to digitaldownloads.space</a>
  </main>
  <footer>
    <a href="/terms">Terms of Service</a>
    <span class="sep">&middot;</span>
    <a href="/privacy">Privacy Policy</a>
    <span class="sep">&middot;</span>
    <a href="/troubleshooting">Troubleshooting</a>
  </footer>
</body>
</html>
"""


def is_valid_url(url: str) -> bool:
    if not url:
        return False
    try:
        parsed = urlparse(url)
    except Exception:
        return False
    if parsed.scheme not in {"http", "https"} or not parsed.netloc:
        return False
    hostname = (parsed.hostname or "").strip("[]")
    if not hostname:
        return False
    try:
        infos = socket.getaddrinfo(hostname, None)
        for _, _, _, _, sockaddr in infos:
            ip = ipaddress.ip_address(sockaddr[0])
            if not ip.is_global:
                return False
    except (socket.gaierror, ValueError, OSError):
        return False
    return True

def detect_soundcloud(url: str) -> bool:
    try:
        host = urlparse(url).hostname or ""
    except Exception:
        return False
    host = host.lower()
    return "soundcloud.com" in host or "on.soundcloud.com" in host

def prune_jobs():
    """Remove finished jobs older than TTL to keep memory bounded."""
    cutoff = datetime.utcnow() - timedelta(seconds=JOB_TTL_SECONDS)
    with jobs_lock:
        old_ids = [
            jid for jid, meta in jobs.items()
            if meta.get("finished_at") and meta["finished_at"] < cutoff
        ]
        for jid in old_ids:
            jobs.pop(jid, None)

def queue_position(job_id: str):
    with queue_cv:
        for idx, jid in enumerate(job_queue):
            if jid == job_id:
                return idx
    return None

def dispatcher():
    while True:
        with queue_cv:
            while not job_queue:
                queue_cv.wait()
            job_id = None
        # wait for available slot
        if not job_sema.acquire(blocking=False):
            time.sleep(0.1)
            continue
        with queue_cv:
            if job_queue:
                job_id = job_queue.popleft()
            else:
                job_sema.release()
                continue
        threading.Thread(target=run_job, args=(job_id,), daemon=True).start()

def cleanup_worker():
    while True:
        time.sleep(30)

        # File TTL: delete downloaded files first so job metadata still points at them
        if FILE_TTL_DAYS > 0:
            file_cutoff = datetime.utcnow() - timedelta(days=FILE_TTL_DAYS)
            with jobs_lock:
                snapshot = list(jobs.values())
            for job in snapshot:
                finished = job.get("finished_at")
                if finished and finished < file_cutoff:
                    for p in (job.get("output_paths") or [job.get("output_path")]):
                        if p and os.path.exists(p):
                            try:
                                os.remove(p)
                            except OSError:
                                pass

            # Orphan sweep: any file in DOWNLOAD_DIR older than TTL, regardless of jobs state
            ttl_seconds = FILE_TTL_DAYS * 86400
            now_ts = time.time()
            for root, _dirs, files in os.walk(DOWNLOAD_DIR):
                for name in files:
                    fp = os.path.join(root, name)
                    try:
                        if now_ts - os.path.getmtime(fp) > ttl_seconds:
                            os.remove(fp)
                    except OSError:
                        pass

        # Job TTL: prune expired job records
        cutoff = datetime.utcnow() - timedelta(seconds=JOB_TTL_SECONDS)
        removed = False
        with jobs_lock:
            expired = [jid for jid, meta in jobs.items() if meta.get("finished_at") and meta["finished_at"] < cutoff]
            for jid in expired:
                jobs.pop(jid, None)
                removed = True
        for jid in expired:
            try:
                job_log_path(jid).unlink(missing_ok=True)
            except Exception:
                pass
        if removed:
            save_jobs()

        # Sweep stale IP tracking entries (#14)
        with _ip_lock:
            stale_ips = [ip for ip, ts in _ip_recent.items() if not ts or ts[-1] < time.time() - 3600]
            for ip in stale_ips:
                _ip_recent.pop(ip, None)
                _ip_jobs_active.pop(ip, None)
        with _global_rate_lock:
            stale_gr = [ip for ip, ts in _global_rate.items() if not ts or ts[-1] < time.time() - 120]
            for ip in stale_gr:
                _global_rate.pop(ip, None)

        # Clean empty subdirectories (#15)
        if FILE_TTL_DAYS > 0:
            for root, dirs, files in os.walk(DOWNLOAD_DIR, topdown=False):
                if root != DOWNLOAD_DIR and not os.listdir(root):
                    try:
                        os.rmdir(root)
                    except OSError:
                        pass

        # Drop page-view rows past the retention window
        _prune_pageviews()

def load_history() -> list:
    if not HISTORY_PATH.exists():
        return []
    try:
        with HISTORY_PATH.open("r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return []

def append_history(record: dict):
    with history_lock:
        items = load_history()
        items.append(record)
        # cap to last 500
        items = items[-500:]
        try:
            with HISTORY_PATH.open("w", encoding="utf-8") as f:
                json.dump(items, f, indent=2)
        except Exception:
            pass

def load_jobs() -> dict:
    if not JOBS_PATH.exists():
        return {}
    try:
        with JOBS_PATH.open("r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}

def save_jobs():
    with jobs_lock:
        meta = {jid: {k: v for k, v in data.items() if k != "log"} for jid, data in jobs.items()}
    try:
        with JOBS_PATH.open("w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2, default=str)
    except Exception:
        pass

def job_log_path(job_id: str) -> Path:
    return LOG_DIR / f"{job_id}.log"


# ---- Phase detection & error classification ----
# Each yt-dlp stdout line is mapped to a short high-level phase shown to users.
_PHASE_PATTERNS = [
    (re.compile(r'Downloading webpage|Downloading API JSON|Downloading tweet', re.I), "Resolving URL"),
    (re.compile(r'Downloading (?:JSON metadata|m3u8 information|MPD manifest|player|signature|playlist)', re.I), "Fetching metadata"),
    (re.compile(r'\[download\] Destination:'), "Downloading"),
    (re.compile(r'\[download\]\s+\d'), "Downloading"),
    (re.compile(r'\[Merger\]|Merging formats'), "Merging video + audio"),
    (re.compile(r'\[ExtractAudio\]|\[ffmpeg\] Destination'), "Converting audio"),
    (re.compile(r'\[EmbedThumbnail\]|\[Metadata\]|\[ThumbnailsConvertor\]'), "Finalizing"),
]

def _detect_phase(line: str):
    for pat, phase in _PHASE_PATTERNS:
        if pat.search(line):
            return phase
    return None


# Friendly messages for common yt-dlp failures. Scanned against the job log tail.
_ERROR_SIGNALS = [
    ("No video could be found in this tweet", "This post doesn't contain a video."),
    ("Tweet is unavailable", "This tweet is unavailable (deleted, private, or requires login)."),
    ("NSFW tweet requires authentication", "This tweet is marked sensitive and requires a logged-in account."),
    ("Sign in to confirm your age", "This video is age-restricted and requires login."),
    ("Private video", "This video is private."),
    ("This video is only available for registered users", "This video requires a logged-in account."),
    ("Video unavailable", "Video is unavailable or region-locked."),
    ("This video has been removed", "This video has been removed."),
    ("Premieres in", "This video hasn't been released yet."),
    ("Unsupported URL", "This link isn't supported — try a direct video URL."),
    ("HTTP Error 404", "Page not found — double-check the URL."),
    ("HTTP Error 403", "Access was denied by the source server."),
    ("HTTP Error 429", "The source rate-limited us. Try again in a minute."),
    ("Requested format is not available", "No downloadable format is available for this content."),
    ("Unable to extract", "Couldn't extract media from this page."),
    ("The provided YouTube account cookies are no longer valid", "Our login cookies expired. The owner has been alerted — please try again shortly."),
]

def _classify_error(log_text: str) -> str:
    """Scan recent log lines for a known error signal and return a friendly message."""
    if not log_text:
        return ""
    tail = log_text.splitlines()[-60:]
    for line in reversed(tail):
        for needle, message in _ERROR_SIGNALS:
            if needle.lower() in line.lower():
                return message
    # Fall back to the last ERROR line, trimmed.
    for line in reversed(tail):
        stripped = line.strip()
        if stripped.startswith("ERROR:"):
            return stripped[:240]
    return ""


# Stall detection: warn at 60s of no stdout, kill at 300s.
STALL_WARN_SECONDS = int(os.environ.get("YT_UI_STALL_WARN", "60"))
STALL_KILL_SECONDS = int(os.environ.get("YT_UI_STALL_KILL", "300"))

def _stall_monitor(job_id: str):
    """Background thread: mark stalled jobs and kill ones that go fully silent."""
    while True:
        time.sleep(10)
        with jobs_lock:
            job = jobs.get(job_id)
            if not job or job.get("status") != "running":
                return
            last = job.get("last_output_at") or job.get("started_at") or time.time()
            proc = job.get("process")
        silence = time.time() - last
        if silence >= STALL_KILL_SECONDS and proc is not None:
            try:
                proc.kill()
            except Exception:
                pass
            with jobs_lock:
                j = jobs.get(job_id)
                if j:
                    j["stall_killed"] = True
                    j["phase_note"] = f"Timed out — no output for {int(silence)}s."
            return
        elif silence >= STALL_WARN_SECONDS:
            with jobs_lock:
                j = jobs.get(job_id)
                if j and j.get("status") == "running":
                    j["phase_note"] = f"Still working — no output for {int(silence)}s…"

def _parse_dt(val):
    if isinstance(val, datetime):
        return val
    if isinstance(val, str):
        try:
            return datetime.fromisoformat(val)
        except Exception:
            pass
    return None

def _sanitize_metadata(s: str) -> str:
    cleaned = re.sub(r'[\x00\n\r\t]', ' ', str(s or ''))
    cleaned = re.sub(r'["`$\\]', "'", cleaned)
    return cleaned

def detect_spotify(url: str) -> bool:
    try:
        host = urlparse(url).hostname or ""
    except Exception:
        return False
    return "spotify.com" in host.lower()


def detect_apple_music(url: str) -> bool:
    try:
        host = urlparse(url).hostname or ""
    except Exception:
        return False
    return "music.apple.com" in host.lower()


def _apple_music_fetch_metadata(url: str) -> dict:
    """Fetch Apple Music track/album metadata via iTunes Lookup API. No credentials needed."""
    try:
        parsed = urlparse(url)
    except Exception:
        raise ValueError("That doesn't look like a valid Apple Music URL.")

    parts = [p for p in parsed.path.strip("/").split("/") if p]
    if len(parts) < 3:
        raise ValueError(
            "Couldn't parse that Apple Music URL. "
            "Make sure you copied the full link to a song or album."
        )
    country = parts[0]
    kind = parts[1]
    entity_id = parts[-1]
    track_id = parse_qs(parsed.query).get("i", [None])[0]

    if not re.fullmatch(r"[a-z]{2}", country.lower()):
        raise ValueError(
            "That Apple Music URL is missing a country code — "
            "copy the link directly from the Apple Music app or website."
        )
    if kind == "playlist":
        raise ValueError(
            "Apple Music playlists aren't supported. "
            "Paste a single song or album URL instead."
        )
    if kind not in {"album", "song"}:
        raise ValueError(
            f"Unsupported Apple Music link type: '{kind}'. "
            "Only song and album URLs work."
        )
    if not re.fullmatch(r"\d+", entity_id):
        raise ValueError(
            "Couldn't find the song/album ID in that URL. "
            "Make sure you copied the full link."
        )

    def itunes_lookup(lookup_id, entity=None):
        params = f"id={lookup_id}&country={country}"
        if entity:
            params += f"&entity={entity}"
        last_exc = None
        for attempt in range(2):  # single retry for transient failures
            try:
                req = urllib.request.Request(
                    f"https://itunes.apple.com/lookup?{params}",
                    headers={"User-Agent": "Mozilla/5.0"},
                )
                with urllib.request.urlopen(req, timeout=10) as resp:
                    return json.loads(resp.read())
            except Exception as e:
                last_exc = e
                time.sleep(0.5)
        raise ValueError(f"Apple Music lookup service is unavailable right now ({last_exc}).")

    # Single track: song URL or album URL with ?i= parameter
    if kind == "song" or track_id:
        tid = track_id or entity_id
        data = itunes_lookup(tid)
        if not data.get("results"):
            raise ValueError("Track not found in the iTunes catalog for this country.")
        t = data["results"][0]
        title = t.get("trackName", "")
        artist = t.get("artistName", "")
        if not title:
            raise ValueError("iTunes returned no track info for this link.")
        return {"kind": "track", "name": title, "tracks": [{"title": title, "artist": artist}]}

    # Album
    data = itunes_lookup(entity_id, entity="song")
    if not data.get("results"):
        raise ValueError("Album not found in the iTunes catalog for this country.")
    collection = data["results"][0]
    album_name = collection.get("collectionName", "album")
    raw = [r for r in data["results"][1:] if r.get("wrapperType") == "track" and r.get("trackName")]
    raw.sort(key=lambda x: x.get("trackNumber", 0))
    tracks = [{"title": r["trackName"], "artist": r.get("artistName", "")} for r in raw]
    if not tracks:
        raise ValueError("iTunes returned no tracks for that album.")
    return {"kind": "album", "name": album_name, "tracks": tracks}


_EMBED_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml",
    "Accept-Language": "en-US,en;q=0.9",
}

def _spotify_embed_fetch(kind: str, entity_id: str) -> dict:
    """Fetch __NEXT_DATA__ from Spotify embed page. No auth required."""
    embed_url = f"https://open.spotify.com/embed/{kind}/{entity_id}"
    req = urllib.request.Request(embed_url, headers=_EMBED_HEADERS)
    with urllib.request.urlopen(req, timeout=15) as resp:
        html = resp.read().decode("utf-8", errors="replace")
    m = re.search(r'id="__NEXT_DATA__"[^>]*>(.*?)</script>', html, re.DOTALL)
    if not m:
        raise ValueError(f"Could not parse Spotify embed page for {kind}/{entity_id}")
    return json.loads(m.group(1))


def _spotify_fetch_metadata(url: str) -> dict:
    """Fetch Spotify track/album metadata via embed page. No API credentials needed.
    Playlists fall back to the official API if credentials are configured."""
    try:
        parts = [p for p in urlparse(url).path.strip("/").split("/") if p]
        kind = parts[0]
        entity_id = parts[1].split("?")[0]
    except (IndexError, Exception):
        raise ValueError(f"Unrecognized Spotify URL: {url}")
    if kind not in {"track", "playlist", "album"}:
        raise ValueError(f"Unsupported Spotify entity type: {kind}")

    if kind == "track":
        data = _spotify_embed_fetch("track", entity_id)
        entity = data["props"]["pageProps"]["state"]["data"]["entity"]
        title = entity.get("name", "")
        artist = ", ".join(a["name"] for a in entity.get("artists", []) if a.get("name"))
        return {"kind": "track", "name": title, "tracks": [{"title": title, "artist": artist}]}

    elif kind == "album":
        data = _spotify_embed_fetch("album", entity_id)
        entity = data["props"]["pageProps"]["state"]["data"]["entity"]
        album_name = entity.get("name", "album")
        tracks = []
        for t in entity.get("trackList", []):
            title = t.get("title", "")
            artist = t.get("subtitle", "")
            if title:
                tracks.append({"title": title, "artist": artist})
        return {"kind": "album", "name": album_name, "tracks": tracks}

    else:  # playlist — embed doesn't include track list; use official API if creds available
        if not SPOTIFY_CLIENT_ID or not SPOTIFY_CLIENT_SECRET:
            raise ValueError(
                "Playlist metadata requires SPOTIFY_CLIENT_ID and SPOTIFY_CLIENT_SECRET env vars. "
                "Track and album URLs work without credentials."
            )
        creds = base64.b64encode(
            f"{SPOTIFY_CLIENT_ID}:{SPOTIFY_CLIENT_SECRET}".encode()
        ).decode()
        token_req = urllib.request.Request(
            "https://accounts.spotify.com/api/token",
            data=b"grant_type=client_credentials",
            headers={"Authorization": f"Basic {creds}", "Content-Type": "application/x-www-form-urlencoded"},
            method="POST",
        )
        with urllib.request.urlopen(token_req, timeout=10) as resp:
            token = json.loads(resp.read())["access_token"]

        def api_get(path_or_url):
            full = path_or_url if path_or_url.startswith("http") else f"https://api.spotify.com/v1/{path_or_url.lstrip('/')}"
            r = urllib.request.Request(full, headers={"Authorization": f"Bearer {token}"})
            with urllib.request.urlopen(r, timeout=10) as resp:
                return json.loads(resp.read())

        data = api_get(f"playlists/{entity_id}")
        tdata = data.get("tracks", {})
        tracks = []
        items, next_url = tdata.get("items", []), tdata.get("next")
        while True:
            for item in items:
                t = item.get("track") if item else None
                if t and t.get("name"):
                    artist = ", ".join(a["name"] for a in t.get("artists", []))
                    tracks.append({"title": t["name"], "artist": artist})
            if not next_url:
                break
            page = api_get(next_url)
            items, next_url = page.get("items", []), page.get("next")
        return {"kind": "playlist", "name": data.get("name", "playlist"), "tracks": tracks}


def restore_jobs_from_disk():
    data = load_jobs()
    now = datetime.utcnow()
    with jobs_lock:
        for jid, meta in data.items():
            # Re-hydrate datetime fields that were serialized as strings
            for field in ("created_at", "finished_at"):
                meta[field] = _parse_dt(meta.get(field))
            status = meta.get("status", "unknown")
            if status == "running":
                meta["status"] = "error"
                meta["phase"] = "Failed"
                meta["error_message"] = "The server restarted while this job was running. Please try again."
                meta["log"] = "Server restarted during download"
                meta["finished_at"] = now
            elif status == "queued":
                meta["status"] = "cancelled"
                meta["phase"] = "Cancelled"
                meta["log"] = "Cancelled after restart"
                meta["finished_at"] = now
            meta.setdefault("log", "")
            meta.setdefault("output_paths", [])
            meta.setdefault("sc_quality", "m4a")
            meta.setdefault("sc_playlist", True)
            meta.setdefault("spotify_info", None)
            meta.setdefault("apple_music_info", None)
            meta.setdefault("current_index", 0)
            meta.setdefault("total_items", 0)
            meta.setdefault("progress_pct", 0)
            meta.setdefault("failures", [])
            jobs[jid] = meta
    save_jobs()

def run_job(job_id: str):
    with jobs_lock:
        job = jobs.get(job_id)
        if not job or job.get("status") != "queued":
            if job:
                _release_ip(job.get("client_ip"))
            job_sema.release()
            return
        job["status"] = "running"
        job_type = job.get("type", "video")
        url = job.get("url")
        sc_quality = job.get("sc_quality", "m4a")
        sc_playlist = job.get("sc_playlist", True)
        spotify_info = job.get("spotify_info") or {}
        apple_music_info = job.get("apple_music_info") or {}
        client_ip_val = job.get("client_ip")
        # /web jobs carry per-tier caps; legacy online-tool jobs leave these None.
        max_filesize_val = job.get("max_filesize")
        max_duration_val = job.get("max_duration")
        save_jobs()
    if not url:
        with jobs_lock:
            jobs[job_id]["status"] = "error"
            jobs[job_id]["log"] = "Missing URL"
        _release_ip(client_ip_val)
        job_sema.release()
        return

    cookies_args = []
    if COOKIES_PATH and os.path.exists(COOKIES_PATH) and os.path.getsize(COOKIES_PATH) > 10:
        cookies_args = ["--cookies", COOKIES_PATH]
    proxy_args = ["--proxy", PROXY_URL] if PROXY_URL else []

    if job_type == "audio":
        cmd = [
            YT_DLP_BIN,
            "--ffmpeg-location", FFMPEG_BIN,
            "--js-runtimes", "node",
            "-f", "bestaudio",
            "--extract-audio",
            "--audio-format", "mp3",
            "--print", "after_move:filepath",
            "-o", os.path.join(DOWNLOAD_DIR, "%(title).120s [%(id)s].%(ext)s"),
            url
        ]
    elif job_type == "soundcloud":
        if sc_playlist:
            output_template = os.path.join(
                SOUNDCLOUD_DIR,
                "%(playlist_title|)s",
                "%(uploader).80s - %(title).120s [%(id)s].%(ext)s"
            )
        else:
            output_template = os.path.join(
                SOUNDCLOUD_DIR,
                "%(uploader).80s - %(title).120s [%(id)s].%(ext)s"
            )
        cmd = [
            YT_DLP_BIN,
            "--ffmpeg-location", FFMPEG_BIN,
            "-f", "bestaudio",
            "--add-metadata",
            "--embed-metadata",
            "--embed-thumbnail",
            "--write-thumbnail",
            "--convert-thumbnails", "jpg",
            "--extract-audio",
            "--audio-format", sc_quality,
            "--audio-quality", "0",
            "--print", "after_move:filepath",
            "-o", output_template,
            url
        ]
        if not sc_playlist:
            cmd.insert(-1, "--no-playlist")
    else:
        cmd = [
            YT_DLP_BIN,
            "--ffmpeg-location", FFMPEG_BIN,
            "--js-runtimes", "node",
            "-f", "bv*+ba/b",
            "--merge-output-format", "mp4",
            "--print", "after_move:filepath",
            "-o", os.path.join(DOWNLOAD_DIR, "%(title).120s [%(id)s].%(ext)s"),
            url
        ]

    output_paths = []   # all non-thumbnail absolute paths printed by yt-dlp
    _IMAGE_EXTS = {".jpg", ".jpeg", ".png", ".webp", ".gif"}
    output_path = None  # backward-compat: last detected path
    last_file = None
    log_file = None
    # Per-tier caps (only set on /web jobs): reject over-size downloads and skip
    # over-length media. `<=?` lets items pass when duration is unknown.
    cap_args = []
    if max_filesize_val and str(max_filesize_val) not in ("0", "0M", ""):
        cap_args += ["--max-filesize", str(max_filesize_val)]
    if max_duration_val and int(max_duration_val) > 0:
        cap_args += ["--match-filter", "duration <=? %d" % int(max_duration_val)]
    cmd = cmd[:1] + cookies_args + proxy_args + cap_args + cmd[1:]

    try:
        log_file = job_log_path(job_id).open("a", encoding="utf-8")

        if job_type == "spotify":
            tracks = spotify_info.get("tracks", [])
            kind = spotify_info.get("kind", "track")
            coll_name = spotify_info.get("name", "spotify_download")
            safe_coll = re.sub(r'[\\/:*?"<>|]', "_", coll_name)[:80].strip()
            out_dir = SPOTIFY_TRACKS_DIR if kind == "track" else os.path.join(SPOTIFY_DIR, safe_coll or "playlist")
            os.makedirs(out_dir, exist_ok=True)
            total = len(tracks)
            failures_list = []
            with jobs_lock:
                jobs[job_id]["started_at"] = time.time()
                jobs[job_id]["last_output_at"] = time.time()
                jobs[job_id]["phase"] = "Preparing Spotify tracks"
            threading.Thread(target=_stall_monitor, args=(job_id,), daemon=True).start()

            for idx, track_meta in enumerate(tracks):
                with jobs_lock:
                    if jobs[job_id].get("cancel_requested"):
                        break
                title = track_meta.get("title", "")
                artist = track_meta.get("artist", "")
                # Update per-track progress
                pct = int((idx / total) * 100) if total > 0 else 0
                with jobs_lock:
                    jobs[job_id]["current_index"] = idx
                    jobs[job_id]["progress_pct"] = pct
                    jobs[job_id]["last_output_at"] = time.time()
                    jobs[job_id]["phase"] = f"Downloading track {idx+1}/{total}"
                    jobs[job_id].pop("phase_note", None)
                    old_log = jobs[job_id].get("log", "")
                    jobs[job_id]["log"] = "\n".join(
                        (old_log + f"\n[{idx+1}/{total}] {artist} - {title}").splitlines()[-120:]
                    )
                # Build yt-dlp ytsearch command
                safe_title  = _sanitize_metadata(title)
                safe_artist = _sanitize_metadata(artist)
                safe_base = re.sub(r'[\\/:*?"<>|]', "_", f"{artist} - {title}")[:160]
                out_template = os.path.join(out_dir, safe_base + ".%(ext)s")
                ppa = f'ffmpeg:-metadata title="{safe_title}" -metadata artist="{safe_artist}"'
                track_cmd = [
                    YT_DLP_BIN,
                    "--ffmpeg-location", FFMPEG_BIN,
                    "--js-runtimes", "node",
                    f"ytsearch1:{artist} - {title}",
                    "--extract-audio", "--audio-format", "mp3", "--audio-quality", "0",
                    "--add-metadata",
                    "--postprocessor-args", ppa,
                    "--no-playlist",
                    "--print", "after_move:filepath",
                    "-o", out_template,
                ]
                track_cmd = track_cmd[:1] + cookies_args + proxy_args + track_cmd[1:]
                try:
                    p = subprocess.Popen(track_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                    with jobs_lock:
                        jobs[job_id]["process"] = p
                    track_out = None
                    for raw_line in p.stdout:
                        line = raw_line.rstrip()
                        try:
                            log_file.write(line + "\n")
                        except Exception:
                            pass
                        if os.path.isabs(line) and os.path.splitext(line)[1].lower() not in _IMAGE_EXTS:
                            track_out = line
                            output_path = line
                            output_paths.append(line)
                        with jobs_lock:
                            jobs[job_id]["log"] = "\n".join(
                                (jobs[job_id].get("log", "") + "\n" + line).splitlines()[-120:]
                            )
                            jobs[job_id]["last_output_at"] = time.time()
                            jobs[job_id].pop("phase_note", None)
                            jobs[job_id]["output_paths"] = list(output_paths)
                        with jobs_lock:
                            if jobs[job_id].get("cancel_requested"):
                                try: p.terminate()
                                except Exception: pass
                                break
                    track_code = p.wait()
                    with jobs_lock:
                        if jobs[job_id].get("cancel_requested"):
                            break
                    if track_code != 0 or not track_out:
                        failures_list.append(f"{artist} - {title}")
                        with jobs_lock:
                            jobs[job_id]["failures"] = list(failures_list)
                except Exception as ex:
                    failures_list.append(f"{artist} - {title}")
                    with jobs_lock:
                        jobs[job_id]["failures"] = list(failures_list)
                        jobs[job_id]["log"] += f"\nError: {ex}"

            # Final status
            with jobs_lock:
                cancelled = jobs[job_id].get("cancel_requested")
            if cancelled:
                with jobs_lock:
                    jobs[job_id]["status"] = "cancelled"
                    jobs[job_id]["phase"] = "Cancelled"
                    jobs[job_id].pop("phase_note", None)
                    jobs[job_id]["log"] += "\nCancelled by user"
                    save_jobs()
            elif failures_list and len(failures_list) == total:
                with jobs_lock:
                    jobs[job_id]["status"] = "error"
                    jobs[job_id]["phase"] = "Failed"
                    jobs[job_id].pop("phase_note", None)
                    jobs[job_id]["error_message"] = f"All {total} tracks failed to match on YouTube."
                    jobs[job_id]["log"] += f"\nAll {total} tracks failed."
                    save_jobs()
            else:
                with jobs_lock:
                    jobs[job_id]["status"] = "done"
                    jobs[job_id]["phase"] = "Complete"
                    jobs[job_id].pop("phase_note", None)
                    jobs[job_id]["progress_pct"] = 100
                    jobs[job_id]["current_index"] = total
                    jobs[job_id]["output_paths"] = list(output_paths)
                    if output_path:
                        jobs[job_id]["output_path"] = output_path
                        jobs[job_id]["file"] = os.path.basename(output_path)
                    if failures_list:
                        jobs[job_id]["log"] += f"\n{len(failures_list)} failed: {', '.join(failures_list[:5])}"
                    save_jobs()
            return  # finally block still fires
        # --- END SPOTIFY BRANCH ---

        if job_type == "apple_music":
            tracks = apple_music_info.get("tracks", [])
            kind = apple_music_info.get("kind", "track")
            coll_name = apple_music_info.get("name", "apple_music_download")
            safe_coll = re.sub(r'[\\/:*?"<>|]', "_", coll_name)[:80].strip()
            out_dir = APPLE_MUSIC_TRACKS_DIR if kind == "track" else os.path.join(APPLE_MUSIC_DIR, safe_coll or "album")
            os.makedirs(out_dir, exist_ok=True)
            total = len(tracks)
            failures_list = []
            with jobs_lock:
                jobs[job_id]["started_at"] = time.time()
                jobs[job_id]["last_output_at"] = time.time()
                jobs[job_id]["phase"] = "Preparing Apple Music tracks"
            threading.Thread(target=_stall_monitor, args=(job_id,), daemon=True).start()

            for idx, track_meta in enumerate(tracks):
                with jobs_lock:
                    if jobs[job_id].get("cancel_requested"):
                        break
                title = track_meta.get("title", "")
                artist = track_meta.get("artist", "")
                # Update per-track progress
                pct = int((idx / total) * 100) if total > 0 else 0
                with jobs_lock:
                    jobs[job_id]["current_index"] = idx
                    jobs[job_id]["progress_pct"] = pct
                    jobs[job_id]["last_output_at"] = time.time()
                    jobs[job_id]["phase"] = f"Downloading track {idx+1}/{total}"
                    jobs[job_id].pop("phase_note", None)
                    old_log = jobs[job_id].get("log", "")
                    jobs[job_id]["log"] = "\n".join(
                        (old_log + f"\n[{idx+1}/{total}] {artist} - {title}").splitlines()[-120:]
                    )
                # Build yt-dlp ytsearch command
                safe_title  = _sanitize_metadata(title)
                safe_artist = _sanitize_metadata(artist)
                safe_base = re.sub(r'[\\/:*?"<>|]', "_", f"{artist} - {title}")[:160]
                out_template = os.path.join(out_dir, safe_base + ".%(ext)s")
                ppa = f'ffmpeg:-metadata title="{safe_title}" -metadata artist="{safe_artist}"'
                track_cmd = [
                    YT_DLP_BIN,
                    "--ffmpeg-location", FFMPEG_BIN,
                    "--js-runtimes", "node",
                    f"ytsearch1:{artist} - {title}",
                    "--extract-audio", "--audio-format", "mp3", "--audio-quality", "0",
                    "--add-metadata",
                    "--postprocessor-args", ppa,
                    "--no-playlist",
                    "--print", "after_move:filepath",
                    "-o", out_template,
                ]
                track_cmd = track_cmd[:1] + cookies_args + proxy_args + track_cmd[1:]
                try:
                    p = subprocess.Popen(track_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                    with jobs_lock:
                        jobs[job_id]["process"] = p
                    track_out = None
                    for raw_line in p.stdout:
                        line = raw_line.rstrip()
                        try:
                            log_file.write(line + "\n")
                        except Exception:
                            pass
                        if os.path.isabs(line) and os.path.splitext(line)[1].lower() not in _IMAGE_EXTS:
                            track_out = line
                            output_path = line
                            output_paths.append(line)
                        with jobs_lock:
                            jobs[job_id]["log"] = "\n".join(
                                (jobs[job_id].get("log", "") + "\n" + line).splitlines()[-120:]
                            )
                            jobs[job_id]["last_output_at"] = time.time()
                            jobs[job_id].pop("phase_note", None)
                            jobs[job_id]["output_paths"] = list(output_paths)
                        with jobs_lock:
                            if jobs[job_id].get("cancel_requested"):
                                try: p.terminate()
                                except Exception: pass
                                break
                    track_code = p.wait()
                    with jobs_lock:
                        if jobs[job_id].get("cancel_requested"):
                            break
                    if track_code != 0 or not track_out:
                        failures_list.append(f"{artist} - {title}")
                        with jobs_lock:
                            jobs[job_id]["failures"] = list(failures_list)
                except Exception as ex:
                    failures_list.append(f"{artist} - {title}")
                    with jobs_lock:
                        jobs[job_id]["failures"] = list(failures_list)
                        jobs[job_id]["log"] += f"\nError: {ex}"

            # Final status
            with jobs_lock:
                cancelled = jobs[job_id].get("cancel_requested")
            if cancelled:
                with jobs_lock:
                    jobs[job_id]["status"] = "cancelled"
                    jobs[job_id]["phase"] = "Cancelled"
                    jobs[job_id].pop("phase_note", None)
                    jobs[job_id]["log"] += "\nCancelled by user"
                    save_jobs()
            elif failures_list and len(failures_list) == total:
                with jobs_lock:
                    jobs[job_id]["status"] = "error"
                    jobs[job_id]["phase"] = "Failed"
                    jobs[job_id].pop("phase_note", None)
                    jobs[job_id]["error_message"] = f"All {total} tracks failed to match on YouTube."
                    jobs[job_id]["log"] += f"\nAll {total} tracks failed."
                    save_jobs()
            else:
                with jobs_lock:
                    jobs[job_id]["status"] = "done"
                    jobs[job_id]["phase"] = "Complete"
                    jobs[job_id].pop("phase_note", None)
                    jobs[job_id]["progress_pct"] = 100
                    jobs[job_id]["current_index"] = total
                    jobs[job_id]["output_paths"] = list(output_paths)
                    if output_path:
                        jobs[job_id]["output_path"] = output_path
                        jobs[job_id]["file"] = os.path.basename(output_path)
                    if failures_list:
                        jobs[job_id]["log"] += f"\n{len(failures_list)} failed: {', '.join(failures_list[:5])}"
                    save_jobs()
            return  # finally block still fires
        # --- END APPLE MUSIC BRANCH ---

        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        with jobs_lock:
            jobs[job_id]["process"] = p
            jobs[job_id]["started_at"] = time.time()
            jobs[job_id]["last_output_at"] = time.time()
            jobs[job_id]["phase"] = "Resolving URL"
        threading.Thread(target=_stall_monitor, args=(job_id,), daemon=True).start()
        log_lines = []
        for raw_line in p.stdout:
            line = raw_line.rstrip()
            log_lines.append(line)
            try:
                log_file.write(line + "\n")
            except Exception:
                pass
            # Detect printed final path
            if os.path.isabs(line):
                if os.path.splitext(line)[1].lower() not in _IMAGE_EXTS:
                    output_paths.append(line)
                    output_path = line
            if "Destination:" in line and not output_path:
                last_file = line.split("Destination:", 1)[-1].strip()
            new_phase = _detect_phase(line)
            with jobs_lock:
                jobs[job_id]["log"] = "\n".join(log_lines[-120:])
                jobs[job_id]["last_output_at"] = time.time()
                jobs[job_id].pop("phase_note", None)
                if new_phase:
                    jobs[job_id]["phase"] = new_phase
                if output_path:
                    jobs[job_id]["output_path"] = output_path
                    jobs[job_id]["output_paths"] = list(output_paths)
            # stop early if cancel requested
            with jobs_lock:
                if jobs[job_id].get("cancel_requested"):
                    try:
                        p.terminate()
                    except Exception:
                        pass
        code = p.wait()
        with jobs_lock:
            cancelled = jobs[job_id].get("cancel_requested")
        if cancelled:
            with jobs_lock:
                jobs[job_id]["status"] = "cancelled"
                jobs[job_id]["phase"] = "Cancelled"
                jobs[job_id].pop("phase_note", None)
                jobs[job_id]["log"] = jobs[job_id].get("log", "") + "\nCancelled by user"
                save_jobs()
        elif code == 0:
            with jobs_lock:
                jobs[job_id]["status"] = "done"
                jobs[job_id]["phase"] = "Complete"
                jobs[job_id].pop("phase_note", None)
                jobs[job_id]["output_paths"] = list(output_paths)
                final_path = output_path or last_file
                if final_path:
                    jobs[job_id]["file"] = os.path.basename(final_path)
                    jobs[job_id]["output_path"] = final_path if os.path.isabs(final_path) else os.path.join(DOWNLOAD_DIR, final_path)
                save_jobs()
        else:
            COOKIE_EXPIRED_SIGNAL = "The provided YouTube account cookies are no longer valid"
            captured_output = "\n".join(log_lines)
            if cookies_args and COOKIE_EXPIRED_SIGNAL in captured_output:
                with jobs_lock:
                    jobs[job_id]["log"] = jobs[job_id].get("log", "") + "\n[auto-retry] Cookies expired — retrying without authentication...\n"
                    jobs[job_id]["status"] = "running"

                cmd_no_cookies = [cmd[0]] + [a for a in cmd[1:] if a not in ("--cookies", COOKIES_PATH)]

                p2 = subprocess.Popen(cmd_no_cookies, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                with jobs_lock:
                    jobs[job_id]["process"] = p2
                    jobs[job_id]["last_output_at"] = time.time()
                log_lines = []
                for raw_line in p2.stdout:
                    line = raw_line.rstrip()
                    log_lines.append(line)
                    try:
                        log_file.write(line + "\n")
                    except Exception:
                        pass
                    if os.path.isabs(line):
                        if os.path.splitext(line)[1].lower() not in _IMAGE_EXTS:
                            output_paths.append(line)
                            output_path = line
                    if "Destination:" in line and not output_path:
                        last_file = line.split("Destination:", 1)[-1].strip()
                    new_phase = _detect_phase(line)
                    with jobs_lock:
                        jobs[job_id]["log"] = "\n".join(log_lines[-120:])
                        jobs[job_id]["last_output_at"] = time.time()
                        jobs[job_id].pop("phase_note", None)
                        if new_phase:
                            jobs[job_id]["phase"] = new_phase
                        if output_path:
                            jobs[job_id]["output_path"] = output_path
                            jobs[job_id]["output_paths"] = list(output_paths)
                    with jobs_lock:
                        if jobs[job_id].get("cancel_requested"):
                            try:
                                p2.terminate()
                            except Exception:
                                pass
                code = p2.wait()

            if code == 0:
                with jobs_lock:
                    jobs[job_id]["status"] = "done"
                    jobs[job_id]["phase"] = "Complete"
                    jobs[job_id].pop("phase_note", None)
                    jobs[job_id]["output_paths"] = list(output_paths)
                    final_path = output_path or last_file
                    if final_path:
                        jobs[job_id]["file"] = os.path.basename(final_path)
                        jobs[job_id]["output_path"] = final_path if os.path.isabs(final_path) else os.path.join(DOWNLOAD_DIR, final_path)
                    save_jobs()
            else:
                with jobs_lock:
                    j = jobs[job_id]
                    j["status"] = "error"
                    j["phase"] = "Failed"
                    j.pop("phase_note", None)
                    if j.get("stall_killed"):
                        j["error_message"] = "Timed out — the source stopped responding."
                    else:
                        friendly = _classify_error(j.get("log", ""))
                        if friendly:
                            j["error_message"] = friendly
                    save_jobs()
    except Exception as e:
        with jobs_lock:
            jobs[job_id]["status"] = "error"
            jobs[job_id]["phase"] = "Failed"
            jobs[job_id].pop("phase_note", None)
            jobs[job_id]["error_message"] = "Unexpected server error — please try again."
            jobs[job_id]["log"] = f"Exception: {e}"
            save_jobs()
    finally:
        try:
            log_file.close()
        except Exception:
            pass
        with jobs_lock:
            jobs[job_id]["finished_at"] = datetime.utcnow()
            jobs[job_id]["opened_folder"] = jobs[job_id].get("opened_folder", False)
            job_type = jobs[job_id].get("type", "video")
            url_val = jobs[job_id].get("url", url)
            status_val = jobs[job_id]["status"]
            file_val = jobs[job_id].get("file")
            output_val = jobs[job_id].get("output_path")
            output_paths_val = jobs[job_id].get("output_paths", [])
            sc_quality_val = jobs[job_id].get("sc_quality", "m4a")
            sc_playlist_val = jobs[job_id].get("sc_playlist", True)
            failures_val = jobs[job_id].get("failures", [])
            ip_val = jobs[job_id].get("client_ip")
            jobs[job_id].pop("process", None)
            jobs[job_id].pop("cancel_requested", None)
            save_jobs()
        job_sema.release()
        _release_ip(ip_val)
        if status_val == "error":
            with jobs_lock:
                final_log = jobs[job_id].get("log", "")
            _check_cookie_alert(final_log)
        # history record
        record = {
            "job_id": job_id,
            "timestamp": datetime.utcnow().isoformat(),
            "url": url_val,
            "type": job_type,
            "final_status": status_val,
            "output_path": output_val or (os.path.join(DOWNLOAD_DIR, file_val) if file_val else None),
            "output_paths": output_paths_val,
            "sc_quality": sc_quality_val if job_type == "soundcloud" else None,
            "sc_playlist": sc_playlist_val if job_type == "soundcloud" else None,
            "failures": failures_val if job_type in ("spotify", "apple_music") else [],
            "title": None,
            "id": None,
        }
        file_for_meta = os.path.basename(record["output_path"]) if record["output_path"] else file_val
        if file_for_meta and "[" in file_for_meta and "]" in file_for_meta:
            try:
                title_part, _, rest = file_for_meta.rpartition(" [")
                record["title"] = title_part.strip()
                record["id"] = rest.split("]", 1)[0]
            except Exception:
                pass
        append_history(record)

# Social-proof download counter shown under the landing-page reviews. This is the
# combined trial-edition downloads + paid desktop purchases, rounded DOWN to a clean
# marketing figure — bump it at each release. Sources (see stats-pulling guide):
#   paid desktop = payment app sovereign.db (access_tokens, customer_email set)
#   trial        = Kit tag desktop-trial (id 19708265)
# 2026-09-03 actuals: 281 paid + 2,314 trial = 2,595  ->  2,500+
# 2026-09-08 (v4.3.2 cut): 2,381 trial + >=281 paid = >=2,662  ->  2,600+
TOTAL_DOWNLOADS = 2600

@app.get("/")
def index():
    agg = review_aggregate()
    cnt, avg = agg["count"], agg["avg"]
    filled = int(round(avg)) if cnt else 0
    return render_template_string(
        HTML,
        review_count=cnt,
        avg_rating=avg,
        avg_stars=("★" * filled + "☆" * (5 - filled)),
        reviews_html=_render_reviews_html(approved_reviews(limit=200), max_cards=24),
        total_downloads="{:,}".format(TOTAL_DOWNLOADS),
    )

# ── SEO: robots + sitemap ────────────────────────────────────────────
_SITE_ORIGIN = "https://digitaldownloads.space"

@app.get("/robots.txt")
def robots_txt():
    body = (
        "User-agent: *\n"
        "Allow: /\n"
        "Disallow: /admin\n"
        "Disallow: /desktop/redeem\n"
        "Disallow: /status/\n"
        "Disallow: /download/\n"
        "Disallow: /file/\n"
        "Disallow: /job-log/\n"
        "Disallow: /history\n"
        "\n"
        f"Sitemap: {_SITE_ORIGIN}/sitemap.xml\n"
    )
    return Response(body, mimetype="text/plain")

# Real last-content-change dates. Google ignores <lastmod> once it learns the
# dates are always "today", so BUMP the entry when you meaningfully change that
# page's content (intent pages: set "updated" in _INTENT_PAGES, or the default).
_SITEMAP_LASTMOD = {
    "/": "2026-12-21",
    "/trial": "2026-12-21",
    "/extension": "2026-12-07",
    "/review": "2026-11-15",
    "/troubleshooting": "2026-09-04",
    "/privacy": "2026-05-21",
    "/terms": "2026-05-21",
}
_INTENT_DEFAULT_UPDATED = "2026-12-21"

@app.get("/sitemap.xml")
def sitemap_xml():
    # Public, indexable pages only — priority hints the crawler, not a ranking.
    pages = [
        ("/", "1.0"),
        ("/trial", "0.8"),
        ("/extension", "0.6"),
        ("/review", "0.6"),
        ("/troubleshooting", "0.5"),
        ("/privacy", "0.3"),
        ("/terms", "0.3"),
    ]
    pages += [(path, "0.8") for path in _INTENT_PAGES]
    urls = "".join(
        f"  <url><loc>{_SITE_ORIGIN}{path}</loc>"
        f"<lastmod>{_SITEMAP_LASTMOD.get(path) or _INTENT_PAGES.get(path, {}).get('updated', _INTENT_DEFAULT_UPDATED)}</lastmod>"
        f"<priority>{prio}</priority></url>\n"
        for path, prio in pages
    )
    xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f"{urls}"
        "</urlset>\n"
    )
    return Response(xml, mimetype="application/xml")

# llms.txt — a markdown summary for AI crawlers/agents (llmstxt.org proposal).
# Plain-text, content-only; no ranking guarantees, just an accurate brief so
# LLMs cite +downloads correctly instead of guessing.
_LLMS_TXT = """# +downloads

> +downloads is a media downloader for YouTube, Spotify, Apple Music, SoundCloud and ~1000 other sites. It is available as a metered token-based online tool and as a $3.99 one-time desktop app for macOS, Windows and Linux, with free updates forever.

+downloads wraps yt-dlp and ffmpeg behind a simple interface. The desktop app runs entirely on the user's machine, so files never pass through a server. A free, feature-limited (YouTube-only) trial edition of the desktop app is also offered. The product is hosted at https://digitaldownloads.space.

## Products

- [Desktop app](https://digitaldownloads.space/desktop/buy): $3.99 one-time purchase, free updates forever, for macOS, Windows and Linux. Unlimited downloads, runs locally.
- [Online tool](https://digitaldownloads.space/): Browser-based downloader, metered with token-based download credits.
- [Free trial edition](https://digitaldownloads.space/trial): A no-cost, YouTube-only edition of the desktop app. No payment or card required.

## Pages

- [Home](https://digitaldownloads.space/): Desktop app overview, online tool, pricing and FAQ.
- [Free trial](https://digitaldownloads.space/trial): Download the free YouTube-only trial edition.
- [Privacy policy](https://digitaldownloads.space/privacy): How +downloads handles data — no third-party analytics, no tracking SDKs, no IP logging.
- [Apple Music downloader](https://digitaldownloads.space/apple-music-downloader): Save Apple Music songs, albums and public playlists as tagged MP3s (matched via YouTube; not lossless).
- [Spotify to MP3](https://digitaldownloads.space/spotify-to-mp3): Save Spotify songs, albums and public playlists as tagged MP3s (matched via YouTube; not lossless).
- [SoundCloud downloader](https://digitaldownloads.space/soundcloud-downloader): Download SoundCloud tracks, sets and playlists directly as M4A or MP3.
- [YouTube to MP3](https://digitaldownloads.space/youtube-to-mp3): Convert YouTube videos to MP3 up to 320 kbps, no ads.
- [YouTube video downloader](https://digitaldownloads.space/youtube-video-downloader): Download YouTube videos as MP4 up to 4K.
- [4K Video Downloader alternative](https://digitaldownloads.space/4k-video-downloader-alternative): How +downloads compares with 4K Video Downloader Plus (price, device limit, supported sites).
- [Bandcamp downloader](https://digitaldownloads.space/bandcamp-downloader): Download Bandcamp tracks and albums directly; real FLAC only when the release offers lossless.
- [Terms of service](https://digitaldownloads.space/terms): Acceptable use and the user's responsibility for downloaded content.

## Key facts

- Supported sites include YouTube, Spotify, Apple Music, SoundCloud, Vimeo, Twitter/X, Facebook, TikTok, Twitch, Bandcamp, Mixcloud, Dailymotion and roughly 1000 more.
- The desktop app costs $3.99 as a one-time purchase. There are no subscriptions and no upgrade fees; all future versions are free.
- The desktop app has no in-app license check — payment gates obtaining the installer, not running it.
- The desktop app downloads media locally; URLs, files and activity are never seen by the +downloads server.
- An iOS companion app, "+ Media Player", plays a synced +downloads library and pairs with the desktop app over Wi-Fi.
"""

@app.get("/llms.txt")
def llms_txt():
    return Response(_LLMS_TXT, mimetype="text/plain")

# Google Search Console — HTML-file ownership verification. Served at the site
# root so the URL-prefix property https://digitaldownloads.space/ verifies.
@app.get("/google42d52abaf2591614.html")
def google_site_verification():
    return Response(
        "google-site-verification: google42d52abaf2591614.html\n",
        mimetype="text/html",
    )

@app.get("/privacy")
def privacy():
    return render_template_string(
        _LEGAL_PAGE_TEMPLATE,
        page_title="Privacy Policy",
        updated=_LEGAL_LAST_UPDATED,
        body=_PRIVACY_BODY,
        canonical="https://digitaldownloads.space/privacy",
        meta_desc="How +downloads handles your data: no third-party analytics, no tracking SDKs, no IP logging. The desktop app runs entirely on your machine.",
    )

@app.get("/terms")
def terms():
    return render_template_string(
        _LEGAL_PAGE_TEMPLATE,
        page_title="Terms of Service",
        updated=_LEGAL_LAST_UPDATED,
        body=_TERMS_BODY,
        canonical="https://digitaldownloads.space/terms",
        meta_desc="The terms of service for +downloads — acceptable use, your responsibility for downloaded content, and third-party platform trademark notes.",
    )

@app.get("/troubleshooting")
def troubleshooting():
    return render_template_string(
        _LEGAL_PAGE_TEMPLATE,
        page_title="Troubleshooting",
        updated=_TROUBLESHOOTING_LAST_UPDATED,
        body=_TROUBLESHOOTING_BODY,
        canonical="https://digitaldownloads.space/troubleshooting",
        meta_desc="Help with +downloads: switching from the free trial to the full version, the macOS keychain &ldquo;security&rdquo; prompt about Chrome Safe Storage, and other common questions. Plain-language steps for Mac, Windows and Linux.",
    )

# ── SEO intent landing pages ─────────────────────────────────────────
# One page per thing people actually search for ("apple music downloader",
# "spotify to mp3", ...). Data-driven: add an entry to _INTENT_PAGES, then add
# its path to the sitemap list and _TRACKED_PAGES. Keep the copy HONEST — no
# lossless/Atmos claims for DRM'd services (see the landing-page audio FAQ).
# The FAQ list renders twice — visible <details> + FAQPage JSON-LD — from the
# same data, so the two can't drift.
_INTENT_PAGE_TEMPLATE = """<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="theme-color" content="#1a1818">
  <title>{{ p.title }}</title>
  <meta name="description" content="{{ p.meta_desc }}">
  <link rel="canonical" href="{{ canonical }}">
  <meta name="robots" content="index, follow, max-image-preview:large">
  <meta property="og:type" content="website">
  <meta property="og:site_name" content="+downloads">
  <meta property="og:title" content="{{ p.title }}">
  <meta property="og:description" content="{{ p.meta_desc }}">
  <meta property="og:url" content="{{ canonical }}">
  <meta property="og:image" content="https://digitaldownloads.space/static/og-image.png">
  <meta name="twitter:card" content="summary_large_image">
  <link rel="icon" type="image/svg+xml" href="/static/favicon.svg">
  <link rel="icon" type="image/png" sizes="64x64" href="/static/favicon.png">
  <link rel="apple-touch-icon" href="/static/icon-192.png">
  <script type="application/ld+json">{{ jsonld|safe }}</script>
  <style>
    *, *::before, *::after { box-sizing: border-box; margin: 0; padding: 0; }
    body { font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
      background: #1a1818; color: #f0eef0; min-height: 100vh; line-height: 1.6; }
    .header { background: #242222; border-bottom: 1px solid #2e2c2c;
      padding: 0 32px; height: 62px; display: flex; align-items: center; justify-content: space-between; gap: 12px; }
    .logo { font-size: 24px; font-weight: 800; color: #db52a6; letter-spacing: -0.5px; text-decoration: none; white-space: nowrap; }
    .logo .lo-prefix { color: #f0eef0; font-weight: 700; margin-right: 4px; }
    .header-cta { font-size: 13px; font-weight: 700; color: #fff; background: #db52a6;
      padding: 8px 14px; border-radius: 9px; text-decoration: none; white-space: nowrap; }
    .wrap { max-width: 760px; margin: 0 auto; padding: 44px 24px 72px; }
    .eyebrow { font-size: 12px; font-weight: 700; color: #bf9b3a; text-transform: uppercase; letter-spacing: 0.1em; margin-bottom: 10px; }
    h1 { font-size: 36px; line-height: 1.15; font-weight: 800; letter-spacing: -0.6px; margin-bottom: 14px; }
    h1 em { font-style: normal; color: #db52a6; }
    .lede { font-size: 17px; color: #c8c4c8; margin-bottom: 24px; }
    .ctas { display: flex; flex-wrap: wrap; gap: 12px; align-items: center; margin-bottom: 10px; }
    .btn { display: inline-block; padding: 13px 22px; border-radius: 10px; font-weight: 700;
      font-size: 15px; text-decoration: none; }
    .cta-buy { background: #db52a6; color: #fff; }
    .cta-buy:hover { background: #c9479a; }
    .btn-ghost { border: 1px solid #353333; color: #f0eef0; background: #242222; }
    .btn-ghost:hover { border-color: #db52a6; color: #db52a6; }
    .fineprint { font-size: 13px; color: #8a868a; margin-bottom: 36px; }
    h2 { font-size: 22px; font-weight: 800; letter-spacing: -0.3px; margin: 40px 0 14px; }
    p, li { font-size: 15px; color: #c8c4c8; }
    p { margin-bottom: 12px; }
    strong { color: #f0eef0; font-weight: 600; }
    a { color: #bf9b3a; }
    .steps { list-style: none; counter-reset: s; display: grid; gap: 12px; }
    .steps li { counter-increment: s; background: #242222; border: 1px solid #2e2c2c;
      border-radius: 12px; padding: 14px 16px 14px 56px; position: relative; }
    .steps li::before { content: counter(s); position: absolute; left: 16px; top: 13px;
      width: 26px; height: 26px; border-radius: 50%; background: #db52a6; color: #fff;
      font-weight: 800; font-size: 13px; display: flex; align-items: center; justify-content: center; }
    .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(210px, 1fr)); gap: 12px; }
    .card { background: #242222; border: 1px solid #2e2c2c; border-radius: 12px; padding: 16px; }
    .card b { display: block; color: #f0eef0; margin-bottom: 4px; font-size: 15px; }
    .card span { font-size: 14px; color: #a8a4a8; }
    .cmp { width: 100%; border-collapse: separate; border-spacing: 0; background: #242222;
      border: 1px solid #2e2c2c; border-radius: 12px; overflow: hidden; font-size: 14px; }
    .cmp th, .cmp td { padding: 12px 14px; text-align: left; vertical-align: top; border-bottom: 1px solid #2e2c2c; }
    .cmp tr:last-child td { border-bottom: none; }
    .cmp thead th { color: #8a868a; font-size: 12px; text-transform: uppercase; letter-spacing: 0.06em; }
    .cmp thead th.us { color: #db52a6; }
    .cmp td:first-child { color: #f0eef0; font-weight: 600; width: 26%; }
    .cmp td.us { color: #f0eef0; background: rgba(219,82,166,0.06); }
    .cmp td { color: #a8a4a8; }
    .cmp-note { font-size: 12px; color: #77737a; margin-top: 10px; }
    @media (max-width: 560px) { .cmp th, .cmp td { padding: 10px; font-size: 13px; } }
    .callout { background: rgba(191,155,58,0.07); border: 1px solid rgba(191,155,58,0.22);
      border-radius: 12px; padding: 16px 18px; margin: 14px 0; }
    .callout p:last-child { margin-bottom: 0; }
    details { background: #242222; border: 1px solid #2e2c2c; border-radius: 12px; margin-bottom: 10px; }
    summary { cursor: pointer; padding: 14px 16px; font-weight: 700; color: #f0eef0; font-size: 15px; }
    details .faq-body { padding: 0 16px 14px; font-size: 14px; color: #c8c4c8; }
    .final { text-align: center; background: #242222; border: 1px solid #2e2c2c; border-radius: 16px;
      padding: 28px 20px; margin-top: 44px; }
    .final h2 { margin-top: 0; }
    .final .ctas { justify-content: center; }
    .related { font-size: 14px; color: #8a868a; margin-top: 28px; }
    footer { text-align: center; padding: 22px 16px; font-size: 12px; color: #555; }
    footer a { color: #555; text-decoration: underline; text-underline-offset: 3px; }
    footer .sep { margin: 0 8px; color: #3a3838; }
    /* The demo breaks out of the 760px text column to their homepage width. */
    .wide { width: min(940px, calc(100vw - 32px)); margin-left: calc((100% - min(940px, calc(100vw - 32px))) / 2); margin-top: 36px; }
    .wide .demo { margin-bottom: 8px; }
    @media (max-width: 560px) { h1 { font-size: 28px; } .header { padding: 0 18px; } }
    /* ↓ Shared with the homepage — sliced out of HTML at import (see below). */
    __HOME_SHARED_CSS__
  </style>
</head>
<body>
  <div class="header">
    <a class="logo" href="/"><span class="lo-prefix">digital</span>+downloads</a>
    <a class="header-cta" href="/desktop/buy">Get it &mdash; $3.99</a>
  </div>
  <main class="wrap">
    <div class="eyebrow">{{ p.eyebrow }}</div>
    <h1>{{ p.h1|safe }}</h1>
    <p class="lede">{{ p.lede|safe }}</p>
    <div class="ctas">
      <a class="btn cta-buy" href="/desktop/buy">Get +downloads &mdash; $3.99</a>
      <a class="btn btn-ghost" href="/#features">See all features</a>
    </div>
    <p class="fineprint">One-time purchase &middot; free updates forever &middot; macOS, Windows &amp; Linux</p>

    {% if p.table %}
    <h2 style="margin-top:28px;">{{ p.table_title }}</h2>
    <table class="cmp">
      <thead><tr><th></th><th class="us">{{ p.table_cols[0] }}</th><th>{{ p.table_cols[1] }}</th></tr></thead>
      <tbody>{% for r in p.table %}<tr><td>{{ r[0]|safe }}</td><td class="us">{{ r[1]|safe }}</td><td>{{ r[2]|safe }}</td></tr>{% endfor %}</tbody>
    </table>
    <p class="cmp-note">{{ p.table_note|safe }}</p>
    {% endif %}

    <div class="wide">__HOME_DEMO_HTML__</div>


    <h2>{{ p.steps_title }}</h2>
    <ol class="steps">{% for s in p.steps %}<li>{{ s|safe }}</li>{% endfor %}</ol>

    <h2>What you get</h2>
    <div class="grid">{% for b in p.benefits %}<div class="card"><b>{{ b[0]|safe }}</b><span>{{ b[1]|safe }}</span></div>{% endfor %}</div>

    <h2>{{ p.honest_title }}</h2>
    <div class="callout">{{ p.honest|safe }}</div>

    <h2>Questions</h2>
    {% for q in p.faq %}<details><summary>{{ q[0] }}</summary><div class="faq-body">{{ q[1] }}</div></details>{% endfor %}

    <div class="final">
      <h2>{{ p.final_title }}</h2>
      <p>$3.99 once. No subscription, no account, every future version included.</p>
      <div class="ctas">
        <a class="btn cta-buy" href="/desktop/buy">Get +downloads &mdash; $3.99</a>
        <a class="btn btn-ghost" href="/trial">Try the free edition (YouTube only)</a>
      </div>
    </div>
    <p class="related">{{ p.related|safe }}</p>
    <p class="related">More guides: {% for path, label in siblings %}<a href="{{ path }}">{{ label }}</a>{% if not loop.last %} &middot; {% endif %}{% endfor %}</p>
  </main>
  <footer>
    <a href="/">Home</a><span class="sep">&middot;</span>
    <a href="/terms">Terms of Service</a><span class="sep">&middot;</span>
    <a href="/privacy">Privacy Policy</a><span class="sep">&middot;</span>
    <a href="/troubleshooting">Troubleshooting</a>
  </footer>
</body>
</html>
"""


def _home_slice(start, end):
    """Cut a block out of the homepage HTML string so the intent pages reuse the
    exact same interactive demo (+ guided tour) — edit it on the homepage and
    these pages follow. Fails loudly at import if a marker moves."""
    i = HTML.index(start)
    return HTML[i:HTML.index(end, i)]

_INTENT_PAGE_TEMPLATE = (
    _INTENT_PAGE_TEMPLATE
    .replace("__HOME_SHARED_CSS__",
             _home_slice("/* ── Interactive demo", "/* Paused banner */")
             + _home_slice("    .btn-buy {", "/* Feature grid */"))
    .replace("__HOME_DEMO_HTML__", _home_slice("<!-- ===== Interactive demo", "{% if reviews_html %}"))
)

_INTENT_PAGES = {
    "/apple-music-downloader": {
        "label": "Apple Music downloader",
        "title": "Apple Music Downloader — Save Songs & Playlists as MP3 · +downloads",
        "meta_desc": "Paste an Apple Music song, album or playlist link and save it as tagged MP3 files with cover art. A $3.99 one-time desktop app for Mac, Windows and Linux. No Apple ID sign-in, no subscription.",
        "eyebrow": "Apple Music downloader",
        "h1": "Turn Apple Music links into <em>MP3s you keep</em>",
        "lede": "Paste a link to any Apple Music song, album or playlist. +downloads finds every track and saves it as an MP3 with the title, artist and cover art already filled in &mdash; ready for your music library, a USB stick, a car stereo or a burned CD.",
        "steps_title": "How to download from Apple Music",
        "steps": [
            "<strong>Copy the link.</strong> In Apple Music, open the song, album or playlist, then click <strong>Share &rarr; Copy Link</strong>. On the web, just copy the address from <code>music.apple.com</code>.",
            "<strong>Paste it into +downloads.</strong> The app spots that it&rsquo;s an Apple Music link and shows the track list.",
            "<strong>Hit Download.</strong> Each track is saved as an MP3, named and tagged, into one folder per album or playlist.",
        ],
        "benefits": [
            ("Songs, albums &amp; playlists", "Grab one track or a whole playlist from a single link."),
            ("Tagged and organized", "Title, artist, album and cover art are written into every file, so your player shows them correctly."),
            ("No Apple ID needed", "+downloads only reads the link you paste. It never signs into your Apple Music account."),
            ("Runs on your computer", "Downloads happen on your machine. Your links and files never pass through our servers."),
            ("Mac, Windows &amp; Linux", "One purchase covers whichever computer you use."),
            ("Free updates forever", "Every future version is included. No subscription, no upgrade fee."),
        ],
        "honest_title": "How it works (the honest version)",
        "honest": (
            "<p>Apple Music doesn&rsquo;t let any app download its actual files &mdash; they&rsquo;re locked with DRM. "
            "So +downloads reads the track list from your link, finds each song on YouTube, and saves the best audio there as an MP3.</p>"
            "<p>That means you get <strong>good, high-quality MP3s, not Apple&rsquo;s lossless or Dolby Atmos files</strong>. "
            "Any tool claiming to give you lossless Apple Music for a few dollars is upconverting and labelling it FLAC &mdash; we won&rsquo;t do that. "
            "Very occasionally a match picks a live version or a remix; if that happens, paste the right YouTube link for that song instead.</p>"
        ),
        "faq": [
            ("Can I download a whole Apple Music playlist?",
             "Yes. Paste the playlist link and every track downloads into one folder. Your own personal playlists need a public share link: in Apple Music use Share, then Copy Link."),
            ("Do I need an Apple Music subscription or an Apple ID?",
             "No. +downloads never signs into Apple Music. It only reads the song, album or playlist link you paste."),
            ("What format and quality are the files?",
             "MP3, with title, artist, album and cover art embedded. The audio comes from the matching track on YouTube, so it's high-quality lossy audio, not Apple's lossless or Dolby Atmos versions."),
            ("Does it work on Windows and Linux, not just Mac?",
             "Yes. The desktop app runs on macOS, Windows and Linux, and one $3.99 purchase covers it."),
            ("Is there a free version?",
             "There's a free trial edition, but it only downloads from YouTube. Apple Music, Spotify and SoundCloud need the full $3.99 app."),
            ("Is it a subscription?",
             "No. It's a one-time $3.99 purchase and all future updates are free."),
        ],
        "final_title": "Start saving your Apple Music links",
        "related": "+downloads also handles Spotify, SoundCloud, Bandcamp (real FLAC when the release offers it), YouTube and about 1,000 other sites. <a href=\"/\">See everything it does &rarr;</a>",
    },
    "/spotify-to-mp3": {
        "label": "Spotify to MP3",
        "title": "Spotify to MP3 — Download Songs, Albums & Playlists · +downloads",
        "meta_desc": "Paste a Spotify song, album or playlist link and save it as tagged MP3 files with cover art. A $3.99 one-time desktop app for Mac, Windows and Linux. No Spotify login, no subscription.",
        "eyebrow": "Spotify to MP3",
        "h1": "Turn Spotify links into <em>MP3s you own</em>",
        "lede": "Paste a link to any Spotify song, album or playlist. +downloads finds every track and saves it as an MP3 with the title, artist and cover art filled in &mdash; files that keep playing after you cancel, offline, on any device.",
        "steps_title": "How to convert Spotify to MP3",
        "steps": [
            "<strong>Copy the link.</strong> In Spotify, click <strong>&middot;&middot;&middot; &rarr; Share &rarr; Copy link</strong> on a song, album or playlist. On the web, copy the address from <code>open.spotify.com</code>.",
            "<strong>Paste it into +downloads.</strong> The app recognises the Spotify link and reads the track list.",
            "<strong>Hit Download.</strong> Every track is saved as an MP3, named and tagged, in its own album or playlist folder.",
        ],
        "benefits": [
            ("Songs, albums &amp; playlists", "One song or a whole playlist from a single link."),
            ("Tagged and organized", "Title, artist, album and cover art are embedded, so your player shows them correctly."),
            ("No Spotify login", "+downloads only reads the link you paste. It never touches your Spotify account."),
            ("Runs on your computer", "Downloads happen on your machine. Your links and files never pass through our servers."),
            ("Mac, Windows &amp; Linux", "One purchase covers whichever computer you use."),
            ("Free updates forever", "Every future version is included. No subscription, no upgrade fee."),
        ],
        "honest_title": "How it works (the honest version)",
        "honest": (
            "<p>Spotify doesn&rsquo;t let any app download its actual audio files &mdash; they&rsquo;re encrypted. "
            "So +downloads reads the track list from your link, finds each song on YouTube, and saves the best audio there as an MP3.</p>"
            "<p>You get <strong>good, high-quality MP3s, not Spotify&rsquo;s own files and not lossless</strong>. "
            "We never upconvert lossy audio and call it FLAC. Very occasionally a match picks a live version or a remix; "
            "if that happens, paste the right YouTube link for that song instead.</p>"
        ),
        "faq": [
            ("Can I download a whole Spotify playlist?",
             "Yes. Paste the playlist link and every track downloads into one folder. The playlist has to be public, which is the default for playlists you share."),
            ("Do I need Spotify Premium or to log in?",
             "No. +downloads never signs into Spotify. It only reads the song, album or playlist link you paste."),
            ("What quality are the MP3s?",
             "High-quality MP3 with title, artist, album and cover art embedded. The audio comes from the matching track on YouTube, so it is lossy audio, not lossless."),
            ("Will the files keep working if I cancel Spotify?",
             "Yes. They're ordinary MP3 files on your computer. They play in any music app, on any device, forever."),
            ("Is there a free version?",
             "There's a free trial edition, but it only downloads from YouTube. Spotify, Apple Music and SoundCloud need the full $3.99 app."),
            ("Is it a subscription?",
             "No. It's a one-time $3.99 purchase and all future updates are free."),
        ],
        "final_title": "Start saving your Spotify playlists",
        "related": "+downloads also handles Apple Music, SoundCloud, Bandcamp, YouTube and about 1,000 other sites. <a href=\"/\">See everything it does &rarr;</a>",
    },
    "/soundcloud-downloader": {
        "label": "SoundCloud downloader",
        "title": "SoundCloud Downloader for Mac & PC — Tracks & Sets · +downloads",
        "meta_desc": "Download SoundCloud tracks, sets and playlists straight from SoundCloud as M4A or MP3, tagged with cover art. A $3.99 one-time desktop app for Mac, Windows and Linux.",
        "eyebrow": "SoundCloud downloader",
        "h1": "Download SoundCloud tracks and <em>whole sets</em>",
        "lede": "Paste a SoundCloud track, set or playlist link and +downloads saves the audio straight from SoundCloud &mdash; no matching, no guesswork &mdash; with the artwork and title already filled in. Perfect for mixes, DJ sets and tracks that never hit the big streaming services.",
        "steps_title": "How to download from SoundCloud",
        "steps": [
            "<strong>Copy the link.</strong> On SoundCloud, click <strong>Share</strong> under a track or set and copy the link, or copy the address from your browser.",
            "<strong>Paste it into +downloads.</strong> Pick <strong>M4A</strong> (best quality, the default) or <strong>MP3</strong> (plays on anything).",
            "<strong>Hit Download.</strong> Sets and playlists download track by track into one folder.",
        ],
        "benefits": [
            ("Straight from SoundCloud", "Audio comes from SoundCloud itself, so you get exactly the track you linked."),
            ("Tracks, sets &amp; playlists", "Grab one track or a whole set or playlist from a single link."),
            ("M4A or MP3", "Keep the best quality as M4A, or choose MP3 for older players and car stereos."),
            ("Runs on your computer", "Downloads happen on your machine. Your links and files never pass through our servers."),
            ("Mac, Windows &amp; Linux", "One purchase covers whichever computer you use."),
            ("Free updates forever", "Every future version is included. No subscription, no upgrade fee."),
        ],
        "honest_title": "What you should know",
        "honest": (
            "<p>+downloads saves what SoundCloud publicly streams, in the quality SoundCloud streams it. "
            "It never signs into your SoundCloud account, so subscriber-only or private content isn&rsquo;t available.</p>"
            "<p>If an artist offers a proper download (often lossless WAV or FLAC) through SoundCloud&rsquo;s own Download button or a buy link, "
            "that file will be better than any stream &mdash; grab it there and support them.</p>"
        ),
        "faq": [
            ("Can I download a whole SoundCloud set or playlist?",
             "Yes. Paste the set or playlist link and every track downloads into one folder."),
            ("What format are the files?",
             "M4A by default, which keeps the best quality SoundCloud streams. You can switch to MP3 if you need it to play on older devices."),
            ("Do I need a SoundCloud account?",
             "No. +downloads never signs in. It only reads the public link you paste."),
            ("Is it the actual track or a match from somewhere else?",
             "The actual track. SoundCloud audio downloads directly from SoundCloud with no matching step."),
            ("Is there a free version?",
             "There's a free trial edition, but it only downloads from YouTube. SoundCloud needs the full $3.99 app."),
            ("Is it a subscription?",
             "No. It's a one-time $3.99 purchase and all future updates are free."),
        ],
        "final_title": "Start saving your SoundCloud favourites",
        "related": "+downloads also handles Bandcamp, Spotify, Apple Music, YouTube and about 1,000 other sites. <a href=\"/\">See everything it does &rarr;</a>",
    },
    "/youtube-to-mp3": {
        "label": "YouTube to MP3",
        "title": "YouTube to MP3 for Mac & Windows — No Ads, No Pop-ups · +downloads",
        "meta_desc": "Convert YouTube videos to MP3 up to 320 kbps with a clean desktop app — no ads, no pop-ups, no sketchy converter sites. $3.99 one-time for Mac, Windows and Linux, with a free trial.",
        "eyebrow": "YouTube to MP3",
        "h1": "YouTube to MP3, <em>without the sketchy sites</em>",
        "lede": "No pop-ups, no fake Download buttons, no &ldquo;allow notifications&rdquo;. Paste a YouTube link into +downloads and get a clean MP3 on your computer, up to 320 kbps &mdash; then play it in the built-in music player or drop it on any device.",
        "steps_title": "How to convert YouTube to MP3",
        "steps": [
            "<strong>Copy the link</strong> from YouTube&rsquo;s address bar or its <strong>Share</strong> button.",
            "<strong>Paste it into +downloads</strong> and choose <strong>Audio (MP3)</strong>. Pick a bitrate, or leave it on Best.",
            "<strong>Hit Download.</strong> The MP3 lands in your Downloads folder and in the app&rsquo;s library. Paste several links at once and they queue up.",
        ],
        "benefits": [
            ("No ads, no pop-ups", "A real app on your computer &mdash; nothing to click past, nothing installed behind your back."),
            ("Up to 320 kbps", "Choose 128, 192, 256 or 320 kbps, or Best to keep the top quality available."),
            ("Batch downloads", "Paste a list of links and each one downloads in turn."),
            ("Built-in music player", "Finished songs go straight into the player and your library, ready to play offline."),
            ("Mac, Windows &amp; Linux", "One purchase covers whichever computer you use."),
            ("Free updates forever", "When YouTube changes things, updates fix it. No subscription, no upgrade fee."),
        ],
        "honest_title": "Why not a free converter site?",
        "honest": (
            "<p>Free YouTube-to-MP3 sites pay for themselves with aggressive ads, redirects and fake buttons, and many quietly cap quality. "
            "+downloads runs on your own computer, built on the open-source yt-dlp and ffmpeg, and costs $3.99 once.</p>"
            "<p>If you&rsquo;re comfortable in a terminal, yt-dlp itself is free and excellent. +downloads is for everyone who&rsquo;d rather paste a link and press a button. "
            "Only download content you have the right to &mdash; see our <a href=\"/terms\">terms</a>.</p>"
        ),
        "faq": [
            ("Is there a free version?",
             "Yes. The free trial edition downloads from YouTube, audio and video, for 7 days with up to 5 downloads a day. The full $3.99 app removes both limits."),
            ("What bitrate are the MP3s?",
             "You choose: 128, 192, 256 or 320 kbps, or Best quality. The source is YouTube's own audio, so 320 kbps won't add detail that wasn't in the upload, but it won't lose any either."),
            ("Can I download several videos at once?",
             "Yes. Paste multiple links and each one queues and downloads in turn."),
            ("Does it have ads or bundled software?",
             "No. There are no ads, no toolbars and no extra software. It's a $3.99 app that runs on your computer."),
            ("Does it work on Mac and Windows?",
             "Yes, and on Linux. One $3.99 purchase covers it."),
            ("Can I also download the video?",
             "Yes. Switch to Video (MP4) to save it at up to 4K, or whatever the highest resolution the upload has."),
        ],
        "final_title": "Get clean MP3s from YouTube",
        "related": "Want the video instead? See the <a href=\"/youtube-video-downloader\">YouTube video downloader</a>. +downloads also handles Spotify, Apple Music, SoundCloud and about 1,000 other sites.",
    },
    "/youtube-video-downloader": {
        "label": "YouTube video downloader",
        "title": "YouTube Video Downloader — 4K, 1080p MP4 for Mac & PC · +downloads",
        "meta_desc": "Download YouTube videos as MP4 in 4K, 1080p, 720p or 480p with a clean desktop app. No ads, no pop-ups. $3.99 one-time for Mac, Windows and Linux, with a free trial.",
        "eyebrow": "YouTube video downloader",
        "h1": "Save YouTube videos in <em>up to 4K</em>",
        "lede": "Paste a YouTube link, pick a resolution and get an MP4 that plays everywhere. +downloads handles the fiddly part &mdash; fetching the best video and audio and merging them &mdash; so you just press Download.",
        "steps_title": "How to download a YouTube video",
        "steps": [
            "<strong>Copy the link</strong> from YouTube&rsquo;s address bar or its <strong>Share</strong> button.",
            "<strong>Paste it into +downloads</strong> and choose <strong>Video (MP4)</strong>, then a quality: Best, 4K / Max, 1080p, 720p or 480p.",
            "<strong>Hit Download.</strong> The MP4 saves to your computer and plays in the app&rsquo;s built-in video player.",
        ],
        "benefits": [
            ("Up to 4K", "4K / Max grabs the highest resolution the upload has. Best gives the top quality that plays on every device."),
            ("MP4 that plays anywhere", "Video and audio are merged into one standard MP4 file."),
            ("Built-in video player", "Watch downloads inside the app &mdash; no other software needed."),
            ("No ads, no pop-ups", "A real app on your computer, not a converter site full of fake buttons."),
            ("Mac, Windows &amp; Linux", "One purchase covers whichever computer you use."),
            ("Free updates forever", "When YouTube changes things, updates fix it. No subscription, no upgrade fee."),
        ],
        "honest_title": "What you should know",
        "honest": (
            "<p>&ldquo;Best&rdquo; is capped at 1080p on purpose: above that, YouTube serves formats some players and phones can&rsquo;t open. "
            "Choose <strong>4K / Max</strong> when you want every pixel and your device can play it.</p>"
            "<p>+downloads is built on the open-source yt-dlp and ffmpeg. Only download content you have the right to &mdash; see our <a href=\"/terms\">terms</a>.</p>"
        ),
        "faq": [
            ("Can it download 4K YouTube videos?",
             "Yes. Choose 4K / Max to get the highest resolution the video was uploaded in, including 4K."),
            ("What's the difference between Best and 4K / Max?",
             "Best picks the highest quality that plays on every device, up to 1080p. 4K / Max goes higher when the upload allows it, in formats a few older players can't open."),
            ("Is there a free version?",
             "Yes. The free trial edition downloads YouTube video and audio for 7 days, with up to 5 downloads a day. The full $3.99 app removes both limits."),
            ("Can I get just the audio?",
             "Yes. Switch to Audio (MP3) and choose a bitrate up to 320 kbps."),
            ("Does it work on Mac and Windows?",
             "Yes, and on Linux. One $3.99 purchase covers it."),
            ("Is it a subscription?",
             "No. It's a one-time $3.99 purchase and all future updates are free."),
        ],
        "final_title": "Start saving YouTube videos",
        "related": "Only need the sound? See <a href=\"/youtube-to-mp3\">YouTube to MP3</a>. +downloads also handles Vimeo, TikTok, Twitter/X and about 1,000 other sites.",
    },
    "/4k-video-downloader-alternative": {
        "label": "4K Video Downloader alternative",
        "title": "4K Video Downloader Alternative — $3.99 Once · +downloads",
        "meta_desc": "Comparing +downloads with 4K Video Downloader Plus: a $3.99 one-time desktop app with no device limit that also handles Spotify, Apple Music and Bandcamp links. Mac, Windows and Linux.",
        "eyebrow": "4K Video Downloader alternative",
        "h1": "A 4K Video Downloader alternative for <em>$3.99, once</em>",
        "lede": "4K Video Downloader Plus is a solid, long-running app. If you mostly need YouTube video, it does the job. +downloads costs less, has no device limit, and also takes Spotify, Apple Music and Bandcamp links. Here&rsquo;s an honest side-by-side.",
        "table_title": "+downloads vs 4K Video Downloader Plus",
        "table_cols": ("+downloads", "4K Video Downloader Plus"),
        "table": [
            ("Price", "<strong>$3.99 one-time</strong>, every future update included", "Paid plans start at $19.95: yearly subscriptions, or lifetime keys"),
            ("Devices", "No activation and no device limit", "Up to 3 devices per license"),
            ("Free version", "7-day trial, YouTube only, 5 downloads a day", "Permanent free tier with quantity limits"),
            ("YouTube video up to 4K", "Yes", "Yes"),
            ("SoundCloud", "Yes", "Yes"),
            ("Spotify &amp; Apple Music links", "Yes &mdash; matched via YouTube, saved as tagged MP3", "Not listed as supported"),
            ("Bandcamp", "Yes &mdash; real FLAC when the release offers it", "Not listed as supported"),
            ("Linux", "Yes (AppImage)", "Ubuntu 22.04+ (GNOME only)"),
        ],
        "table_note": "4K Video Downloader Plus details are from 4kdownload.com, checked December 21, 2026. Prices and plans can change, so check their site for the latest. 4K Video Downloader is a trademark of its owner; +downloads isn&rsquo;t affiliated with it.",
        "steps_title": "Switching takes a minute",
        "steps": [
            "<strong>Get +downloads</strong> for $3.99. The installer downloads right after checkout, for Mac, Windows or Linux.",
            "<strong>Paste any link</strong> &mdash; YouTube, SoundCloud, Spotify, Apple Music, Bandcamp and about 1,000 other sites.",
            "<strong>Pick a format and hit Download.</strong> Video up to 4K as MP4, or audio as MP3 up to 320 kbps.",
        ],
        "benefits": [
            ("Pay once, keep it", "$3.99 one time. No yearly renewal, no upgrade fee, free updates forever."),
            ("Music services too", "Spotify and Apple Music songs, albums and playlists become tagged MP3s."),
            ("Real FLAC from Bandcamp", "Lossless when the release has it &mdash; never upconverted to fake FLAC."),
            ("Built-in players &amp; library", "Downloads go straight into a music player, video player and library."),
            ("No device limit", "There&rsquo;s no activation step. Install it on the computers you use."),
            ("Runs on your computer", "Downloads happen on your machine. Your links and files never pass through our servers."),
        ],
        "honest_title": "When 4K Video Downloader is the better pick",
        "honest": (
            "<p>If you want to <strong>subscribe to YouTube channels inside the app</strong>, need "
            "<strong>several simultaneous downloads</strong>, or need a <strong>commercial-use licence</strong>, 4K Video Downloader Plus&rsquo;s paid plans "
            "are built for that. Its permanent free tier also suits someone who only grabs the odd video.</p>"
            "<p>+downloads is for people who want one cheap app for video <em>and</em> music &mdash; including links from Spotify, Apple Music and Bandcamp &mdash; "
            "without a subscription. Spotify and Apple Music tracks are matched on YouTube and saved as high-quality MP3, not lossless.</p>"
        ),
        "faq": [
            ("Is +downloads really cheaper than 4K Video Downloader?",
             "Yes. +downloads is $3.99 once, with all future updates included. According to 4kdownload.com, 4K Video Downloader Plus paid plans start at $19.95, sold as yearly subscriptions or lifetime keys."),
            ("Does +downloads download 4K YouTube videos?",
             "Yes. Choose 4K / Max to get the highest resolution the video was uploaded in, including 4K."),
            ("Can +downloads download from Spotify and Apple Music?",
             "Yes. Paste a song, album or playlist link and each track is found on YouTube and saved as a tagged MP3. It's high-quality lossy audio, not lossless."),
            ("How many computers can I use it on?",
             "+downloads has no activation step or device limit. One $3.99 purchase covers the computers you use."),
            ("Is there a free version of +downloads?",
             "There's a free 7-day trial edition for YouTube, with up to 5 downloads a day. The full $3.99 app removes those limits and adds every other site."),
            ("Are you affiliated with 4K Video Downloader?",
             "No. 4K Video Downloader is a separate product and a trademark of its owner. The comparison uses details from its official website, checked December 21, 2026."),
        ],
        "final_title": "Try the $3.99 alternative",
        "related": "+downloads handles YouTube, Spotify, Apple Music, SoundCloud, Bandcamp and about 1,000 other sites. <a href=\"/\">See everything it does &rarr;</a>",
    },
    "/bandcamp-downloader": {
        "label": "Bandcamp downloader",
        "title": "Bandcamp Downloader — Real FLAC When Offered · +downloads",
        "meta_desc": "Download Bandcamp tracks and albums directly from Bandcamp, in FLAC when the release offers lossless — never fake-upconverted. A $3.99 one-time desktop app for Mac, Windows and Linux.",
        "eyebrow": "Bandcamp downloader",
        "h1": "Bandcamp downloads, <em>honest about quality</em>",
        "lede": "Paste a Bandcamp track or album link and +downloads saves it straight from Bandcamp &mdash; FLAC when the release offers lossless, the original format otherwise. Never a lossy file renamed to look lossless.",
        "steps_title": "How to download from Bandcamp",
        "steps": [
            "<strong>Copy the link</strong> to a Bandcamp track or album from your browser&rsquo;s address bar.",
            "<strong>Paste it into +downloads</strong> and choose <strong>FLAC when offered</strong> (the default) or <strong>MP3</strong>.",
            "<strong>Hit Download.</strong> Albums save track by track into one folder, tagged.",
        ],
        "benefits": [
            ("Straight from Bandcamp", "No YouTube matching &mdash; you get the release you linked."),
            ("Real FLAC when offered", "Lossless when the release has it; otherwise the original format, untouched."),
            ("Tracks &amp; albums", "Grab one track or a whole album from a single link."),
            ("Runs on your computer", "Downloads happen on your machine. Your links and files never pass through our servers."),
            ("Mac, Windows &amp; Linux", "One purchase covers whichever computer you use."),
            ("Free updates forever", "Every future version is included. No subscription, no upgrade fee."),
        ],
        "honest_title": "Our quality promise",
        "honest": (
            "<p>Some downloaders take a compressed stream, convert it to FLAC and call it lossless. The file gets bigger; the sound doesn&rsquo;t get better. "
            "+downloads only gives you FLAC when the release actually offers lossless audio, and keeps everything else in its original format.</p>"
            "<p>It never signs into your account or gets around a paywall. If you love a record, buy it on Bandcamp &mdash; artists get most of the money there.</p>"
        ),
        "faq": [
            ("Is the FLAC real lossless?",
             "Yes. +downloads only saves FLAC when the Bandcamp release offers lossless audio. If it doesn't, the file stays in its original format instead of being upconverted to a fake FLAC."),
            ("Can I download a whole Bandcamp album?",
             "Yes. Paste the album link and every track downloads into one folder."),
            ("Does it get around Bandcamp's paywall?",
             "No. It never signs into your account or bypasses a paywall. Buy the music on Bandcamp to support the artist."),
            ("Does it use YouTube for Bandcamp?",
             "No. Bandcamp downloads come directly from Bandcamp, with no matching step."),
            ("Is there a free version?",
             "There's a free trial edition, but it only downloads from YouTube. Bandcamp needs the full $3.99 app."),
            ("Is it a subscription?",
             "No. It's a one-time $3.99 purchase and all future updates are free."),
        ],
        "final_title": "Start saving Bandcamp releases",
        "related": "+downloads also handles SoundCloud, Spotify, Apple Music, YouTube and about 1,000 other sites. <a href=\"/\">See everything it does &rarr;</a>",
    },
}


def _intent_jsonld(path, p):
    canonical = _SITE_ORIGIN + path
    graph = [
        {
            "@type": "SoftwareApplication",
            "name": "+downloads",
            "applicationCategory": "MultimediaApplication",
            "operatingSystem": "macOS, Windows, Linux",
            "url": canonical,
            "description": p["meta_desc"],
            "offers": {"@type": "Offer", "price": "3.99", "priceCurrency": "USD"},
        },
        {
            "@type": "FAQPage",
            "mainEntity": [
                {"@type": "Question", "name": q,
                 "acceptedAnswer": {"@type": "Answer", "text": a}}
                for q, a in p["faq"]
            ],
        },
    ]
    # </ can't appear inside a <script> block; escape it.
    return json.dumps({"@context": "https://schema.org", "@graph": graph}).replace("</", "<\\/")


def _render_intent_page(path):
    p = _INTENT_PAGES[path]
    return render_template_string(
        _INTENT_PAGE_TEMPLATE, p=p, canonical=_SITE_ORIGIN + path,
        jsonld=_intent_jsonld(path, p),
        siblings=[(k, v["label"]) for k, v in _INTENT_PAGES.items() if k != path],
    )


# Every intent page gets a route, a sitemap entry and page-view tracking just by
# being in _INTENT_PAGES.
for _ip_path in _INTENT_PAGES:
    app.add_url_rule(
        _ip_path, endpoint="intent" + _ip_path.replace("/", "_").replace("-", "_"),
        view_func=lambda _p=_ip_path: _render_intent_page(_p), methods=["GET"],
    )
_TRACKED_PAGES.update(_INTENT_PAGES)



def _extension_install_card(name, store_url, highlighted):
    """One browser's install block for /extension. Renders a real 'Add to …'
    button once store_url is set, otherwise a 'coming soon — in review' badge
    that points at the manual-install section below. `highlighted` rings the card
    the user arrived at via the desktop app's ?b= link."""
    ring = "border-color:#db52a6; box-shadow:0 0 0 1px #db52a6;" if highlighted else ""
    if store_url:
        action = (
            f'<a href="{html.escape(store_url)}" target="_blank" rel="noopener" '
            'style="display:inline-block; margin-top:10px; padding:10px 18px; background:#db52a6; '
            'color:#fff; font-weight:700; font-size:13px; border-radius:9px; text-decoration:none;">'
            f'Add to {html.escape(name)}</a>'
        )
    else:
        action = (
            '<div style="margin-top:10px; font-size:12px; color:#bf9b3a; font-weight:700; '
            'text-transform:uppercase; letter-spacing:0.06em;">Coming soon &mdash; in store review</div>'
            '<a href="#manual" style="display:inline-block; margin-top:8px; font-size:13px;">'
            'Install it manually now &rarr;</a>'
        )
    return (
        '<div style="flex:1; min-width:220px; background:#242222; border:1px solid #2e2c2c; '
        f'border-radius:12px; padding:18px 20px; {ring}">'
        f'<div style="font-size:15px; font-weight:700; color:#f0eef0;">{html.escape(name)}</div>'
        f'{action}</div>'
    )


def _extension_page_body(selected_browser):
    firefox_sel = selected_browser == "firefox"
    # Chrome link from the app also covers Edge (both Chromium, same store build).
    chrome_sel = selected_browser in ("chrome", "edge", "chromium")
    cards = (
        _extension_install_card("Chrome / Edge", EXTENSION_CHROME_URL, chrome_sel)
        + _extension_install_card("Firefox", EXTENSION_FIREFOX_URL, firefox_sel)
    )
    live = bool(EXTENSION_CHROME_URL or EXTENSION_FIREFOX_URL)
    intro_note = "" if live else (
        '<div class="callout"><strong>Heads up:</strong> the extension is finishing '
        'its Chrome Web Store and Firefox Add-ons review. Until it&rsquo;s live in the '
        'stores you can install it by hand in about a minute &mdash; steps below.</div>'
    )
    return (
        '<p>The <strong>+downloads browser extension</strong> adds a one-click '
        '&ldquo;send this page to +downloads&rdquo; button (and a right-click menu) to your '
        'browser, so you can grab the video or audio you&rsquo;re watching without copying '
        'the URL into the app.</p>'
        '<div class="callout">It talks <strong>only</strong> to the +downloads desktop app '
        'running on your own machine (<code>127.0.0.1:5055</code>) &mdash; nothing is sent to '
        'any server. Make sure the <strong>desktop app (v4.4.0 or newer) is open</strong> '
        'before you use it. Don&rsquo;t have it yet? <a href="/desktop/buy">Get +downloads</a> '
        'or <a href="/trial">try the free edition</a>.</div>'
        + intro_note
        + '<div style="display:flex; gap:14px; flex-wrap:wrap; margin:18px 0 8px;">'
        + cards + '</div>'
        '<h2 id="manual">Install it manually</h2>'
        '<p>Download the extension, then load it into your browser. You only do this once.</p>'
        '<p><a href="/extension/download" '
        'style="display:inline-block; padding:11px 20px; background:#db52a6; color:#fff; '
        'font-weight:700; font-size:14px; border-radius:9px; text-decoration:none;">'
        'Download the extension (.zip)</a></p>'
        '<h3>Chrome / Edge / Brave</h3>'
        '<ol>'
        '<li><strong>Unzip the file you downloaded.</strong> On a Mac, double-click it. On Windows, '
        'right-click it and choose <strong>Extract All</strong>. You&rsquo;ll end up with a folder '
        'named <strong>downloads-extension</strong> &mdash; remember where it is.</li>'
        '<li><strong>Open the extensions page.</strong> Click the <strong>address bar</strong> at the '
        'top of the browser (where you&rsquo;d normally type a web address), type '
        '<strong>chrome://extensions</strong> and press Enter. '
        '<span style="color:#9a969a;">(On Edge type <strong>edge://extensions</strong>; on Brave type '
        '<strong>brave://extensions</strong>. Or: click the <strong>&vellip;</strong> menu in the '
        'top-right &rarr; <strong>Extensions</strong> &rarr; <strong>Manage Extensions</strong>.)</span></li>'
        '<li><strong>Turn on Developer mode.</strong> Flip the <strong>Developer mode</strong> switch in '
        'the <strong>top-right corner</strong> of that page. A new row of buttons appears.</li>'
        '<li><strong>Load it.</strong> Click <strong>Load unpacked</strong>, then select the '
        '<strong>downloads-extension</strong> folder from step&nbsp;1 and confirm.</li>'
        '<li><strong>Done.</strong> The <strong>+downloads</strong> icon shows up in your toolbar. If you '
        'don&rsquo;t see it, click the <strong>puzzle-piece</strong> icon near the top-right and pin it.</li>'
        '</ol>'
        '<h3>Firefox</h3>'
        '<ol>'
        '<li><strong>Unzip the file you downloaded</strong> (double-click on Mac; right-click &rarr; '
        '<strong>Extract All</strong> on Windows).</li>'
        '<li><strong>Open the add-ons debug page.</strong> Click the <strong>address bar</strong> at the '
        'top, type <strong>about:debugging</strong> and press Enter.</li>'
        '<li>Click <strong>This Firefox</strong> in the left-hand list.</li>'
        '<li>Click <strong>Load Temporary Add-on</strong>, open the unzipped <strong>downloads-extension</strong> '
        'folder, and pick the file named <strong>manifest.json</strong>.</li>'
        '<li><strong>Done.</strong> The <strong>+downloads</strong> button appears in your toolbar.</li>'
        '</ol>'
        '<div class="callout">On Firefox a temporary add-on is removed when you restart the '
        'browser &mdash; that&rsquo;s a Firefox rule for unsigned extensions, and it goes away '
        'once the signed version lands in the Add-ons store. The signed Chrome/Firefox store '
        'builds are on the way; this page will switch to one-click install buttons when they&rsquo;re live.</div>'
        '<h2>Pair it with the app</h2>'
        '<p>The first time you use the extension, open the +downloads desktop app and let them '
        'connect &mdash; the app shows a short setup panel, and the extension&rsquo;s '
        '<strong>Pairing &amp; settings</strong> page has a <strong>Connect</strong> button. '
        'After that, right-click any video or use the toolbar button to send it to the app.</p>'
        '<p>Still stuck? See <a href="/troubleshooting">Troubleshooting</a>.</p>'
    )


@app.get("/extension")
def extension():
    # Destination for the desktop app's in-app "get the browser extension" links
    # (digitaldownloads.space/extension?b=chrome|firefox). The extension isn't in
    # the stores yet, so this is an install/landing page, not a redirect — once
    # EXTENSION_*_URL are set it surfaces real store buttons automatically.
    selected = (request.args.get("b", "") or "").strip().lower()
    return render_template_string(
        _LEGAL_PAGE_TEMPLATE,
        page_title="Browser extension",
        updated=f"Version {EXTENSION_VERSION}",
        body=_extension_page_body(selected),
        canonical="https://digitaldownloads.space/extension",
        meta_desc="The +downloads browser extension: send the page you're watching to the +downloads desktop app in one click. Chrome, Edge and Firefox. Install guide and manual (load-unpacked) steps.",
    )


@app.get("/extension/download")
def extension_download():
    # Zip the bundled extension snapshot live so the download always matches
    # what's committed. Everything nests under downloads-extension/ so unzip
    # yields a single named folder to point "Load unpacked" at.
    if not EXTENSION_DIR.is_dir():
        abort(404)
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
        for path in sorted(EXTENSION_DIR.rglob("*")):
            if path.is_file():
                zf.write(path, Path("downloads-extension") / path.relative_to(EXTENSION_DIR))
    buf.seek(0)
    return send_file(
        buf,
        mimetype="application/zip",
        as_attachment=True,
        download_name=f"downloads-extension-{EXTENSION_VERSION}.zip",
    )


# Crawlers, link unfurlers and prefetchers that follow /desktop/buy. Each real
# hit mints a Stripe Checkout Session + a pending token, so these get the old
# interstitial instead (it only creates a session on a human button click).
_NON_HUMAN_UA = re.compile(
    r"bot|crawl|spider|slurp|preview|fetch|scrape|monitor|headless|lighthouse|"
    r"facebookexternalhit|meta-externalagent|meta-webindexer|embedly|whatsapp|"
    r"telegram|discord|slack|skype|vkshare|nutch|semrush|ahrefs|dataprovider|"
    r"curl|wget|python-|go-http|okhttp|java/|node-fetch|axios|httpclient|"
    r"msie |trident/",
    re.I,
)


def _looks_non_human() -> bool:
    if request.method != "GET":
        return True
    purpose = (request.headers.get("Sec-Purpose") or request.headers.get("Purpose") or "").lower()
    if "prefetch" in purpose or "prerender" in purpose:
        return True
    ua = request.headers.get("User-Agent") or ""
    return not ua or bool(_NON_HUMAN_UA.search(ua))


def _create_desktop_checkout_url() -> str:
    """Ask the payment app for a desktop Stripe Checkout Session; return its URL or ''.

    Same public endpoint the interstitial's "Continue to Checkout" button POSTs
    to, called server-side over loopback. X-Forwarded-For carries the buyer's
    IP so the payment app's ip_hash reflects the visitor, not this container.
    """
    try:
        req = urllib.request.Request(
            f"{PAYMENT_APP_URL}/payment/api/access/checkout?product=desktop",
            data=b"{}",
            headers={
                "Content-Type": "application/json",
                "X-Forwarded-For": _client_ip(),
                "x-forwarded-proto": "https",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=8) as resp:
            data = json.loads(resp.read())
        url = data.get("url", "") if isinstance(data, dict) else ""
        return url if url.startswith("https://checkout.stripe.com/") else ""
    except Exception as e:
        print(f"[desktop/buy] direct checkout failed, falling back: {e}", flush=True)
        return ""


@app.get("/desktop/buy")
def desktop_buy():
    # Buy buttons on the landing page point here. Humans go straight to Stripe
    # Checkout (the off-brand payment-app interstitial lost ~2/3 of buyers —
    # see 2026-12-13 funnel read). Bots, prefetches, or any payment-app error
    # fall back to the interstitial, so this is never worse than before.
    if not _looks_non_human():
        url = _create_desktop_checkout_url()
        if url:
            resp = redirect(url, code=303)
            resp.headers["Cache-Control"] = "no-store"
            return resp
    return redirect(DESKTOP_PAYMENT_URL, code=302)


def _desktop_redeem_state(token: str):
    """Resolve a desktop redeem token to (state, message).

    state is one of: 'confirmed' (paid desktop token, ready), 'pending' (the
    Stripe webhook hasn't activated the pre-minted token yet — keep polling),
    or 'error' (bad token, or an online-tool token used on the wrong page).
    """
    if not token or not token.strip():
        return "error", "This link is missing its purchase token. Use the link from your confirmation email."
    status = _check_token_status(token.strip())
    if status.get("valid"):
        if status.get("product") == "desktop":
            return "confirmed", ""
        return "error", "This token is for the online downloader, not the desktop app. Use it on the homepage instead."
    if not status:
        # Payment app unreachable or a transient error — let the page poll/retry.
        return "pending", ""
    if status.get("product") == "desktop":
        # Row exists but downloads_remaining is still 0: the checkout.session.completed
        # webhook hasn't activated it yet. This is the redirect/webhook race.
        return "pending", ""
    if status.get("reason") in ("not_found", "missing_token"):
        return "error", "We couldn't find a purchase for this link. Check that you used the full link from your confirmation email."
    return "error", "We couldn't verify this purchase. Contact support with the link from your email."


@app.get("/desktop/redeem")
def desktop_redeem():
    token = request.args.get("token", "")
    state, message = _desktop_redeem_state(token)
    detected = _detect_os(request.headers.get("User-Agent", ""))
    builds = _redeem_build_options(detected) if state == "confirmed" else []
    return render_template_string(
        _DESKTOP_REDEEM_HTML,
        state=state,
        message=message,
        token=token,
        builds=builds,
        detected_os=detected,
    )


@app.get("/desktop/redeem/status")
def desktop_redeem_status():
    token = request.args.get("token", "")
    state, message = _desktop_redeem_state(token)
    return {"state": state, "message": message}


@app.get("/desktop/redeem/download")
def desktop_redeem_download():
    token = request.args.get("token", "")
    os_key = request.args.get("os", "")
    if os_key not in _OS_ORDER:
        abort(400)
    fn = _load_builds_manifest().get(os_key) or ""
    path = DESKTOP_BUILDS_DIR / fn if fn else None
    if not fn or not path.exists():
        # No build for this OS — send them back to the redeem page.
        return redirect(f"/desktop/redeem?token={quote(token)}", code=302)
    # Block burning an online-tool token on the installer.
    status = _check_token_status(token)
    if not (status.get("valid") and status.get("product") == "desktop"):
        return redirect(f"/desktop/redeem?token={quote(token)}", code=302)
    # Atomically spend one download credit; bail if the token is exhausted.
    used = _consume_token(token)
    if not used.get("valid"):
        return redirect(f"/desktop/redeem?token={quote(token)}", code=302)
    return send_file(path, as_attachment=True, download_name=fn)


@app.get("/desktop/update")
def desktop_update():
    """Free-update download for existing customers. No token — the link is only
    distributed via the Kit broadcast to the desktop-customer segment."""
    os_key = request.args.get("os", "")
    if os_key:
        if os_key not in _OS_ORDER:
            abort(400)
        fn = _load_builds_manifest().get(os_key) or ""
        path = DESKTOP_BUILDS_DIR / fn if fn else None
        if not fn or not path.exists():
            abort(404)
        return send_file(path, as_attachment=True, download_name=fn)
    detected = _detect_os(request.headers.get("User-Agent", ""))
    return render_template_string(
        _DESKTOP_REDEEM_HTML,
        state="update",
        message="",
        token="",
        builds=_redeem_build_options(detected),
        detected_os=detected,
    )


@app.get("/desktop/latest")
def desktop_latest():
    """Machine-readable latest desktop version, read live from the paid build
    manifest. The desktop app polls this once a day to surface a non-blocking
    in-app 'update available' banner — it never gates anything. Returns
    {"version": "x.y.z"} ("" if no build is published)."""
    version = (_load_builds_manifest().get("version") or "").strip()
    resp = jsonify({"version": version})
    # The version only moves on a release — let Cloudflare/proxies cache briefly.
    resp.headers["Cache-Control"] = "public, max-age=300"
    return resp


@app.get("/trial")
def desktop_trial():
    """Free-trial download page. Public and token-less — serves the
    feature-limited trial installers from DESKTOP_BUILDS_TRIAL_DIR, never the
    paid builds. An email gate (see /trial/unlock) reveals the download; a
    signed cookie remembers the unlock. With ?os= it streams the installer."""
    os_key = request.args.get("os", "")
    if os_key:
        if os_key not in _OS_ORDER:
            abort(400)
        # The installer download is gated behind the email form.
        if not _trial_unlocked(request):
            return redirect("/trial")
        fn = _load_builds_manifest(DESKTOP_BUILDS_TRIAL_DIR).get(os_key) or ""
        path = DESKTOP_BUILDS_TRIAL_DIR / fn if fn else None
        if not fn or not path.exists():
            abort(404)
        return send_file(path, as_attachment=True, download_name=fn)
    detected = _detect_os(request.headers.get("User-Agent", ""))
    return render_template_string(
        _DESKTOP_TRIAL_HTML,
        builds=_redeem_build_options(detected, DESKTOP_BUILDS_TRIAL_DIR),
        detected_os=detected,
        unlocked=_trial_unlocked(request),
        error=request.args.get("e") == "1",
    )


@app.post("/trial/unlock")
def desktop_trial_unlock():
    """Email gate for /trial — validates the email, adds it to the Kit
    'desktop-trial' tag (local fallback on API failure), sets the unlock
    cookie, and redirects back to /trial with the download revealed."""
    email = (request.form.get("email") or "").strip().lower()
    if not email or len(email) > 254 or not _EMAIL_RE.match(email):
        return redirect("/trial?e=1")
    if not _kit_subscribe_trial(email):
        _record_trial_signup_fallback(email)
    resp = make_response(redirect("/trial"))
    resp.set_cookie(
        _TRIAL_COOKIE, _TRIAL_COOKIE_SIG,
        max_age=180 * 24 * 3600, httponly=True, samesite="Lax",
    )
    return resp


# ── Customer reviews ─────────────────────────────────────────────────
_REVIEW_HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Leave a review &middot; +downloads</title>
<meta name="robots" content="index,follow">
<meta name="description" content="Share your experience with +downloads — the $3.99 one-time media downloader for macOS, Windows and Linux.">
<link rel="canonical" href="https://digitaldownloads.space/review">
<link rel="icon" href="/static/favicon.svg">
<style>
  * { box-sizing: border-box; }
  body { margin:0; background:#1a1818; color:#f0eef0; font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Helvetica,Arial,sans-serif; }
  .wrap { max-width:560px; margin:0 auto; padding:40px 20px 60px; }
  .logo { display:inline-block; font-size:20px; font-weight:800; text-decoration:none; color:#db52a6; margin-bottom:28px; }
  .logo .lo-prefix { color:#f0eef0; }
  h1 { font-size:24px; margin:0 0 8px; }
  .sub { color:#9a9298; font-size:14px; margin:0 0 26px; line-height:1.5; }
  .card { background:#242222; border:1px solid #2e2c2c; border-radius:16px; padding:26px 24px; }
  label.fl { display:block; font-size:13px; color:#c9c2c8; margin:0 0 7px; font-weight:600; }
  input[type=text], textarea {
    width:100%; background:#1a1818; border:1.5px solid #353333; color:#f0eef0;
    padding:11px 13px; border-radius:9px; font-size:14px; outline:none; font-family:inherit;
  }
  input[type=text]:focus, textarea:focus { border-color:#db52a6; }
  textarea { resize:vertical; min-height:96px; line-height:1.5; }
  .field { margin-bottom:18px; }
  .stars { display:inline-flex; flex-direction:row-reverse; }
  .stars input { display:none; }
  .stars label { font-size:36px; color:#3a3636; cursor:pointer; padding:0 3px; transition:color 0.12s; }
  .stars label:hover, .stars label:hover ~ label, .stars input:checked ~ label { color:#bf9b3a; }
  .btn { background:#db52a6; color:#fff; border:none; padding:12px 26px; border-radius:10px;
    font-size:15px; font-weight:700; cursor:pointer; }
  .btn:hover { background:#c9479a; }
  .err { color:#ff6b6b; font-size:13px; margin:0 0 16px; }
  .thanks { text-align:center; padding:14px 0; }
  .thanks .big { font-size:46px; color:#bf9b3a; }
  .note { color:#6f686e; font-size:12px; margin:18px 0 0; line-height:1.5; }
  .back { display:inline-block; margin-top:22px; color:#db52a6; text-decoration:none; font-size:14px; }
  .hp { position:absolute; left:-9999px; }
</style>
</head>
<body>
  <div class="wrap">
    <a class="logo" href="/"><span class="lo-prefix">digital</span>+downloads</a>
    {% if thanks %}
    <div class="card thanks">
      <div class="big">★</div>
      <h1>Thank you!</h1>
      <p class="sub">Your review was submitted and will appear on the site once it's approved. We read every one.</p>
      <a class="back" href="/">&larr; Back to +downloads</a>
    </div>
    {% else %}
    <h1>Leave a review</h1>
    <p class="sub">Enjoying +downloads? Tell other people what you think — a sentence or two is plenty.</p>
    <div class="card">
      {% if error %}<p class="err">Please pick a star rating (1–5) before submitting.</p>{% endif %}
      <form method="post" action="/review">
        <input type="hidden" name="ref" value="{{ ref }}">
        <input type="text" class="hp" name="website" tabindex="-1" autocomplete="off" aria-hidden="true">
        <div class="field">
          <label class="fl">Your rating</label>
          <div class="stars">
            <input type="radio" id="s5" name="rating" value="5" required><label for="s5" title="5 stars">★</label>
            <input type="radio" id="s4" name="rating" value="4"><label for="s4" title="4 stars">★</label>
            <input type="radio" id="s3" name="rating" value="3"><label for="s3" title="3 stars">★</label>
            <input type="radio" id="s2" name="rating" value="2"><label for="s2" title="2 stars">★</label>
            <input type="radio" id="s1" name="rating" value="1"><label for="s1" title="1 star">★</label>
          </div>
        </div>
        <div class="field">
          <label class="fl" for="rvname">Your name <span style="color:#6f686e; font-weight:400;">(optional)</span></label>
          <input type="text" id="rvname" name="name" maxlength="60" placeholder="Anonymous" autocomplete="name">
        </div>
        <div class="field">
          <label class="fl" for="rvbody">Your review <span style="color:#6f686e; font-weight:400;">(optional)</span></label>
          <textarea id="rvbody" name="body" maxlength="1500" placeholder="What do you use +downloads for? What works well?"></textarea>
        </div>
        <button class="btn" type="submit">Submit review</button>
      </form>
      <p class="note">Reviews are moderated before they appear on the site. We don't store your IP or set tracking cookies.</p>
    </div>
    <a class="back" href="/">&larr; Back to +downloads</a>
    {% endif %}
  </div>
</body>
</html>"""


@app.get("/review")
def review_page():
    return render_template_string(
        _REVIEW_HTML,
        thanks=request.args.get("thanks") == "1",
        error=request.args.get("e") == "1",
        ref=(request.args.get("ref") or "")[:40],
    )


@app.post("/review")
def review_submit():
    # Honeypot: bots fill the hidden "website" field, humans never see it.
    if (request.form.get("website") or "").strip():
        return redirect("/review?thanks=1")
    try:
        rating = int(request.form.get("rating") or 0)
    except ValueError:
        rating = 0
    if rating < 1 or rating > 5:
        return redirect("/review?e=1")
    name = (request.form.get("name") or "").strip()[:60]
    body = (request.form.get("body") or "").strip()[:1500]
    source = (request.form.get("ref") or "").strip()[:40]
    add_review(rating, name, body, source)
    threading.Thread(target=_send_review_alert, args=(rating, name, body), daemon=True).start()
    return redirect("/review?thanks=1")


@app.post("/start")
def start():
    data = request.get_json() or {}
    url = (data.get("url") or "").strip()
    job_type = (data.get("type") or "video").strip().lower()
    # Hard pause blocks everyone — used during upstream outages where even
    # paid users would just queue into broken downloads.
    if _load_hard_paused():
        return jsonify({
            "error": "paused",
            "paused": True,
            "message": "The online downloader is temporarily offline while we sort out an upstream issue. The desktop app at digitaldownloads.space is unaffected and runs entirely on your machine."
        }), 503
    # Token holders bypass the maintenance pause. Token comes from body or header.
    client_token = (data.get("token") or request.headers.get("X-Access-Token") or "").strip()
    paused_bypass = False
    if _is_paused():
        if not (client_token and _is_token_valid(client_token)):
            return jsonify({"error": "paused", "paused": True}), 503
        paused_bypass = True
    if not is_valid_url(url):
        return jsonify({"error": "Invalid URL"}), 400
    _BLOCKED_DOMAINS = {
        "pornhub", "xvideos", "xnxx", "xhamster", "redtube", "youporn",
        "tube8", "spankbang", "eporner", "tnaflix", "drtuber", "sunporno",
        "txxx", "hdzog", "hclips", "porntrex", "fuq", "beeg", "porn",
        "xxxbunker", "4tube", "porntube", "slutload", "motherless",
        "heavy-r", "efukt", "bestgore", "theync", "crazyshit",
        "anyporn", "nuvid", "pornone", "sexvid", "empflix", "porndig",
        "alohatube", "pornoxo", "3movs", "ashemaletube", "trannytube",
        "shemalestube", "chaturbate", "stripchat", "bongacams", "cam4",
        "livejasmin", "myfreecams", "camsoda", "onlyfans",
    }
    from urllib.parse import urlparse as _urlparse
    _host = (_urlparse(url).hostname or "").lower()
    if any(d in _host for d in _BLOCKED_DOMAINS):
        return jsonify({"error": "Adult content is not supported."}), 400
    if detect_soundcloud(url) and job_type in {"", "auto", "video", "audio"}:
        job_type = "soundcloud"
    if detect_spotify(url):
        job_type = "spotify"
    if detect_apple_music(url):
        job_type = "apple_music"
    if job_type not in {"video", "audio", "soundcloud", "spotify", "apple_music"}:
        return jsonify({"error": "Invalid type; must be video, audio, soundcloud, spotify, or apple_music"}), 400

    sc_quality = (data.get("sc_quality") or "m4a").strip().lower()
    if sc_quality not in {"m4a", "mp3"}:
        sc_quality = "m4a"
    sc_playlist = bool(data.get("sc_playlist", True))

    spotify_info = None
    if job_type == "spotify":
        try:
            spotify_info = _spotify_fetch_metadata(url)
        except Exception as e:
            return jsonify({"error": f"Spotify API error: {e}"}), 400
        if not spotify_info.get("tracks"):
            return jsonify({"error": "No tracks found in Spotify URL."}), 400

    apple_music_info = None
    if job_type == "apple_music":
        try:
            apple_music_info = _apple_music_fetch_metadata(url)
        except Exception as e:
            return jsonify({"error": f"Apple Music error: {e}"}), 400
        if not apple_music_info.get("tracks"):
            return jsonify({"error": "No tracks found in Apple Music URL."}), 400

    track_count = len((spotify_info or apple_music_info or {}).get("tracks", []))
    if track_count > MAX_PLAYLIST_TRACKS:
        return jsonify({"error": f"Playlist too large ({track_count} tracks). Limit is {MAX_PLAYLIST_TRACKS}."}), 400

    if DISK_CAP_GB > 0:
        try:
            used_gb = _disk_usage_gb(DOWNLOAD_DIR)
            if used_gb >= DISK_CAP_GB:
                return jsonify({"error": "Server storage is full. Try again later."}), 503
        except Exception:
            pass

    ip = _client_ip()
    err, code = _check_ip_limits(ip)
    if err:
        return jsonify({"error": err}), code

    prune_jobs()
    job_id = str(uuid.uuid4())
    with jobs_lock:
        jobs[job_id] = {
            "status": "queued",
            "log": "Queued\u2026",
            "created_at": datetime.utcnow(),
            "file": None,
            "finished_at": None,
            "opened_folder": False,
            "type": job_type,
            "url": url,
            "sc_quality": sc_quality,
            "sc_playlist": sc_playlist,
            "output_paths": [],
            "spotify_info": spotify_info,
            "apple_music_info": apple_music_info,
            "current_index": 0,
            "total_items": track_count,
            "progress_pct": 0,
            "failures": [],
            "client_ip": ip,
        }
        save_jobs()
    with queue_cv:
        if len(job_queue) >= MAX_QUEUE_DEPTH:
            with jobs_lock:
                jobs.pop(job_id, None)
            _release_ip(ip)
            return jsonify({"error": "Queue is full. Try again later."}), 429
        job_queue.append(job_id)
        queue_cv.notify()
    resp = {"job_id": job_id, "status": "queued"}
    if paused_bypass and client_token:
        consumed = _consume_token(client_token)
        if consumed.get("valid"):
            resp["token_remaining"] = consumed.get("remaining")
    return jsonify(resp)

@app.get("/status/<job_id>")
def status(job_id):
    with jobs_lock:
        job = jobs.get(job_id)
        if not job:
            return jsonify({"status": "unknown", "log": "No such job"})
        # return a shallow copy, excluding non-serializable internals
        payload = {k: v for k, v in job.items() if k not in ("process", "cancel_requested", "spotify_info", "apple_music_info", "client_ip")}
        payload["log"] = job.get("log", "")
    payload["queue_position"] = queue_position(job_id)
    with queue_cv:
        payload["queue_length"] = len(job_queue)
    with jobs_lock:
        payload["active_count"] = sum(1 for j in jobs.values() if j.get("status") == "running")
    return jsonify(payload)

@app.get("/download/<job_id>")
def download(job_id):
    with jobs_lock:
        job = jobs.get(job_id)
    if not job:
        abort(404)

    # /web jobs are owned by an account; only that user may fetch the file.
    # Legacy online-tool jobs have no user_id and stay publicly fetchable by id.
    owner_id = job.get("user_id")
    if owner_id is not None:
        _u = _current_web_user(request)
        if not _u or _u["id"] != owner_id:
            abort(403)

    output_paths = job.get("output_paths") or []
    existing = [p for p in output_paths if p and os.path.exists(p) and _is_safe_path(p)]

    if len(existing) > 1:
        total_size = sum(os.path.getsize(p) for p in existing)
        if total_size > 2 * 1024 * 1024 * 1024:
            abort(413)
        first_dir = os.path.dirname(existing[0])
        zip_name = (os.path.basename(first_dir) or "soundcloud_download") + ".zip"
        tmp_dir = tempfile.mkdtemp()
        zip_path = os.path.join(tmp_dir, zip_name)
        try:
            with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_STORED) as zf:
                for fpath in existing:
                    zf.write(fpath, os.path.basename(fpath))
        except Exception:
            shutil.rmtree(tmp_dir, ignore_errors=True)
            abort(500)

        @after_this_request
        def cleanup(response):
            try:
                shutil.rmtree(tmp_dir, ignore_errors=True)
            except Exception:
                pass
            return response

        return send_file(zip_path, as_attachment=True, download_name=zip_name)

    # Single-file fallback (existing behavior)
    if not job.get("file") and not job.get("output_path"):
        abort(404)
    target_path = job.get("output_path") or os.path.join(DOWNLOAD_DIR, job["file"])
    if target_path and os.path.exists(target_path) and _is_safe_path(target_path):
        return send_from_directory(os.path.dirname(target_path), os.path.basename(target_path), as_attachment=True)
    if job.get("file"):
        candidate = os.path.join(DOWNLOAD_DIR, os.path.basename(job["file"]))
        if os.path.exists(candidate) and _is_safe_path(candidate):
            return send_from_directory(DOWNLOAD_DIR, os.path.basename(job["file"]), as_attachment=True)
    abort(404)

@app.get("/file/<job_id>")
def download_single(job_id):
    with jobs_lock:
        job = jobs.get(job_id)
    if not job:
        abort(404)
    path = job.get("output_path") or (job.get("output_paths") or [None])[0]
    if not path or not os.path.exists(path) or not _is_safe_path(path):
        abort(404)
    return send_file(path, as_attachment=True)

@app.get("/history")
def history():
    try:
        limit = int(request.args.get("limit", "10"))
    except ValueError:
        limit = 10
    items = load_history()[-limit:]
    for item in items:
        if item.get("output_path"):
            item["output_path"] = os.path.basename(item["output_path"])
        if item.get("output_paths"):
            item["output_paths"] = [os.path.basename(p) for p in item["output_paths"] if p]
    return jsonify({"items": items[::-1]})

@app.post("/cancel")
def cancel():
    data = request.get_json() or {}
    job_id = (data.get("job_id") or "").strip()
    if not job_id:
        return jsonify({"error": "job_id required"}), 400
    removed = False
    with queue_cv:
        for idx, jid in enumerate(list(job_queue)):
            if jid == job_id:
                job_queue.remove(jid)
                removed = True
                break
    with jobs_lock:
        job = jobs.get(job_id)
        if not job:
            return jsonify({"error": "Unknown job"}), 404
        if removed:
            job["status"] = "cancelled"
            job["log"] = "Cancelled before start"
            _release_ip(job.get("client_ip"))
        elif job.get("status") == "running":
            proc = job.get("process")
            job["cancel_requested"] = True
            job["status"] = "cancelled"
            if proc and proc.poll() is None:
                proc.terminate()
        else:
            return jsonify({"error": "Job not cancellable"}), 400
    save_jobs()
    return jsonify({"status": "cancelled"})

@app.get("/job-log/<job_id>")
def job_log(job_id):
    if not re.fullmatch(r'[0-9a-f\-]{36}', job_id):
        abort(400)
    tail = request.args.get("tail", "200")
    path = job_log_path(job_id)
    if not path.exists():
        return jsonify({"error": "log not found"}), 404
    try:
        tail_n = int(tail)
    except ValueError:
        tail_n = 200
    lines = path.read_text(encoding="utf-8").splitlines()
    if tail_n > 0:
        lines = lines[-tail_n:]
    return jsonify({"log": "\n".join(lines)})

@app.get("/health")
def health():
    with jobs_lock:
        running = sum(1 for j in jobs.values() if j.get("status") == "running")
    with queue_cv:
        qlen = len(job_queue)
    return jsonify({"queue_length": qlen, "running": running, "version": VERSION})

@app.get("/admin")
def admin_page():
    if not COOKIES_PASSWORD:
        abort(503)
    return render_template_string(ADMIN_HTML)


@app.post("/upload-cookies")
def upload_cookies():
    if not COOKIES_PASSWORD:
        abort(503)
    if not hmac.compare_digest(request.form.get("password", ""), COOKIES_PASSWORD):
        return jsonify({"error": "Invalid password"}), 403
    if not COOKIES_PATH:
        return jsonify({"error": "YT_UI_COOKIES not configured"}), 400
    f = request.files.get("cookies")
    if not f:
        return jsonify({"error": "No file provided"}), 400
    f.save(COOKIES_PATH)
    return jsonify({"ok": True})


@app.post("/admin/builds/upload")
def admin_builds_upload():
    if not COOKIES_PASSWORD:
        abort(503)
    if not hmac.compare_digest(request.form.get("password", ""), COOKIES_PASSWORD):
        return jsonify({"error": "Invalid password"}), 403
    os_key = request.form.get("os", "")
    if os_key not in _OS_ORDER:
        return jsonify({"error": "Invalid OS"}), 400
    edition = request.form.get("edition", "full")
    if edition not in ("full", "trial"):
        return jsonify({"error": "Invalid edition"}), 400
    builds_dir = _builds_dir_for(edition)
    f = request.files.get("build")
    if not f or not f.filename:
        return jsonify({"error": "No file provided"}), 400
    fn = secure_filename(f.filename)
    if not fn:
        return jsonify({"error": "Unusable filename"}), 400
    builds_dir.mkdir(parents=True, exist_ok=True)
    f.save(builds_dir / fn)
    m = _load_builds_manifest(builds_dir)
    old = m.get(os_key)
    m[os_key] = fn
    _save_builds_manifest(m, builds_dir)
    if old and old != fn:
        _maybe_delete_build_file(old, m, builds_dir)
    return jsonify({"ok": True, "filename": fn})


@app.post("/admin/builds/delete")
def admin_builds_delete():
    if not COOKIES_PASSWORD:
        abort(503)
    data = request.get_json(silent=True) or {}
    if not hmac.compare_digest(data.get("password", ""), COOKIES_PASSWORD):
        return jsonify({"error": "Invalid password"}), 403
    os_key = data.get("os", "")
    if os_key not in _OS_ORDER:
        return jsonify({"error": "Invalid OS"}), 400
    edition = data.get("edition", "full")
    if edition not in ("full", "trial"):
        return jsonify({"error": "Invalid edition"}), 400
    builds_dir = _builds_dir_for(edition)
    m = _load_builds_manifest(builds_dir)
    old = m.get(os_key)
    m[os_key] = ""
    _save_builds_manifest(m, builds_dir)
    if old:
        _maybe_delete_build_file(old, m, builds_dir)
    return jsonify({"ok": True})


@app.post("/admin/stats")
def admin_stats():
    if not COOKIES_PASSWORD:
        abort(503)
    data = request.get_json(silent=True) or {}
    if not hmac.compare_digest(data.get("password", ""), COOKIES_PASSWORD):
        return jsonify({"error": "Invalid password"}), 403
    history = load_history()
    by_status: dict = {}
    by_type: dict = {}
    for item in history:
        s = item.get("final_status", "unknown")
        t = item.get("type", "unknown")
        by_status[s] = by_status.get(s, 0) + 1
        by_type[t] = by_type.get(t, 0) + 1
    with jobs_lock:
        running = sum(1 for j in jobs.values() if j.get("status") == "running")
        active_jobs = [
            {
                "job_id": jid,
                "status": j.get("status"),
                "type": j.get("type"),
                "url": j.get("url"),
                "progress_pct": j.get("progress_pct", 0),
                "created_at": str(j.get("created_at", "")),
            }
            for jid, j in jobs.items()
            if j.get("status") in ("running", "queued")
        ]
    with queue_cv:
        qlen = len(job_queue)
    return jsonify({
        "version": VERSION,
        "running": running,
        "queue_length": qlen,
        "total_history": len(history),
        "by_status": by_status,
        "by_type": by_type,
        "recent": history[-50:][::-1],
        "active_jobs": active_jobs,
        "pageviews": _pageview_analytics(),
        "launch": _launch_analytics(),
        "builds": _list_desktop_builds(),
        "trial_builds": _list_desktop_builds(DESKTOP_BUILDS_TRIAL_DIR),
        "pending_reviews": pending_reviews(),
        "approved_reviews": approved_reviews(),
        "review_aggregate": review_aggregate(),
    })


# ── Desktop / iOS telemetry endpoints ───────────────────────────────────────────
# Restored after the urapages backend was decommissioned (2026-07-06). Existing
# desktop installs still call urapages.com/{api/ping,api/subscribe,r/ios-qr}; those
# hosts are nginx-proxied to this app, so the whole install base is recaptured
# without a desktop release. New builds call digitaldownloads.space directly.
def _cors(resp):
    resp.headers["Access-Control-Allow-Origin"] = "*"
    resp.headers["Access-Control-Allow-Methods"] = "POST, GET, OPTIONS"
    resp.headers["Access-Control-Allow-Headers"] = "Content-Type"
    resp.headers["Access-Control-Max-Age"] = "86400"
    return resp

@app.route("/api/ping", methods=["POST", "OPTIONS"])
def api_ping():
    """Anonymous desktop launch ping: {app, version, os, edition, install_id}. No PII —
    install_id is a random per-install UUID for unique-install counting."""
    if request.method == "OPTIONS":
        return _cors(make_response("", 204))
    d = request.get_json(force=True, silent=True) or {}
    iid = "".join(c for c in str(d.get("install_id") or "")[:64] if c.isalnum() or c == "-")
    _record_launch(
        str(d.get("app") or "")[:64],
        str(d.get("version") or "")[:32],
        str(d.get("os") or "")[:64],
        str(d.get("edition") or "full")[:16],
        (request.headers.get("User-Agent") or "")[:200],
        iid,
    )
    return _cors(jsonify({"ok": True}))

@app.route("/api/subscribe", methods=["POST", "OPTIONS"])
def api_subscribe():
    """In-app 'subscribe to updates' modal → Kit general form. CORS'd because the
    desktop UI fetches this cross-origin from its localhost page."""
    if request.method == "OPTIONS":
        return _cors(make_response("", 204))
    d = request.get_json(force=True, silent=True) or {}
    email = (d.get("email") or "").strip()
    source = str(d.get("source") or "")[:64]
    if not email or len(email) > 254 or not _EMAIL_RE.match(email):
        resp = _cors(jsonify({"ok": False, "error": "invalid_email"}))
        return resp, 400
    if not _kit_subscribe_general(email):
        _record_subscribe_fallback(email, source)
    return _cors(jsonify({"ok": True}))

@app.route("/r/ios-qr")
def r_ios_qr():
    """iOS 'Get +media' QR/banner deep link → App Store (records an anonymous scan)."""
    _record_ios_scan(
        str(request.args.get("s") or "")[:64],
        (request.headers.get("User-Agent") or "")[:200],
    )
    return redirect(IOS_APP_STORE_URL, code=302)


def _web_app_stats():
    """Aggregate every /web data point for the admin Web App tab."""
    now = int(time.time())
    d7, d30 = now - 7 * 86400, now - 30 * 86400
    today0 = now - (now % 86400)  # midnight UTC today
    out = {"generated_at": now}
    with _users_lock, _users_conn() as conn:
        def scalar(q, args=()):
            r = conn.execute(q, args).fetchone()
            return r[0] if r and r[0] is not None else 0

        out["users"] = {
            "total": scalar("SELECT COUNT(*) FROM users"),
            "new_7d": scalar("SELECT COUNT(*) FROM users WHERE created_at >= ?", (d7,)),
            "new_30d": scalar("SELECT COUNT(*) FROM users WHERE created_at >= ?", (d30,)),
            "active_7d": scalar("SELECT COUNT(DISTINCT user_id) FROM sessions WHERE last_seen >= ?", (d7,)),
            "active_30d": scalar("SELECT COUNT(DISTINCT user_id) FROM sessions WHERE last_seen >= ?", (d30,)),
        }
        total_items = scalar("SELECT COUNT(*) FROM library_items")
        with_items = scalar("SELECT COUNT(DISTINCT user_id) FROM library_items")
        out["library"] = {
            "total_items": total_items,
            "users_with_items": with_items,
            "avg_per_user": round(total_items / with_items, 1) if with_items else 0,
        }
        out["downloads"] = {
            "total": scalar("SELECT COUNT(*) FROM web_events WHERE event='download'"),
            "today": scalar("SELECT COUNT(*) FROM web_events WHERE event='download' AND created_at >= ?", (today0,)),
            "last_7d": scalar("SELECT COUNT(*) FROM web_events WHERE event='download' AND created_at >= ?", (d7,)),
            "last_30d": scalar("SELECT COUNT(*) FROM web_events WHERE event='download' AND created_at >= ?", (d30,)),
            "by_platform": {(r[0] or "unknown"): r[1] for r in conn.execute("SELECT platform, COUNT(*) FROM web_events WHERE event='download' GROUP BY platform")},
            "by_format": {(r[0] or "unknown"): r[1] for r in conn.execute("SELECT fmt, COUNT(*) FROM web_events WHERE event='download' GROUP BY fmt")},
            "by_source": {(r[0] or "unknown"): r[1] for r in conn.execute("SELECT source, COUNT(*) FROM web_events WHERE event='download' GROUP BY source")},
            "daily": [{"day": r[0], "count": r[1]} for r in conn.execute(
                "SELECT date(created_at,'unixepoch') d, COUNT(*) FROM web_events WHERE event='download' AND created_at >= ? GROUP BY d ORDER BY d", (d30,))],
        }
        out["activity_7d"] = {r[0]: r[1] for r in conn.execute(
            "SELECT event, COUNT(*) FROM web_events WHERE created_at >= ? GROUP BY event", (d7,))}
        day = datetime.utcnow().strftime("%Y-%m-%d")
        out["today_cap_hitters"] = scalar(
            "SELECT COUNT(*) FROM usage WHERE day=? AND count >= ?", (day, WEB_TIER_LIMITS["free"]["daily"]))
        out["recent"] = [
            {"event": r[0], "platform": r[1], "fmt": r[2], "source": r[3], "detail": r[4], "created_at": r[5]}
            for r in conn.execute(
                "SELECT event, platform, fmt, source, detail, created_at FROM web_events ORDER BY id DESC LIMIT 25")
        ]
    return out


@app.post("/admin/web-stats")
def admin_web_stats():
    if not COOKIES_PASSWORD:
        abort(503)
    data = request.get_json(silent=True) or {}
    if not hmac.compare_digest(data.get("password", ""), COOKIES_PASSWORD):
        return jsonify({"error": "Invalid password"}), 403
    return jsonify(_web_app_stats())


@app.post("/admin/clear-history")
def admin_clear_history():
    if not COOKIES_PASSWORD:
        abort(503)
    data = request.get_json(silent=True) or {}
    if not hmac.compare_digest(data.get("password", ""), COOKIES_PASSWORD):
        return jsonify({"error": "Invalid password"}), 403
    with open(HISTORY_PATH, "w", encoding="utf-8") as f:
        json.dump([], f)
    return jsonify({"ok": True, "message": "History cleared"})


@app.get("/service-status")
def service_status():
    return jsonify({"paused": _is_paused()})


@app.post("/token-unlock")
def token_unlock():
    data = request.get_json(silent=True) or {}
    token = (data.get("token") or "").strip()
    if not token or not TOKEN_INTERNAL_SECRET:
        return jsonify({"valid": False, "reason": "invalid"})
    try:
        body = json.dumps({"token": token}).encode()
        req = urllib.request.Request(
            f"{PAYMENT_APP_URL}/payment/api/access/internal/token/check",
            data=body,
            headers={"Content-Type": "application/json", "x-internal-secret": TOKEN_INTERNAL_SECRET, "x-forwarded-proto": "https"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=3) as resp:
            result = json.loads(resp.read())
        if result.get("valid"):
            _remember_valid_token(token)
        return jsonify(result)
    except Exception:
        return jsonify({"valid": False, "reason": "service_unavailable"})


@app.get("/admin/debug-job/<job_id>")
def admin_debug_job(job_id):
    if not COOKIES_PASSWORD:
        abort(503)
    pw = request.args.get("pw", "")
    if not hmac.compare_digest(pw, COOKIES_PASSWORD):
        return jsonify({"error": "Invalid password"}), 403
    if not re.fullmatch(r'[0-9a-f\-]{36}', job_id):
        abort(400)
    with jobs_lock:
        job = jobs.get(job_id)
    if not job:
        return jsonify({"error": "Unknown job"}), 404
    # Sanitize internal fields that aren't JSON-serializable.
    sanitized = {}
    for k, v in job.items():
        if k in ("process", "cancel_requested"):
            continue
        try:
            json.dumps(v, default=str)
            sanitized[k] = v
        except Exception:
            sanitized[k] = str(v)
    log_path = job_log_path(job_id)
    full_log = ""
    if log_path.exists():
        try:
            full_log = log_path.read_text(encoding="utf-8", errors="replace")
        except Exception:
            full_log = ""
    return jsonify({"job": json.loads(json.dumps(sanitized, default=str)), "full_log": full_log})


@app.post("/admin/pause")
def admin_pause():
    global _service_paused, _pause_cache_at
    if not COOKIES_PASSWORD:
        abort(503)
    data = request.get_json(silent=True) or {}
    if not hmac.compare_digest(data.get("password", ""), COOKIES_PASSWORD):
        return jsonify({"error": "Invalid password"}), 403
    new_val = bool(data.get("paused", True))
    with _pause_lock:
        _service_paused = new_val
        _pause_cache_at = time.time()
    _save_paused(new_val)
    return jsonify({"ok": True, "paused": new_val})


@app.post("/admin/review/<int:review_id>/<action>")
def admin_review_action(review_id, action):
    """Moderate a customer review. action ∈ approve | deny. Approved reviews show
    on the landing page; denied ones are hidden but kept for the record."""
    if not COOKIES_PASSWORD:
        abort(503)
    data = request.get_json(silent=True) or {}
    if not hmac.compare_digest(data.get("password", ""), COOKIES_PASSWORD):
        return jsonify({"error": "Invalid password"}), 403
    status = {"approve": "approved", "deny": "denied"}.get(action)
    if not status:
        return jsonify({"error": "Unknown action"}), 400
    if not set_review_status(review_id, status):
        return jsonify({"error": "Update failed"}), 500
    return jsonify({"ok": True, "status": status})


WEB_HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>+downloads &bull; web</title>
<meta name="description" content="Download music and video to your device and build a library that follows you everywhere.">
<link rel="icon" href="/static/favicon.svg">
<style>
  :root{ --bg:#1a1818; --card:#242222; --bd:#2e2c2c; --tx:#f0eef0; --pink:#db52a6; --pink2:#c9479a; --mut:#a49ea2; --ok:#48c78e; --err:#ff6b6b; }
  *{ box-sizing:border-box; }
  body{ margin:0; background:var(--bg); color:var(--tx); font:16px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif; -webkit-font-smoothing:antialiased; padding:env(safe-area-inset-top) 0 env(safe-area-inset-bottom); }
  .wrap{ max-width:680px; margin:0 auto; padding:20px 16px 64px; }
  header{ display:flex; align-items:center; justify-content:space-between; margin-bottom:22px; }
  .logo{ font-weight:800; font-size:20px; text-decoration:none; color:var(--pink); letter-spacing:-.2px; }
  .lo-prefix{ color:var(--tx); }
  .muted{ color:var(--mut); }
  .card{ background:var(--card); border:1px solid var(--bd); border-radius:14px; padding:18px; margin-bottom:16px; }
  h1{ font-size:22px; margin:0 0 4px; }
  h2{ font-size:15px; text-transform:uppercase; letter-spacing:.08em; color:var(--mut); margin:0 0 12px; }
  label{ display:block; font-size:13px; color:var(--mut); margin:10px 0 4px; }
  input,select{ width:100%; background:#1c1a1a; border:1px solid var(--bd); border-radius:10px; color:var(--tx); padding:12px 14px; font-size:16px; }
  input:focus,select:focus{ outline:none; border-color:var(--pink); }
  button{ width:100%; background:var(--pink); color:#fff; border:0; border-radius:10px; padding:13px 16px; font-size:16px; font-weight:700; cursor:pointer; margin-top:14px; }
  button:hover{ background:var(--pink2); }
  button.ghost{ background:transparent; border:1px solid var(--bd); color:var(--tx); font-weight:600; }
  button:disabled{ opacity:.5; cursor:default; }
  .row{ display:flex; gap:10px; }
  .row>*{ flex:1; }
  .link{ color:var(--pink); cursor:pointer; text-decoration:underline; background:none; border:0; width:auto; padding:0; margin:0; font-size:14px; }
  .msg{ font-size:14px; margin-top:10px; min-height:1.2em; }
  .msg.err{ color:var(--err); }
  .msg.ok{ color:var(--ok); }
  .pill{ font-size:12px; padding:3px 9px; border-radius:999px; background:#332630; color:var(--pink); font-weight:700; text-transform:uppercase; letter-spacing:.05em; }
  .status{ font-size:14px; color:var(--mut); margin-top:12px; white-space:pre-wrap; word-break:break-word; }
  .bar{ height:6px; background:#1c1a1a; border-radius:6px; overflow:hidden; margin-top:8px; }
  .bar>i{ display:block; height:100%; width:0; background:var(--pink); transition:width .3s; }
  .lib{ display:grid; grid-template-columns:1fr; gap:8px; }
  .item{ display:flex; gap:12px; align-items:center; background:#1f1d1d; border:1px solid var(--bd); border-radius:10px; padding:10px 12px; }
  .item .cov{ width:46px; height:46px; border-radius:8px; object-fit:cover; background:#2a2727; flex:0 0 auto; }
  .item .meta{ min-width:0; flex:1; }
  .item .t{ font-weight:600; white-space:nowrap; overflow:hidden; text-overflow:ellipsis; }
  .item .a{ font-size:13px; color:var(--mut); white-space:nowrap; overflow:hidden; text-overflow:ellipsis; }
  .item .del{ background:none; border:0; color:var(--mut); width:auto; margin:0; padding:6px; font-size:18px; cursor:pointer; }
  .ios{ background:linear-gradient(135deg,#332630,#241f28); border:1px solid #4a3346; border-radius:12px; padding:14px; margin-bottom:16px; font-size:14px; }
  .ios a{ color:var(--pink); font-weight:700; }
  .tour{ margin-bottom:16px; }
  .tour-h{ font-size:24px; line-height:1.2; margin:2px 0 6px; }
  .tour-sub{ color:var(--mut); margin:0 0 16px; font-size:15px; }
  .feat{ display:grid; gap:10px; margin-bottom:14px; }
  .fcard{ display:flex; gap:12px; align-items:flex-start; background:var(--card); border:1px solid var(--bd); border-radius:12px; padding:12px 14px; }
  .fi{ width:8px; height:8px; border-radius:3px; background:var(--pink); margin-top:7px; flex:0 0 auto; }
  .fcard b{ display:block; font-size:15px; margin-bottom:1px; }
  .fcard span{ color:var(--mut); font-size:13px; }
  .peek{ background:var(--card); border:1px solid var(--bd); border-radius:12px; padding:12px 14px; margin-bottom:18px; }
  .peek-label{ font-size:11px; text-transform:uppercase; letter-spacing:.12em; color:var(--mut); margin-bottom:6px; }
  .peek-item{ display:flex; gap:12px; align-items:center; margin:9px 0; }
  .peek-cov{ width:42px; height:42px; border-radius:8px; flex:0 0 auto; }
  .peek-item b{ display:block; font-size:14px; }
  .peek-item span{ color:var(--mut); font-size:12px; }
  .tour-cta{ text-align:center; color:var(--mut); font-size:13px; margin:0 0 6px; }
  .bmodal{ position:fixed; inset:0; background:rgba(0,0,0,.62); display:none; align-items:center; justify-content:center; padding:22px; z-index:200; }
  .bmodal.show{ display:flex; }
  .bmodal .bx{ background:var(--card); border:1px solid var(--bd); border-radius:16px; padding:24px; max-width:340px; text-align:center; }
  .bmodal .badge{ display:inline-block; background:var(--pink); color:#fff; font-size:11px; font-weight:800; letter-spacing:.12em; padding:4px 11px; border-radius:999px; margin-bottom:12px; }
  .bmodal h3{ margin:0 0 8px; font-size:18px; }
  .bmodal p{ color:var(--mut); font-size:14px; margin:0 0 16px; line-height:1.5; }
  .bmodal .report{ display:inline-block; color:var(--pink); font-weight:700; text-decoration:none; margin-bottom:16px; font-size:14px; }
  .hide{ display:none; }
  .top{ display:flex; align-items:center; justify-content:space-between; gap:10px; }
  .top .em{ font-size:13px; color:var(--mut); overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
  footer{ text-align:center; color:var(--mut); font-size:12px; margin-top:24px; }
  footer a{ color:var(--mut); }
</style>
</head>
<body>
<div class="wrap">
  <header>
    <a class="logo" href="/"><span class="lo-prefix">digital</span>+downloads</a>
    <span class="muted" style="font-size:13px;">web <b style="color:var(--pink)">beta</b></span>
  </header>

  <!-- Signed out -->
  <section id="auth" class="hide">
    <div class="tour">
      <h1 class="tour-h">Your music. On every device.</h1>
      <p class="tour-sub">Paste a link, download straight to your device, and build a library that follows you everywhere. Free &mdash; 10 downloads a day.</p>
      <div class="feat">
        <div class="fcard"><div class="fi"></div><div><b>Download anything</b><span>YouTube, SoundCloud, Spotify, Apple Music &mdash; audio or video.</span></div></div>
        <div class="fcard"><div class="fi"></div><div><b>A library that follows you</b><span>Covers, artists and playlists, synced across your devices.</span></div></div>
        <div class="fcard"><div class="fi"></div><div><b>Plays offline in +media</b><span>Files land on your phone and play without a connection.</span></div></div>
      </div>
      <div class="peek">
        <div class="peek-label">a peek inside your library</div>
        <div class="peek-item"><div class="peek-cov" style="background:linear-gradient(135deg,#db52a6,#9b3adb);"></div><div><b>Blinding Lights</b><span>The Weeknd</span></div></div>
        <div class="peek-item"><div class="peek-cov" style="background:linear-gradient(135deg,#bf9b3a,#db52a6);"></div><div><b>Levitating</b><span>Dua Lipa</span></div></div>
        <div class="peek-item"><div class="peek-cov" style="background:linear-gradient(135deg,#48c78e,#9b3adb);"></div><div><b>As It Was</b><span>Harry Styles</span></div></div>
      </div>
      <p class="tour-cta">Create a free account to start &mdash; it takes seconds.</p>
    </div>
    <div class="card">
      <h1 id="authTitle">Sign in</h1>
      <p class="muted" id="authSub">Your library follows you across every device.</p>
      <label>Email</label>
      <input id="email" type="email" autocomplete="email" inputmode="email" placeholder="you@example.com">
      <label>Password</label>
      <input id="password" type="password" autocomplete="current-password" placeholder="8+ characters">
      <button id="authBtn">Sign in</button>
      <div class="msg" id="authMsg"></div>
      <p style="margin:14px 0 0;"><button class="link" id="authToggle">New here? Create an account</button></p>
      <div style="border-top:1px solid var(--bd); margin:16px 0 0; padding-top:14px;">
        <button class="ghost" id="magicBtn">Email me a sign-in link</button>
        <div class="msg" id="magicMsg"></div>
      </div>
    </div>
  </section>

  <!-- Signed in -->
  <section id="app" class="hide">
    <div class="card">
      <div class="top">
        <div>
          <span class="pill" id="tierPill">free</span>
          <span class="em" id="userEmail"></span>
        </div>
        <button class="link" id="logoutBtn">Log out</button>
      </div>
      <p class="muted" id="quota" style="margin:10px 0 0; font-size:13px;"></p>
    </div>

    <div class="ios hide" id="iosBanner">
      Downloads open in the <a href="__IOS_URL__">+media</a> app and play offline, right on your phone.
    </div>

    <div class="card" id="dlCard">
      <h2>Download</h2>
      <label>Paste a link</label>
      <input id="url" type="url" inputmode="url" autocapitalize="off" placeholder="YouTube, SoundCloud, Spotify, Apple Music…">
      <button id="dlBtn">Download</button>
      <div class="status hide" id="status"></div>
      <div class="bar hide" id="barWrap"><i id="bar"></i></div>
      <div class="msg" id="dlMsg"></div>
    </div>

    <div class="card hide" id="desktopCard">
      <h2>Best on your phone</h2>
      <p class="muted" style="font-size:15px; margin:0;">This web app downloads straight to your iPhone or iPad. On a computer, get the full <b style="color:var(--tx)">+downloads</b> app &mdash; a one-time <b style="color:var(--pink)">$3.99</b>, with video and faster downloads.</p>
      <a href="/" style="text-decoration:none;"><button style="margin-top:14px;">Get the desktop app &rarr;</button></a>
    </div>

    <div class="card" id="libCard">
      <h2>Your library</h2>
      <div class="lib" id="lib"></div>
      <p class="muted hide" id="libEmpty" style="font-size:14px;">Nothing saved yet. Your downloads show up here.</p>
    </div>
  </section>

  <div class="bmodal" id="betaModal">
    <div class="bx">
      <div class="badge">BETA</div>
      <h3>Heads up — this is brand new</h3>
      <p>The web app is in beta, so downloads might not always work yet. If something breaks, please let me know — it really helps.</p>
      <a class="report" href="mailto:digitalsov2026@gmail.com?subject=%2Bdownloads%20web%20beta%20bug">Report a bug</a>
      <button id="betaOk">Got it</button>
    </div>
  </div>

  <footer>
    <a href="/privacy">Privacy</a> &bull; <a href="/terms">Terms</a> &bull; <a href="mailto:digitalsov2026@gmail.com?subject=%2Bdownloads%20web%20beta%20bug">Report a bug</a>
  </footer>
</div>

<script>
var isSignup = false;
var poll = null;
var isIOS = /iPad|iPhone|iPod/.test(navigator.userAgent) || (navigator.platform === 'MacIntel' && navigator.maxTouchPoints > 1);
var IOS_APP_STORE_URL = "__IOS_URL__";

function $(id){ return document.getElementById(id); }
function show(el){ el.classList.remove('hide'); }
function hide(el){ el.classList.add('hide'); }

async function api(path, method, body){
  var opt = { method: method || 'GET', credentials: 'same-origin', headers: {} };
  if (body){ opt.headers['Content-Type'] = 'application/json'; opt.body = JSON.stringify(body); }
  var r = await fetch(path, opt);
  var j = {};
  try { j = await r.json(); } catch(e){}
  return { ok: r.ok, status: r.status, data: j };
}

function setMsg(el, text, kind){ el.textContent = text || ''; el.className = 'msg' + (kind ? ' ' + kind : ''); }

async function checkMe(){
  var r = await api('/web/me');
  if (r.ok){ renderUser(r.data); show($('app')); hide($('auth')); setupPlatform(); loadLibrary(); }
  else { show($('auth')); hide($('app')); }
}

// The web app downloads client-direct into +media, which is iPhone/iPad only.
// On a computer there's no cheap path, so send them to the paid desktop app.
function setupPlatform(){
  if (isIOS){ show($('dlCard')); show($('libCard')); hide($('desktopCard')); }
  else { hide($('dlCard')); hide($('libCard')); show($('desktopCard')); }
}

function renderUser(u){
  $('userEmail').textContent = u.email;
  $('tierPill').textContent = u.tier;
  var left = Math.max(0, u.daily_limit - u.used_today);
  $('quota').textContent = u.tier === 'pro'
    ? 'Priority downloads • ' + u.used_today + ' today'
    : left + ' of ' + u.daily_limit + ' downloads left today';
  if (isIOS) show($('iosBanner'));
}

$('authToggle').onclick = function(){
  isSignup = !isSignup;
  $('authTitle').textContent = isSignup ? 'Create account' : 'Sign in';
  $('authBtn').textContent = isSignup ? 'Create account' : 'Sign in';
  $('authToggle').textContent = isSignup ? 'Have an account? Sign in' : 'New here? Create an account';
  $('password').autocomplete = isSignup ? 'new-password' : 'current-password';
  setMsg($('authMsg'), '');
};

$('authBtn').onclick = async function(){
  var email = $('email').value.trim(), password = $('password').value;
  if (!email || !password){ setMsg($('authMsg'), 'Enter your email and password.', 'err'); return; }
  $('authBtn').disabled = true;
  var r = await api(isSignup ? '/web/signup' : '/web/login', 'POST', { email: email, password: password });
  $('authBtn').disabled = false;
  if (r.ok){ $('password').value=''; checkMe(); }
  else { setMsg($('authMsg'), r.data.error || 'Something went wrong.', 'err'); }
};

$('magicBtn').onclick = async function(){
  var email = $('email').value.trim();
  if (!email){ setMsg($('magicMsg'), 'Enter your email above first.', 'err'); return; }
  $('magicBtn').disabled = true;
  var r = await api('/web/magic/request', 'POST', { email: email });
  $('magicBtn').disabled = false;
  if (!r.ok){ setMsg($('magicMsg'), r.data.error || 'Could not send the link.', 'err'); return; }
  if (r.data.dev_link){
    $('magicMsg').innerHTML = 'Dev link ready: <a class="link" href="' + esc(r.data.dev_link) + '">tap to sign in</a>';
    $('magicMsg').className = 'msg ok';
  } else {
    setMsg($('magicMsg'), 'Check your email for a sign-in link.', 'ok');
  }
};

$('logoutBtn').onclick = async function(){
  await api('/web/logout', 'POST');
  location.reload();
};

$('dlBtn').onclick = function(){
  var url = $('url').value.trim();
  if (!url){ setMsg($('dlMsg'), 'Paste a link first.', 'err'); return; }
  // Web is audio-only, iPhone/iPad only — the download opens in +media.
  mobileHandoff(url, 'audio');
};

// iPhone/iPad: resolve, then open the download in the +media app. If +media
// isn't installed, fall back to the App Store.
async function mobileHandoff(url, type){
  setMsg($('dlMsg'), '');
  $('dlBtn').disabled = true;
  show($('status')); $('status').textContent = 'Preparing…';
  var r = await api('/web/api/resolve', 'POST', { url: url, type: type });
  $('dlBtn').disabled = false; hide($('status'));
  if (!r.ok || !r.data.handoff_id){
    setMsg($('dlMsg'), r.data.message || r.data.error || 'Could not prepare that link.', 'err');
    return;
  }
  if (typeof r.data.used_today !== 'undefined' && r.data.daily_limit)
    renderUser({ email: $('userEmail').textContent, tier: $('tierPill').textContent, used_today: r.data.used_today, daily_limit: r.data.daily_limit });
  openInMedia(r.data.handoff_id);
}

function openInMedia(hid){
  setMsg($('dlMsg'), 'Opening in +media…', 'ok');
  var left = false;
  function gone(){ left = true; }
  document.addEventListener('visibilitychange', gone);
  window.addEventListener('pagehide', gone);
  window.addEventListener('blur', gone);
  // If the app took over, the page backgrounds and `left` is true. Otherwise the
  // app isn't installed — send them to the App Store to get +media.
  setTimeout(function(){
    document.removeEventListener('visibilitychange', gone);
    window.removeEventListener('pagehide', gone);
    window.removeEventListener('blur', gone);
    if (!left && !document.hidden){
      setMsg($('dlMsg'), 'Get the free +media app to save your downloads, then tap Download again.', 'err');
      window.location.href = IOS_APP_STORE_URL;
    }
  }, 1600);
  window.location.href = 'space-digitaldownloads://download?h=' + encodeURIComponent(hid);
}

// Desktop browser: server-side download (browsers can't fetch googlevideo directly).
async function desktopDownload(url, type){
  setMsg($('dlMsg'), '');
  $('dlBtn').disabled = true;
  show($('status')); $('status').textContent = 'Starting…';
  var r = await api('/web/start', 'POST', { url: url, type: type });
  if (!r.ok){
    $('dlBtn').disabled = false; hide($('status'));
    setMsg($('dlMsg'), r.data.message || r.data.error || 'Could not start.', 'err');
    return;
  }
  if (typeof r.data.used_today !== 'undefined' && r.data.daily_limit)
    renderUser({ email: $('userEmail').textContent, tier: $('tierPill').textContent, used_today: r.data.used_today, daily_limit: r.data.daily_limit });
  watch(r.data.job_id, url);
}

function watch(jobId, sourceUrl){
  show($('barWrap'));
  if (poll) clearInterval(poll);
  poll = setInterval(async function(){
    var r = await api('/status/' + jobId);
    var j = r.data || {};
    $('status').textContent = (j.phase || j.status || '') + (j.log ? '' : '');
    if (typeof j.progress_pct === 'number') $('bar').style.width = j.progress_pct + '%';
    if (j.status === 'done'){
      clearInterval(poll); poll = null;
      $('bar').style.width = '100%';
      finish(jobId, sourceUrl, j);
    } else if (j.status === 'error'){
      clearInterval(poll); poll = null;
      $('dlBtn').disabled = false; hide($('barWrap')); hide($('status'));
      setMsg($('dlMsg'), (j.log || 'Download failed.').split('\n').pop().slice(0, 200), 'err');
    }
  }, 1500);
}

function titleFrom(job, url){
  var paths = job.output_paths || [];
  if (paths.length){
    var name = paths[0].split('/').pop();
    return name.replace(/\.[a-z0-9]+$/i, '').replace(/\s*\[[^\]]+\]\s*$/, '').trim() || url;
  }
  return url;
}

async function finish(jobId, sourceUrl, job){
  $('dlBtn').disabled = false;
  hide($('barWrap')); hide($('status'));
  setMsg($('dlMsg'), 'Saved. Check your downloads.', 'ok');
  // Trigger the browser download (lands in Files on iOS, Downloads on desktop).
  var a = document.createElement('a');
  a.href = '/download/' + jobId; a.download = '';
  document.body.appendChild(a); a.click(); a.remove();
  // Record the metadata-only library entry (no audio stored server-side).
  await api('/web/api/library', 'POST', { source_url: sourceUrl, title: titleFrom(job, sourceUrl) });
  $('url').value = '';
  loadLibrary();
}

async function loadLibrary(){
  var r = await api('/web/api/library');
  var items = (r.data && r.data.items) || [];
  var lib = $('lib'); lib.innerHTML = '';
  if (!items.length){ show($('libEmpty')); return; }
  hide($('libEmpty'));
  items.forEach(function(it){
    var row = document.createElement('div'); row.className = 'item';
    var cov = it.cover_url ? '<img class="cov" src="' + esc(it.cover_url) + '" alt="">' : '<div class="cov"></div>';
    row.innerHTML = cov +
      '<div class="meta"><div class="t">' + esc(it.title || it.source_url) + '</div>' +
      '<div class="a">' + esc(it.artist || '') + '</div></div>' +
      '<button class="del" title="Remove" data-id="' + it.id + '">&times;</button>';
    row.querySelector('.del').onclick = async function(){
      await api('/web/api/library/' + this.getAttribute('data-id'), 'DELETE');
      loadLibrary();
    };
    lib.appendChild(row);
  });
}

function esc(s){ var d = document.createElement('div'); d.textContent = s == null ? '' : String(s); return d.innerHTML; }

// Beta notice — shown once per device; has a report-a-bug link.
if (!localStorage.getItem('web_beta_seen_v1')){
  var _bm = $('betaModal'); if (_bm) _bm.classList.add('show');
}
var _bok = $('betaOk');
if (_bok) _bok.onclick = function(){ localStorage.setItem('web_beta_seen_v1', '1'); $('betaModal').classList.remove('show'); };

checkMe();
</script>
</body>
</html>
"""


# ---------------------------------------------------------------------------
# /web — the mobile-first account edition. Real accounts + an audio-less library
# index riding the same job engine that powers the online tool. The desktop
# browser gets a plain download; on iPhone/iPad the +media app is the download
# client and holds the files. See docs/web-route-plan.md.
# ---------------------------------------------------------------------------

def _web_user_public(user):
    tier = _web_user_tier(user)
    lim = WEB_TIER_LIMITS[tier]
    return {
        "email": user["email"],
        "tier": tier,
        "daily_limit": lim["daily"],
        "used_today": _usage_today(user["id"]),
        "priority": lim["priority"],
        "allow_video": lim["allow_video"],
    }


@app.post("/web/signup")
def web_signup():
    data = request.get_json(silent=True) or {}
    uid, err = _create_user(data.get("email", ""), data.get("password", ""))
    if err:
        return jsonify({"error": err}), 400
    _web_event("signup", user_id=uid, platform=_web_platform())
    token = _create_session(uid)
    return _set_web_cookie(make_response(jsonify({"ok": True, "token": token})), token)


@app.post("/web/login")
def web_login():
    data = request.get_json(silent=True) or {}
    uid = _verify_login(data.get("email", ""), data.get("password", ""))
    if not uid:
        return jsonify({"error": "Wrong email or password."}), 401
    _web_event("login", user_id=uid, platform=_web_platform())
    token = _create_session(uid)
    return _set_web_cookie(make_response(jsonify({"ok": True, "token": token})), token)


@app.post("/web/logout")
def web_logout():
    _destroy_session(_session_token_from_request(request))
    resp = make_response(jsonify({"ok": True}))
    resp.delete_cookie(WEB_SESSION_COOKIE, path="/")
    return resp


@app.get("/web/me")
def web_me():
    user = _current_web_user(request)
    if not user:
        return jsonify({"error": "Not signed in."}), 401
    return jsonify(_web_user_public(user))


@app.post("/web/magic/request")
def web_magic_request():
    data = request.get_json(silent=True) or {}
    email = (data.get("email") or "").strip().lower()
    token, err = _create_magic_link(email)
    if err:
        return jsonify({"error": err}), 400
    link = request.host_url.rstrip("/") + "/web/magic/verify?token=" + token
    sent = _send_login_email(email, link)
    resp = {"ok": True, "sent": sent}
    # Dev only: surface the link so it's usable without a mail provider. Never
    # set unless WEB_MAGIC_LINK_ECHO=1 in the environment.
    if WEB_MAGIC_ECHO:
        resp["dev_link"] = link
    return jsonify(resp)


@app.get("/web/magic/verify")
def web_magic_verify():
    email = _consume_magic_link(request.args.get("token", ""))
    if not email:
        return Response(
            "<h1 style='font-family:sans-serif'>Link expired</h1>"
            "<p style='font-family:sans-serif'>That sign-in link is invalid or used. "
            "<a href='/web'>Request a new one</a>.</p>",
            mimetype="text/html", status=400,
        )
    uid = _find_or_create_user_by_email(email)
    token = _create_session(uid)
    return _set_web_cookie(make_response(redirect("/web")), token)


@app.get("/web/api/library")
def web_library_list():
    user = _current_web_user(request)
    if not user:
        return jsonify({"error": "Not signed in."}), 401
    with _users_lock, _users_conn() as conn:
        rows = conn.execute(
            "SELECT id, source_url, title, artist, cover_url, tags, playlist, added_at "
            "FROM library_items WHERE user_id=? ORDER BY added_at DESC",
            (user["id"],),
        ).fetchall()
    items = [
        {"id": r[0], "source_url": r[1], "title": r[2], "artist": r[3],
         "cover_url": r[4], "tags": r[5], "playlist": r[6], "added_at": r[7]}
        for r in rows
    ]
    return jsonify({"items": items})


@app.post("/web/api/library")
def web_library_add():
    user = _current_web_user(request)
    if not user:
        return jsonify({"error": "Not signed in."}), 401
    data = request.get_json(silent=True) or {}
    source_url = (data.get("source_url") or "").strip()
    if not source_url:
        return jsonify({"error": "source_url is required."}), 400
    now = int(time.time())
    fields = (
        (data.get("title") or "").strip()[:300] or None,
        (data.get("artist") or "").strip()[:200] or None,
        (data.get("cover_url") or "").strip()[:1000] or None,
        (data.get("tags") or "").strip()[:500] or None,
        (data.get("playlist") or "").strip()[:200] or None,
    )
    with _users_lock, _users_conn() as conn:
        # One row per (user, source_url); re-adding refreshes the metadata.
        existing = conn.execute(
            "SELECT id FROM library_items WHERE user_id=? AND source_url=?",
            (user["id"], source_url),
        ).fetchone()
        if existing:
            conn.execute(
                "UPDATE library_items SET title=?, artist=?, cover_url=?, tags=?, playlist=? WHERE id=?",
                fields + (existing[0],),
            )
            item_id = existing[0]
        else:
            cur = conn.execute(
                "INSERT INTO library_items "
                "(user_id, source_url, title, artist, cover_url, tags, playlist, added_at) "
                "VALUES (?,?,?,?,?,?,?,?)",
                (user["id"], source_url) + fields + (now,),
            )
            item_id = cur.lastrowid
    return jsonify({"ok": True, "id": item_id})


@app.delete("/web/api/library/<int:item_id>")
def web_library_delete(item_id):
    user = _current_web_user(request)
    if not user:
        return jsonify({"error": "Not signed in."}), 401
    with _users_lock, _users_conn() as conn:
        conn.execute("DELETE FROM library_items WHERE id=? AND user_id=?", (item_id, user["id"]))
    return jsonify({"ok": True})


@app.post("/web/start")
def web_start():
    """DISABLED: server-side downloads pull the full file through the residential
    proxy, so they're turned off on the web. Audio goes client-direct via
    /web/api/resolve → +media; video and desktop use the paid desktop app.
    (Body kept for when a cost-effective server-side path exists.)"""
    return jsonify({
        "error": "web_download_disabled",
        "message": "Downloads on the web are audio-only and open in the +media app. For video or on a computer, get the +downloads desktop app.",
    }), 403
    user = _current_web_user(request)
    if not user:
        return jsonify({"error": "Please sign in to download."}), 401
    if _load_hard_paused():
        return jsonify({
            "error": "paused", "paused": True,
            "message": "Downloads are temporarily offline while we sort out an upstream issue.",
        }), 503

    data = request.get_json(silent=True) or {}
    url = (data.get("url") or "").strip()
    job_type = (data.get("type") or "video").strip().lower()
    if not is_valid_url(url):
        return jsonify({"error": "Invalid URL"}), 400
    _host = (urlparse(url).hostname or "").lower()
    if any(d in _host for d in _WEB_BLOCKED_DOMAINS):
        return jsonify({"error": "Adult content is not supported."}), 400
    if detect_soundcloud(url) and job_type in {"", "auto", "video", "audio"}:
        job_type = "soundcloud"
    if detect_spotify(url):
        job_type = "spotify"
    if detect_apple_music(url):
        job_type = "apple_music"
    if job_type not in {"video", "audio", "soundcloud", "spotify", "apple_music"}:
        return jsonify({"error": "Invalid type."}), 400

    tier = _web_user_tier(user)
    lim = WEB_TIER_LIMITS[tier]
    # Video is ~16x the bandwidth of audio, so it's a Pro-only feature.
    if job_type == "video" and not lim.get("allow_video", False):
        return jsonify({
            "error": "upgrade_required",
            "message": "Video downloads are a Pro feature. Upgrade to download video, or switch to Audio (MP3).",
        }), 402
    if _usage_today(user["id"]) >= lim["daily"]:
        _web_event("cap_hit", user_id=user["id"], platform=_web_platform())
        return jsonify({
            "error": "daily_limit",
            "message": "You've hit today's limit of %d downloads. Upgrade for more, or come back tomorrow." % lim["daily"],
        }), 429

    spotify_info = None
    apple_music_info = None
    if job_type == "spotify":
        try:
            spotify_info = _spotify_fetch_metadata(url)
        except Exception as e:
            return jsonify({"error": f"Spotify API error: {e}"}), 400
        if not spotify_info.get("tracks"):
            return jsonify({"error": "No tracks found in Spotify URL."}), 400
    if job_type == "apple_music":
        try:
            apple_music_info = _apple_music_fetch_metadata(url)
        except Exception as e:
            return jsonify({"error": f"Apple Music error: {e}"}), 400
        if not apple_music_info.get("tracks"):
            return jsonify({"error": "No tracks found in Apple Music URL."}), 400
    track_count = len((spotify_info or apple_music_info or {}).get("tracks", []))
    if track_count > MAX_PLAYLIST_TRACKS:
        return jsonify({"error": f"Playlist too large ({track_count} tracks). Limit is {MAX_PLAYLIST_TRACKS}."}), 400

    if DISK_CAP_GB > 0:
        try:
            if _disk_usage_gb(DOWNLOAD_DIR) >= DISK_CAP_GB:
                return jsonify({"error": "Server storage is full. Try again in a bit."}), 503
        except Exception:
            pass

    sc_quality = (data.get("sc_quality") or "m4a").strip().lower()
    if sc_quality not in {"m4a", "mp3"}:
        sc_quality = "m4a"
    sc_playlist = bool(data.get("sc_playlist", True))

    ip = _client_ip()
    err, code = _check_ip_limits(ip)
    if err:
        return jsonify({"error": err}), code

    prune_jobs()
    job_id = str(uuid.uuid4())
    with jobs_lock:
        jobs[job_id] = {
            "status": "queued", "log": "Queued…", "created_at": datetime.utcnow(),
            "file": None, "finished_at": None, "opened_folder": False,
            "type": job_type, "url": url, "sc_quality": sc_quality, "sc_playlist": sc_playlist,
            "output_paths": [], "spotify_info": spotify_info, "apple_music_info": apple_music_info,
            "current_index": 0, "total_items": track_count, "progress_pct": 0, "failures": [],
            "client_ip": ip,
            # /web-specific fields consumed by run_job() and /download:
            "user_id": user["id"], "priority": bool(lim["priority"]),
            "max_duration": lim["max_duration"], "max_filesize": lim["max_filesize"],
        }
        save_jobs()
    with queue_cv:
        if len(job_queue) >= MAX_QUEUE_DEPTH:
            with jobs_lock:
                jobs.pop(job_id, None)
            _release_ip(ip)
            return jsonify({"error": "The queue is full right now. Try again in a moment."}), 429
        # Priority (paid) jobs jump the standard lane by going to the front of the
        # same deque — no second queue, so queue_position()/dispatcher() are
        # unchanged. Within the priority group order is LIFO; fine at this scale.
        if lim["priority"]:
            job_queue.appendleft(job_id)
        else:
            job_queue.append(job_id)
        queue_cv.notify()
    _bump_usage(user["id"])
    _web_event("download", user_id=user["id"], platform=_web_platform(),
               fmt=("video" if job_type == "video" else "audio"), source=_web_source(url))
    return jsonify({
        "job_id": job_id, "status": "queued",
        "used_today": _usage_today(user["id"]), "daily_limit": lim["daily"],
    })


# Web beta deactivated 2026-09-30 (low activation: 46 signups, ~20% ever completed
# a download). /web now serves an "unavailable" notice and sends visitors to the
# desktop app. WEB_HTML and the /web/* API routes are left in place so the beta can
# be turned back on by restoring the original one-line body below.
_WEB_UNAVAILABLE_HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>+downloads &bull; web</title>
<meta name="robots" content="noindex">
<meta http-equiv="refresh" content="6; url=/">
<link rel="icon" href="/static/favicon.svg">
<style>
  :root{ --bg:#1a1818; --card:#242222; --bd:#2e2c2c; --tx:#f0eef0; --pink:#db52a6; --pink2:#c9479a; --mut:#a49ea2; }
  *{ box-sizing:border-box; }
  body{ margin:0; background:var(--bg); color:var(--tx); font:16px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif; -webkit-font-smoothing:antialiased; padding:env(safe-area-inset-top) 0 env(safe-area-inset-bottom); }
  .wrap{ max-width:480px; margin:0 auto; padding:40px 16px 64px; }
  header{ margin-bottom:28px; }
  .logo{ font-weight:800; font-size:20px; text-decoration:none; color:var(--pink); letter-spacing:-.2px; }
  .lo-prefix{ color:var(--tx); }
  .card{ background:var(--card); border:1px solid var(--bd); border-radius:14px; padding:24px; text-align:center; }
  h1{ font-size:22px; margin:0 0 10px; }
  p{ color:var(--mut); font-size:15px; margin:0 0 18px; }
  a.btn{ display:inline-block; background:var(--pink); color:#fff; border-radius:10px; padding:13px 22px; font-size:16px; font-weight:700; text-decoration:none; }
  a.btn:hover{ background:var(--pink2); }
  .note{ text-align:center; color:var(--mut); font-size:13px; margin-top:18px; }
  .note a{ color:var(--mut); }
</style>
</head>
<body>
<div class="wrap">
  <header>
    <a class="logo" href="/"><span class="lo-prefix">digital</span>+downloads</a>
  </header>
  <div class="card">
    <h1>The web app is unavailable</h1>
    <p>The +downloads web app is no longer available. For unlimited audio &amp; video downloads on macOS, Windows and Linux, get the desktop app &mdash; a one-time <b style="color:var(--pink)">$3.99</b>.</p>
    <a class="btn" href="/">Get the desktop app &rarr;</a>
  </div>
  <p class="note">Taking you there now&hellip; or <a href="/">tap here</a>.</p>
</div>
</body>
</html>
"""


@app.get("/web")
def web_app():
    return Response(_WEB_UNAVAILABLE_HTML, mimetype="text/html")


def _dev_resolve_gv(vid: str):
    """DEV: resolve a YouTube id to a browser-PLAYABLE progressive URL (itag 18,
    muxed mp4) so playback success in the tester reflects fetch success — a raw
    DASH audio stream (itag 140) can't play in a plain media tag even when the
    bytes fetch fine. Tries several clients. Returns a dict with url/ip/title."""
    for client in ("web_safari", "mweb", "tv", "android_vr"):
        cmd = [
            YT_DLP_BIN, "--extractor-args", "youtube:player_client=" + client,
            "--no-warnings", "-f", "18", "--print", "title", "--print", "urls",
            "https://www.youtube.com/watch?v=" + vid,
        ]
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=45)
            lines = [l for l in (r.stdout or "").splitlines() if l.strip()]
            if len(lines) >= 2:
                title, url = lines[0], lines[-1]
                ip = parse_qs(urlparse(url).query).get("ip", ["?"])[0]
                return {"vid": vid, "title": title, "url": url, "ip": ip, "client": client, "ok": True}
        except Exception:
            continue
    return {"vid": vid, "ok": False, "err": "no playable progressive (itag 18) from any client"}


def _resolve_direct(youtube_url: str, want_video: bool = False, timeout: int = 120):
    """Resolve a YouTube URL to one directly-fetchable format URL + metadata for the
    client-direct model (server extracts through the proxy — small — the client
    fetches the bytes). Mirrors the online tool's proven extraction: default client +
    `--js-runtimes node` (po_token) + cookies + proxy, with format selection. Audio ->
    itag 140 (m4a, iOS-native); video -> itag 18 (progressive mp4). Returns
    {ok, media_url, title, artist, cover_url, duration, ext, mime, filesize, expires}."""
    fmt_sel = "18/best[ext=mp4][acodec!=none]" if want_video else "140/bestaudio[ext=m4a]/bestaudio"
    D = "|~|"
    tmpl = D.join(["%(title)s", "%(uploader)s", "%(thumbnail)s", "%(duration)s",
                   "%(ext)s", "%(filesize,filesize_approx)s", "%(url)s"])
    cmd = [YT_DLP_BIN, "--no-warnings", "--js-runtimes", "node"]
    if COOKIES_PATH and os.path.exists(COOKIES_PATH) and os.path.getsize(COOKIES_PATH) > 10:
        cmd += ["--cookies", COOKIES_PATH]
    if PROXY_URL:
        cmd += ["--proxy", PROXY_URL]
    cmd += ["-f", fmt_sel, "--print", tmpl, youtube_url]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except Exception:
        return {"ok": False}
    lines = [l for l in (r.stdout or "").splitlines() if l.strip()]
    if not lines:
        return {"ok": False}
    parts = lines[0].split(D)
    if len(parts) < 7 or not parts[6].startswith("http"):
        return {"ok": False}
    murl = parts[6]
    q = parse_qs(urlparse(murl).query)

    def _clean(s):
        s = (s or "").strip()
        return s if s and s != "NA" else None

    def _num(s):
        try:
            return int(float(s))
        except Exception:
            return None

    return {
        "ok": True,
        "media_url": murl,
        "title": _clean(parts[0]),
        "artist": _clean(parts[1]),
        "cover_url": parts[2].strip() if parts[2].strip().startswith("http") else None,
        "duration": _num(parts[3]),
        "ext": _clean(parts[4]) or ("mp4" if want_video else "m4a"),
        "filesize": _num(parts[5]),
        "mime": (q.get("mime") or [None])[0],
        "expires": int(q["expire"][0]) if q.get("expire") else None,
    }


def _resolve_soundcloud(url: str, timeout: int = 60):
    """Resolve a SoundCloud track to its progressive http MP3 — a single file the
    client fetches directly. No residential proxy (SoundCloud doesn't bot-wall
    datacenter IPs) and no YouTube match. `--no-playlist` so a set URL grabs one
    track; HLS-only tracks (no progressive) fail gracefully."""
    D = "|~|"
    tmpl = D.join(["%(title)s", "%(uploader)s", "%(thumbnail)s", "%(duration)s",
                   "%(ext)s", "%(filesize,filesize_approx)s", "%(url)s"])
    cmd = [YT_DLP_BIN, "--no-warnings", "--no-playlist",
           "-f", "bestaudio[protocol^=http]", "--print", tmpl, url]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except Exception:
        return {"ok": False}
    lines = [l for l in (r.stdout or "").splitlines() if l.strip()]
    if not lines:
        return {"ok": False}
    parts = lines[0].split(D)
    if len(parts) < 7 or not parts[6].startswith("http"):
        return {"ok": False}

    def _clean(s):
        s = (s or "").strip()
        return s if s and s != "NA" else None

    def _num(s):
        try:
            return int(float(s))
        except Exception:
            return None

    return {
        "ok": True,
        "media_url": parts[6],
        "title": _clean(parts[0]),
        "artist": _clean(parts[1]),
        "cover_url": parts[2].strip() if parts[2].strip().startswith("http") else None,
        "duration": _num(parts[3]),
        "ext": _clean(parts[4]) or "mp3",
        "filesize": _num(parts[5]),
        "mime": None,
        "expires": None,
    }


def _resolve_apple_spotify(url: str, is_apple: bool):
    """Single Apple Music / Spotify TRACK links only: read the title+artist (no
    proxy), match it on YouTube (ytsearch1) and resolve the itag-140 URL the client
    fetches directly. Albums/playlists return reason='album' — they need a
    multi-track handoff the current +media build doesn't have yet."""
    q = parse_qs(urlparse(url).query)
    low = url.lower()
    single = (("i" in q) or "/song/" in low) if is_apple else ("/track/" in low)
    if not single:
        return {"ok": False, "reason": "album"}
    try:
        meta = _apple_music_fetch_metadata(url) if is_apple else _spotify_fetch_metadata(url)
    except Exception as e:
        return {"ok": False, "reason": "meta", "detail": str(e)[:200]}
    tracks = (meta or {}).get("tracks", [])
    if (meta or {}).get("kind") != "track" or len(tracks) != 1:
        return {"ok": False, "reason": "album"}
    title = (tracks[0].get("title") or "").strip()
    artist = (tracks[0].get("artist") or "").strip()
    if not title:
        return {"ok": False, "reason": "meta", "detail": "Couldn't read the track name."}
    info = _resolve_direct(("ytsearch1:%s %s" % (artist, title)).strip())
    if not info.get("ok"):
        return {"ok": False, "reason": "match"}
    # Prefer the Apple/Spotify title+artist over the matched YouTube video's.
    info["title"] = title
    if artist:
        info["artist"] = artist
    return info


# Short-lived, single-use handoff records. The mobile web resolves a link, stashes
# the result here, and hands +media a tiny id via space-digitaldownloads://download?h=<id>.
# +media fetches it once to get the direct media URL. In-memory is fine — prod is a
# single gunicorn worker — and records expire fast.
_web_handoffs = {}
_web_handoffs_lock = threading.Lock()
WEB_HANDOFF_TTL = 900  # 15 min


def _create_handoff(payload: dict) -> str:
    hid = secrets.token_urlsafe(16)
    now = time.time()
    with _web_handoffs_lock:
        _web_handoffs[hid] = (now + WEB_HANDOFF_TTL, payload)
        for k in [k for k, (exp, _) in _web_handoffs.items() if exp < now]:
            _web_handoffs.pop(k, None)
    return hid


@app.get("/web/api/handoff/<hid>")
def web_handoff_get(hid):
    """+media fetches this once to get the direct media URL for a web download.
    Public (the id is an unguessable capability), single-use, short-lived."""
    now = time.time()
    with _web_handoffs_lock:
        rec = _web_handoffs.pop(hid, None)
    if not rec or rec[0] < now:
        return jsonify({"error": "expired"}), 404
    _web_event("handoff_claimed", platform="ios")
    return jsonify(rec[1])


@app.post("/web/api/resolve")
def web_resolve():
    """Client-direct download: return a direct googlevideo URL + metadata that the
    client (+media / browser) fetches itself, so the media bytes never touch our
    proxy. Audio -> itag 140 (m4a, native playback); video (Pro) -> itag 18. Same
    auth/tier/cap rules as /web/start; falls back to /web/start for non-YouTube."""
    user = _current_web_user(request)
    if not user:
        return jsonify({"error": "Please sign in to download."}), 401
    if _load_hard_paused():
        return jsonify({"error": "paused", "paused": True,
                        "message": "Downloads are temporarily offline."}), 503
    data = request.get_json(silent=True) or {}
    url = (data.get("url") or "").strip()
    job_type = (data.get("type") or "audio").strip().lower()
    if not is_valid_url(url):
        return jsonify({"error": "Invalid URL"}), 400
    host = (urlparse(url).hostname or "").lower()
    if any(d in host for d in _WEB_BLOCKED_DOMAINS):
        return jsonify({"error": "Adult content is not supported."}), 400
    is_youtube = "youtube.com" in host or "youtu.be" in host
    is_soundcloud = "soundcloud.com" in host or "snd.sc" in host
    is_spotify = detect_spotify(url)
    is_apple = detect_apple_music(url)
    if not (is_youtube or is_soundcloud or is_spotify or is_apple):
        return jsonify({"error": "direct_unsupported",
                        "message": "Paste a YouTube, SoundCloud, Spotify, or Apple Music link — or use the +downloads desktop app."}), 415

    want_video = job_type == "video"
    tier = _web_user_tier(user)
    lim = WEB_TIER_LIMITS[tier]
    if want_video and not lim.get("allow_video", False):
        return jsonify({"error": "upgrade_required",
                        "message": "Video downloads are a Pro feature. Upgrade, or switch to Audio."}), 402
    if _usage_today(user["id"]) >= lim["daily"]:
        _web_event("cap_hit", user_id=user["id"], platform=_web_platform())
        return jsonify({"error": "daily_limit",
                        "message": "You've hit today's limit of %d downloads." % lim["daily"]}), 429

    if is_soundcloud:
        info = _resolve_soundcloud(url)
    elif is_spotify or is_apple:
        info = _resolve_apple_spotify(url, is_apple)
    else:
        info = _resolve_direct(url, want_video=want_video)
    if not info.get("ok"):
        reason = info.get("reason") or "resolve_failed"
        _web_event("error", user_id=user["id"], platform=_web_platform(),
                   source=_web_source(url), detail=reason)
        if reason == "album":
            return jsonify({"error": "album_unsupported",
                            "message": "Whole albums and playlists can't be downloaded on the web yet — paste a single-song link, or get the full album in the +downloads desktop app."}), 422
        if reason == "meta":
            return jsonify({"error": "meta_error",
                            "message": info.get("detail") or "Couldn't read that link. Try a single-song URL."}), 400
        return jsonify({"error": "resolve_failed",
                        "message": "Couldn't find a matching track — try again, or use the desktop app."}), 502

    maxd = lim.get("max_duration", 0)
    if maxd and info.get("duration") and info["duration"] > maxd:
        return jsonify({"error": "too_long",
                        "message": "That's longer than the %d-minute limit on your plan." % (maxd // 60)}), 402

    _bump_usage(user["id"])
    _web_event("download", user_id=user["id"], platform=_web_platform(),
               fmt=("video" if want_video else "audio"), source=_web_source(url))
    # Stash a handoff so the mobile web can open the download in +media by id
    # (space-digitaldownloads://download?h=<id>) without a long deep-link URL.
    handoff_id = _create_handoff({
        "media_url": info["media_url"],
        "title": info.get("title"),
        "artist": info.get("artist"),
        "cover_url": info.get("cover_url"),
        "ext": info.get("ext"),
        "mime": info.get("mime"),
        "filesize": info.get("filesize"),
        "duration": info.get("duration"),
        "video": want_video,
    })
    return jsonify({
        "ok": True,
        "handoff_id": handoff_id,
        "source_url": url,
        "media_url": info["media_url"],
        "mime": info.get("mime"),
        "ext": info.get("ext"),
        "filesize": info.get("filesize"),
        "duration": info.get("duration"),
        "title": info.get("title"),
        "artist": info.get("artist"),
        "cover_url": info.get("cover_url"),
        "expires": info.get("expires"),
        "used_today": _usage_today(user["id"]),
        "daily_limit": lim["daily"],
        # The client fetches media_url with Range requests and follows redirects.
        "fetch": {"range_required": True, "follow_redirects": True},
    })


@app.get("/web/dev/portability")
def web_dev_portability():
    """DEV: on-device test that a googlevideo URL minted by THIS server can be
    fetched by another device/IP (the phone). Resolves server-side, plays client-
    side. See docs — this settles whether 'server extracts, client fetches' works."""
    if not WEB_DEV_TOOLS:
        abort(404)
    ids = [v for v, _ in DEV_TEST_VIDEOS]
    titles = {v: t for v, t in DEV_TEST_VIDEOS}
    custom = (request.args.get("v") or "").strip()
    if re.fullmatch(r"[A-Za-z0-9_-]{11}", custom):
        ids = [custom] + [i for i in ids if i != custom]
        titles.setdefault(custom, "custom: " + custom)
    import concurrent.futures as cf
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        results = list(ex.map(_dev_resolve_gv, ids))

    blocks = []
    for r in results:
        title = html.escape(titles.get(r["vid"], r["vid"]))
        if not r.get("ok"):
            blocks.append(
                f'<div class="v"><div class="vt">{title}</div>'
                f'<div class="ipline"><span class="bad">server could not resolve</span> '
                f'<small>{html.escape(r.get("err",""))}</small></div></div>'
            )
            continue
        u = html.escape(r["url"])
        vid = html.escape(r["vid"])
        blocks.append(
            f'<div class="v"><div class="vt">{title}</div>'
            f'<div class="ipline">minted for IP <code>{html.escape(r["ip"])}</code> &middot; '
            f'<span class="stat" id="s_{vid}">tap &#9654; to test</span></div>'
            f'<video class="au" id="a_{vid}" data-id="{vid}" controls playsinline preload="none" src="{u}"></video></div>'
        )
    body = "\n".join(blocks)
    page = r"""<!doctype html><html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Portability test</title>
<style>
  body{margin:0;background:#1a1818;color:#f0eef0;font:16px/1.5 -apple-system,BlinkMacSystemFont,sans-serif;padding:18px;}
  .wrap{max-width:640px;margin:0 auto;}
  h1{font-size:20px;} code{background:#2a2727;padding:1px 6px;border-radius:5px;color:#db52a6;}
  .how{background:#242222;border:1px solid #2e2c2c;border-radius:12px;padding:14px;font-size:14px;margin-bottom:16px;}
  .how ol{margin:8px 0 0;padding-left:20px;} .how li{margin:4px 0;}
  .me{background:#242222;border:1px solid #2e2c2c;border-radius:12px;padding:12px 14px;margin-bottom:16px;font-size:14px;}
  .v{background:#242222;border:1px solid #2e2c2c;border-radius:12px;padding:12px 14px;margin-bottom:10px;}
  .vt{font-weight:700;margin-bottom:4px;} .ipline{font-size:13px;color:#a49ea2;margin-bottom:8px;}
  .au{width:100%;max-height:200px;background:#000;border-radius:8px;}
  .stat{font-weight:700;} .ok{color:#48c78e;} .bad{color:#ff6b6b;}
  button{background:#db52a6;color:#fff;border:0;border-radius:8px;padding:8px 14px;font-weight:700;}
</style></head><body><div class="wrap">
<h1>googlevideo portability test</h1>
<div class="how"><b>What this proves:</b> the server below resolved each item into a Google media link
tied to the <i>server's</i> IP. If your <i>phone</i> can play them from a <b>different</b> IP, then
&ldquo;server extracts &rarr; phone fetches direct&rdquo; works &mdash; and your proxy cost mostly disappears.
<br><small>(These are short <b>video</b> clips on purpose &mdash; they play reliably in a browser, unlike a raw
audio stream. The real app fetches audio the same way over a native connection.)</small>
<ol>
<li>Open this page on your phone (same network as the server).</li>
<li><b>Turn off Wi-Fi</b> so the phone is on cellular &mdash; a different IP than the server.</li>
<li>Tap <b>Check my IP</b> below and confirm it differs from the <code>minted for IP</code> shown per song.</li>
<li>Tap &#9654; on each song. <span class="ok">Plays = portable &#10003;</span>. <span class="bad">Fails = blocked &#10007;</span>.</li>
</ol></div>
<div class="me">Your phone's current public IP: <code id="phoneip">checking&hellip;</code>
&nbsp;<button onclick="getip()">Check my IP</button></div>
__BODY__
<p style="color:#a49ea2;font-size:13px;margin-top:16px;">Add <code>?v=VIDEOID</code> to test your own. Links expire in a few hours.</p>
</div><script>
function getip(){
  document.getElementById('phoneip').textContent='checking…';
  fetch('https://api.ipify.org?format=text',{cache:'no-store'})
    .then(function(r){return r.text();})
    .then(function(t){document.getElementById('phoneip').textContent=t;})
    .catch(function(){document.getElementById('phoneip').textContent='(could not fetch)';});
}
getip();
document.querySelectorAll('.au').forEach(function(a){
  var s=document.getElementById('s_'+a.getAttribute('data-id'));
  function ok(m){s.textContent=m;s.className='stat ok';}
  function bad(m){s.textContent=m;s.className='stat bad';}
  a.addEventListener('loadeddata',function(){ok('✓ fetched OK');});
  a.addEventListener('playing',function(){ok('✓ playing');});
  a.addEventListener('error',function(){bad('✗ blocked / failed');});
});
</script></body></html>"""
    page = page.replace("__BODY__", body)
    return Response(page, mimetype="text/html")


@app.before_request
def _global_rate_limit():
    if request.path.startswith(('/status/', '/health', '/static/')):
        return
    ip = _client_ip()
    now = time.time()
    minute_ago = now - 60
    with _global_rate_lock:
        timestamps = _global_rate.setdefault(ip, deque())
        while timestamps and timestamps[0] < minute_ago:
            timestamps.popleft()
        if len(timestamps) >= GLOBAL_RATE_PER_MIN:
            return jsonify({"error": "Too many requests. Slow down."}), 429
        timestamps.append(now)


@app.after_request
def add_security_headers(response):
    try:
        if request.method == "GET" and request.path in _TRACKED_PAGES and response.status_code < 400:
            _record_pageview(request.path)
            # Conversion attribution: when the landing page is hit with a ?ref=
            # tag (e.g. the trial app's in-app Upgrade CTA uses ?ref=trial, the
            # /trial web page uses ?ref=trial-page), also count it under a
            # distinct path so the admin Top Pages list surfaces referred visits.
            if request.path == "/":
                ref = re.sub(r"[^a-z0-9_-]", "", request.args.get("ref", "").lower())[:32]
                if ref:
                    _record_pageview("/?ref=" + ref)
    except Exception:
        pass
    # DEV tools (/web/dev/*, off in prod) need to load audio from googlevideo and
    # fetch the phone's IP — give them a permissive policy and return early.
    if request.path.startswith("/web/dev"):
        response.headers["Content-Security-Policy"] = (
            "default-src 'self' 'unsafe-inline' https: data: blob:; "
            "media-src 'self' https:; connect-src 'self' https:; img-src 'self' https: data:"
        )
        response.headers["X-Content-Type-Options"] = "nosniff"
        response.headers["Referrer-Policy"] = "no-referrer"
        return response

    # The /web library shows cover thumbnails hosted on external CDNs (ytimg,
    # scdn, mzstatic…), so loosen img-src to any https there. Other pages keep
    # the tight policy.
    csp_img = "img-src 'self' data: https://pagead2.googlesyndication.com"
    if request.path == "/web":
        csp_img = "img-src 'self' data: https:"
    response.headers["Content-Security-Policy"] = (
        "default-src 'self'; "
        "style-src 'self' 'unsafe-inline'; "
        "script-src 'self' 'unsafe-inline' https://pagead2.googlesyndication.com https://www.googletagservices.com; "
        + csp_img + "; "
        "frame-src https://googleads.g.doubleclick.net https://tpc.googlesyndication.com; "
        "connect-src 'self' https://pagead2.googlesyndication.com"
    )
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["X-Frame-Options"] = "DENY"
    response.headers["Referrer-Policy"] = "no-referrer"
    return response

# restore persisted jobs then kick off background threads
restore_jobs_from_disk()
dispatcher_thread = threading.Thread(target=dispatcher, daemon=True)
dispatcher_thread.start()
cleanup_thread = threading.Thread(target=cleanup_worker, daemon=True)
cleanup_thread.start()

if __name__ == "__main__":
    host = os.environ.get("FLASK_HOST", "127.0.0.1")
    port = int(os.environ.get("PORT", "5055"))
    app.run(host=host, port=port, debug=False, use_reloader=False)
