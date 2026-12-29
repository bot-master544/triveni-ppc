import os
import re
import time
import json
import secrets
import uuid
import math
import csv
import io
import calendar
import hashlib
import hmac
import base64
import sqlite3
import shutil
import threading
from functools import wraps
import urllib.request
import urllib.error
from urllib.parse import urlparse
from datetime import datetime, timedelta, timezone

IST = timezone(timedelta(hours=5, minutes=30))


def now_ist():
    return datetime.now(IST)
try:
    import requests as _requests
    _TG_SESSION = _requests.Session()
except Exception:
    _requests = None
    _TG_SESSION = None
from flask import Flask, request, jsonify, send_from_directory, Response, session
from werkzeug.security import generate_password_hash, check_password_hash

app = Flask(__name__)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.environ.get("DB_PATH", os.path.join(BASE_DIR, "triveni_ppc.db"))
BACKUP_DIR = os.path.join(BASE_DIR, "backups")
UPLOADS_COMPLAINTS_DIR = os.path.join(BASE_DIR, "uploads", "complaints")
UPLOADS_QC_DIR = os.path.join(BASE_DIR, "uploads", "qc")
MAX_COMPLAINT_PHOTO_BYTES = 750 * 1024  # 750 KB cap for client-compressed JPEG
SECRET_FILE = os.path.join(BASE_DIR, ".secret_key")
ALLOWED_PATHS = {"ppc/state", "ppc_v8/state", "ppc_v7/state", "ppc_v6/state", "allshops/state"}
MAX_BACKUPS = 14
OTP_TTL_SECONDS = 600  # 10 minutes
GEMINI_API_BASE = "https://generativelanguage.googleapis.com/v1beta/models"
GEMINI_CHAT_MODELS = ["gemini-3.5-flash-lite", "gemini-3.6-flash"]
GEMINI_STT_MODELS = ["gemini-3.5-flash-lite", "gemini-3.6-flash"]
AI_MAX_AUDIO_BYTES = 2 * 1024 * 1024  # 2 MB cap (~10s mobile clip is ~50-200 KB)
AI_RATE_LIMIT_PER_MIN = 12  # per-user guard for free-tier RPM
AI_VALID_TABS = {
    "home", "mc", "fab", "nc", "fit", "lots", "stock", "targets", "reports", "members", "admin",
    "complaints", "attendance", "leaves", "wip", "backup", "qc", "downtime", "handover", "notices"
}
AI_TAB_MODULE_MAP = {
    "complaints": "plant_complaints",
    "attendance": "staff_attendance",
    "leaves": "staff_leave",
    "wip": "wip_stage_handover",
    "backup": "staff_backup_coverage",
    "qc": "qc_rework",
    "downtime": "machine_downtime",
    "handover": "shift_handover",
    "notices": "plant_notice_board",
}
_ai_rate_lock = threading.Lock()
_ai_user_reqs = {}
_ai_feedback_lock = threading.Lock()
_tg_notify_lock = threading.Lock()
_tg_notify_reqs = {}
_app_update_lock = threading.Lock()
_last_tg_auto_attempt = 0.0

APP_VERSION = "2026.12.29-p26"
APP_UPDATE_TITLE = "App Update Available"
APP_UPDATE_NOTES = (
    "• Bug fixes and stability improvements.\n"
    "• Security and performance enhancements."
)

NOTICE_CATEGORIES = ("Factory Circular", "Overtime Instruction", "Safety Alert", "Holiday Notice", "General")
HANDOVER_SHIFTS = ("Shift A", "Shift B", "General")

WIP_STAGES = ("Fabrication", "Pre-Treatment", "Powder Coating", "Assembly", "Packing")
BACKUP_SHOPS = (
    "Machine Shop",
    "Fabrication",
    "Pre-Treatment",
    "Powder Coating",
    "Assembly / Fitting",
    "Body Conveyor Line",
    "Door Fitting Line",
    "Locker Making Line",
    "Maintenance",
    "Spare Shop",
    "Packing",
)
QC_DEFECT_TYPES = ("Paint Flaw", "Dent", "Welding/Alignment", "Missing Hardware", "Other")
QC_STATUSES = ("Pending Rework", "Reworked", "Cleared")
DOWNTIME_LINKED_CATEGORIES = ("Machine Breakdown", "Welding/Press Fault")

LEAVE_TYPES = ("Casual", "Sick", "Emergency", "Half-Day")
LEAVE_STATUSES = ("Pending", "Approved", "Rejected")

ATTENDANCE_STATUSES = ("Present", "Absent", "Late", "Half-Day", "On Leave")
SHOP_DEPT_LABELS = {
    "mc": "Machine Shop",
    "fab": "Fabrication",
    "nc": "Powder Coating",
    "fit": "Fitting Shop",
    "maint": "Maintenance",
    "all": "Plant Management",
}
STAFF_DEPARTMENTS = (
    "Machine Shop",
    "Fabrication",
    "Powder Coating",
    "Pre-Treatment",
    "Fitting Shop",
    "Maintenance",
    "Spare Shop",
    "Body Conveyor Line",
    "Door Fitting Line",
    "Locker Making Line",
    "Quality / QC",
    "Plant Management",
)

COMPLAINT_CATEGORIES = (
    "Machine Breakdown",
    "Electrical",
    "Welding/Press Fault",
    "Plumbing/Facility",
    "Safety/5S",
    "Line Tooling",
)
COMPLAINT_PRIORITIES = ("Normal", "Urgent", "Line-Stoppage")
COMPLAINT_STATUSES = ("Open", "In-Progress", "Closed")

DEFAULT_PLANT_MODULES = [
    ("wip_stage_handover",     "WIP Stage Handover",            "Track in-plant WIP handovers between production stages",            {}),
    ("plant_complaints",       "Plant Complaints & Photo Log",  "Log inside-plant complaints with photos and resolution tracking",   {"requireMandatoryPhotos": True, "maxPhotos": 3, "maxSizeKb": 500}),
    ("staff_attendance",       "Staff GPS Attendance",          "GPS check-in/out attendance for plant staff with admin overrides",    {"plantLat": 0, "plantLng": 0, "geofenceMeters": 150, "cutoffTimeIst": "10:30", "enforceGeofence": True, "requireFacialVerification": True, "faceMatchTolerance": 0.55}),
    ("staff_leave",            "Staff Leave Approval",          "Staff leave requests and Manager/Admin approval workflow",          {"requireReason": True}),
    ("staff_backup_coverage",  "Staff Backup Coverage",         "Assign backup staff coverage when a team member is on leave",       {}),
    ("qc_rework",              "QC Inspection & Rework",        "In-process quality inspection logs and rework tracking",            {}),
    ("machine_downtime",       "Machine Downtime Log",          "Log power press, welding, and booth breakdowns and repair times",   {}),
    ("shift_handover",         "Shift Handover Notes",          "Shift A to Shift B supervisor handover logs and pending items",     {}),
    ("plant_notice_board",     "Plant Notice Board",            "Pinned inside-plant circulars and operational notices for staff",   {}),
    ("telegram_module_alerts", "Telegram Module Alerts",        "Send automated Telegram alerts for enabled plant modules",          {"notifyComplaints": True, "notifyLeave": True, "notifyDowntime": True}),
    ("ai_assistant",           "AI Voice Assistant (Vani)",     "Bilingual Hindi/English inside-plant voice & chat assistant for staff", {}),
]
PLANT_MODULE_META = {k: {"label": lbl, "description": desc, "defaultConfig": cfg} for k, lbl, desc, cfg in DEFAULT_PLANT_MODULES}


def _get_deploy_id():
    h = hashlib.sha256()
    for fname in ("server.py", "index.html", "sw.js", "manifest.json"):
        fpath = os.path.join(BASE_DIR, fname)
        if os.path.exists(fpath):
            try:
                with open(fpath, "rb") as fh:
                    h.update(fh.read())
            except Exception:
                pass
    return f"{APP_VERSION}:{h.hexdigest()[:8]}"

_last_backup_date = None


def _load_secret_key():
    env_key = os.environ.get("SECRET_KEY", "").strip()
    if env_key:
        return env_key
    try:
        if os.path.exists(SECRET_FILE):
            with open(SECRET_FILE, "r", encoding="utf-8") as f:
                k = f.read().strip()
                if k:
                    return k
        k = secrets.token_hex(32)
        with open(SECRET_FILE, "w", encoding="utf-8") as f:
            f.write(k)
        return k
    except Exception:
        return "triveni-ppc-fallback-secret-key-change-me"


app.secret_key = _load_secret_key()
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(days=30)
app.config["MAX_CONTENT_LENGTH"] = 5 * 1024 * 1024  # 5 MB request body cap


@app.errorhandler(413)
def handle_payload_too_large(_err):
    return jsonify({"error": "Request payload too large (max 5 MB)."}), 413


_SAFE_AVATAR_RE = re.compile(r"^data:image/(?:jpeg|jpg|png|webp);base64,[A-Za-z0-9+/=]+$", re.I)


def _is_https_request():
    if getattr(request, "is_secure", False):
        return True
    xfp = str(request.headers.get("X-Forwarded-Proto", "") or "").split(",")[0].strip().lower()
    return xfp == "https"


def _client_ip():
    xff = str(request.headers.get("X-Forwarded-For", "") or "").split(",")[0].strip()
    return (xff or str(getattr(request, "remote_addr", "") or "unknown"))[:64]


def _csv_safe(val):
    s = str(val if val is not None else "")
    if s and s[0] in ("=", "+", "-", "@", "\t", "\r"):
        return "'" + s
    return s


def _rate_limit_check(rate_key, max_attempts, window_sec, lock_sec=900):
    """Cross-worker SQLite rate limiter. Returns (allowed, retry_after_sec)."""
    now_ts = int(time.time())
    with get_conn() as conn:
        row = conn.execute(
            "SELECT count, reset_at, locked_until FROM auth_rate_limits WHERE rate_key = ?",
            (rate_key,),
        ).fetchone()
    if not row:
        return True, 0
    cnt, reset_at, locked_until = int(row[0] or 0), int(row[1] or 0), int(row[2] or 0)
    if locked_until > now_ts:
        return False, locked_until - now_ts
    if reset_at <= now_ts:
        return True, 0
    if cnt >= max_attempts:
        return False, max(1, reset_at - now_ts)
    return True, 0


def _rate_limit_hit(rate_key, max_attempts, window_sec, lock_sec=900):
    """Increment rate-limit counter; locks out for lock_sec when max_attempts is reached."""
    now_ts = int(time.time())
    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute(
            "SELECT count, reset_at, locked_until FROM auth_rate_limits WHERE rate_key = ?",
            (rate_key,),
        ).fetchone()
        if not row or int(row[1] or 0) <= now_ts:
            new_cnt = 1
            new_reset = now_ts + window_sec
            new_lock = 0
        else:
            new_cnt = int(row[0] or 0) + 1
            new_reset = int(row[1] or 0)
            new_lock = int(row[2] or 0)
        if new_cnt >= max_attempts:
            new_lock = max(new_lock, now_ts + lock_sec)
        conn.execute(
            "INSERT OR REPLACE INTO auth_rate_limits (rate_key, count, reset_at, locked_until) VALUES (?, ?, ?, ?)",
            (rate_key, new_cnt, new_reset, new_lock),
        )
        conn.commit()
    return new_cnt, max(0, new_lock - now_ts)


def _rate_limit_clear(rate_key):
    try:
        with get_conn() as conn:
            conn.execute("DELETE FROM auth_rate_limits WHERE rate_key = ?", (rate_key,))
            conn.commit()
    except Exception:
        pass


def _is_valid_avatar_data(val):
    if not val:
        return True
    s = str(val).strip()
    if len(s) > 180_000:
        return False
    return bool(_SAFE_AVATAR_RE.match(s))

DEFAULT_USERS = [
    {"id": "u_admin", "loginId": "admin",    "name": "System Admin",   "pin": "0000", "role": "admin",      "shop": "all", "shift": "AB", "responsibility": "Full Control, Modify & Delete",   "blocked": False, "pending": False},
    {"id": "u_mgr",   "loginId": "manager",  "name": "Plant Manager",  "pin": "9999", "role": "manager",    "shop": "all", "shift": "AB", "responsibility": "Targets, Members & Verification", "blocked": False, "pending": False},
    {"id": "u_inc",   "loginId": "incharge", "name": "Plant Incharge", "pin": "8888", "role": "incharge",   "shop": "all", "shift": "AB", "responsibility": "Daily Shop Submissions",          "blocked": False, "pending": False},
    {"id": "u_sup1",  "loginId": "sup1",     "name": "Manoj Sharma",   "pin": "1001", "role": "supervisor", "shop": "mc",  "shift": "A",  "responsibility": "Machine Shop Flow View",          "blocked": False, "pending": False},
    {"id": "u_sup2",  "loginId": "sup2",     "name": "Pardeep Verma",  "pin": "1002", "role": "supervisor", "shop": "fab", "shift": "A",  "responsibility": "Fabrication Flow View",           "blocked": False, "pending": False},
    {"id": "u_sup3",  "loginId": "sup3",     "name": "Rahul Singh",    "pin": "1003", "role": "supervisor", "shop": "nc",  "shift": "B",  "responsibility": "Powder Coating Flow View",        "blocked": False, "pending": False},
    {"id": "u_sup4",  "loginId": "sup4",     "name": "Sandeep Kumar",  "pin": "1004", "role": "supervisor", "shop": "fit", "shift": "B",  "responsibility": "Fitting Flow View",               "blocked": False, "pending": False},
]

DEFAULT_ROLES = [
    {"key": "admin",      "name": "Admin",          "level": 1, "system": True, "perms": {"submitReports": True,  "registerLots": True,  "verifyReports": True,  "assignTargets": True,  "viewMembers": True,  "approveMembers": True,  "modifyMembers": True,  "modifyDelete": True,  "viewReports": True}},
    {"key": "manager",    "name": "Manager",        "level": 2, "system": True, "perms": {"submitReports": False, "registerLots": True,  "verifyReports": True,  "assignTargets": True,  "viewMembers": True,  "approveMembers": True,  "modifyMembers": False, "modifyDelete": False, "viewReports": True}},
    {"key": "incharge",   "name": "Plant Incharge", "level": 3, "system": True, "perms": {"submitReports": True,  "registerLots": True,  "verifyReports": False, "assignTargets": False, "viewMembers": False, "approveMembers": False, "modifyMembers": False, "modifyDelete": False, "viewReports": True}},
    {"key": "supervisor", "name": "Supervisor",     "level": 4, "system": True, "perms": {"submitReports": True,  "registerLots": False, "verifyReports": False, "assignTargets": False, "viewMembers": False, "approveMembers": False, "modifyMembers": False, "modifyDelete": False, "viewReports": True}},
]


def get_conn():
    conn = sqlite3.connect(DB_PATH, timeout=20)
    try:
        conn.execute("PRAGMA busy_timeout=20000;")
    except Exception:
        pass
    return conn


def init_db():
    os.makedirs(BACKUP_DIR, exist_ok=True)
    os.makedirs(UPLOADS_COMPLAINTS_DIR, exist_ok=True)
    os.makedirs(UPLOADS_QC_DIR, exist_ok=True)
    with get_conn() as conn:
        try:
            conn.execute("PRAGMA journal_mode=WAL;")
            conn.execute("PRAGMA synchronous=NORMAL;")
        except sqlite3.OperationalError:
            pass
        conn.execute("""
            CREATE TABLE IF NOT EXISTS docs (
                path TEXT PRIMARY KEY,
                data TEXT NOT NULL,
                version INTEGER NOT NULL,
                updated_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS auth_rate_limits (
                rate_key TEXT PRIMARY KEY,
                count INTEGER NOT NULL DEFAULT 0,
                reset_at INTEGER NOT NULL DEFAULT 0,
                locked_until INTEGER NOT NULL DEFAULT 0
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS otps (
                login_id TEXT PRIMARY KEY,
                name TEXT NOT NULL,
                mobile TEXT NOT NULL,
                code TEXT NOT NULL,
                expires_at INTEGER NOT NULL,
                created_at TEXT NOT NULL,
                attempts INTEGER NOT NULL DEFAULT 0
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS tg_links (
                login_id TEXT PRIMARY KEY,
                chat_id TEXT NOT NULL,
                updated_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS reg_otps (
                login_id TEXT PRIMARY KEY,
                mobile TEXT NOT NULL,
                code TEXT NOT NULL,
                verified INTEGER NOT NULL DEFAULT 0,
                expires_at INTEGER NOT NULL,
                created_at TEXT NOT NULL,
                attempts INTEGER NOT NULL DEFAULT 0
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS ai_feedback (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                query TEXT NOT NULL,
                reply_source TEXT NOT NULL,
                rating TEXT NOT NULL,
                lang TEXT NOT NULL,
                role TEXT NOT NULL,
                created_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS module_settings (
                module_key TEXT PRIMARY KEY,
                is_enabled INTEGER NOT NULL DEFAULT 1,
                config_json TEXT NOT NULL DEFAULT '{}',
                updated_by TEXT NOT NULL DEFAULT 'System',
                updated_at_ist TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS module_audit_log (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                module_key TEXT NOT NULL,
                new_state TEXT NOT NULL,
                admin_name TEXT NOT NULL,
                timestamp_ist TEXT NOT NULL
            )
        """)
        seed_ts = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p IST")
        conn.execute("""
            CREATE TABLE IF NOT EXISTS plant_complaints (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                category TEXT NOT NULL,
                department TEXT NOT NULL,
                machine_or_station TEXT NOT NULL,
                priority TEXT NOT NULL DEFAULT 'Normal',
                description TEXT NOT NULL,
                before_photo TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Open',
                assigned_to TEXT NOT NULL DEFAULT '',
                raised_by TEXT NOT NULL,
                created_at_ist TEXT NOT NULL,
                after_photo TEXT NOT NULL DEFAULT '',
                resolution_remarks TEXT NOT NULL DEFAULT '',
                closed_by TEXT NOT NULL DEFAULT '',
                closed_at_ist TEXT NOT NULL DEFAULT '',
                created_ts INTEGER NOT NULL DEFAULT 0,
                created_date TEXT NOT NULL DEFAULT ''
            )
        """)
        for m_key, _m_lbl, _m_desc, m_cfg in DEFAULT_PLANT_MODULES:
            conn.execute(
                """
                INSERT OR IGNORE INTO module_settings
                    (module_key, is_enabled, config_json, updated_by, updated_at_ist)
                VALUES (?, 1, ?, 'System', ?)
                """,
                (m_key, json.dumps(m_cfg, separators=(",", ":")), seed_ts),
            )
        # Ensure existing Section 2 plant_complaints config gets default requireMandatoryPhotos=True if absent
        pc_row = conn.execute(
            "SELECT config_json FROM module_settings WHERE module_key = 'plant_complaints'"
        ).fetchone()
        if pc_row:
            try:
                pc_cfg = json.loads(pc_row[0] or "{}")
                if not isinstance(pc_cfg, dict):
                    pc_cfg = {}
            except Exception:
                pc_cfg = {}
            if "requireMandatoryPhotos" not in pc_cfg:
                pc_cfg["requireMandatoryPhotos"] = True
                conn.execute(
                    "UPDATE module_settings SET config_json = ? WHERE module_key = 'plant_complaints'",
                    (json.dumps(pc_cfg, separators=(",", ":")),),
                )
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_attendance (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id TEXT NOT NULL,
                login_id TEXT NOT NULL,
                staff_name TEXT NOT NULL,
                role TEXT NOT NULL DEFAULT '',
                department TEXT NOT NULL DEFAULT 'Plant Management',
                work_date TEXT NOT NULL,
                status TEXT NOT NULL DEFAULT 'Present',
                check_in_ist TEXT NOT NULL DEFAULT '',
                check_in_lat REAL,
                check_in_lng REAL,
                check_in_distance_m REAL,
                check_out_ist TEXT NOT NULL DEFAULT '',
                check_out_lat REAL,
                check_out_lng REAL,
                check_out_distance_m REAL,
                is_override INTEGER NOT NULL DEFAULT 0,
                override_remark TEXT NOT NULL DEFAULT '',
                override_by TEXT NOT NULL DEFAULT '',
                override_at_ist TEXT NOT NULL DEFAULT '',
                updated_at_ist TEXT NOT NULL DEFAULT '',
                UNIQUE(user_id, work_date)
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_attendance_audit (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id TEXT NOT NULL,
                staff_name TEXT NOT NULL,
                work_date TEXT NOT NULL,
                old_status TEXT NOT NULL DEFAULT '',
                new_status TEXT NOT NULL,
                remark TEXT NOT NULL,
                admin_name TEXT NOT NULL,
                timestamp_ist TEXT NOT NULL
            )
        """)
        sa_row = conn.execute(
            "SELECT config_json FROM module_settings WHERE module_key = 'staff_attendance'"
        ).fetchone()
        if sa_row:
            try:
                sa_cfg = json.loads(sa_row[0] or "{}")
                if not isinstance(sa_cfg, dict):
                    sa_cfg = {}
            except Exception:
                sa_cfg = {}
            sa_changed = False
            if "cutoffTimeIst" not in sa_cfg:
                sa_cfg["cutoffTimeIst"] = "10:30"
                if sa_cfg.get("geofenceMeters") in (None, 250):
                    sa_cfg["geofenceMeters"] = 150
                sa_changed = True
            if "enforceGeofence" not in sa_cfg:
                sa_cfg["enforceGeofence"] = True
                sa_changed = True
            if "geofenceMeters" not in sa_cfg:
                sa_cfg["geofenceMeters"] = 150
                sa_changed = True
            if "plantLat" not in sa_cfg:
                sa_cfg["plantLat"] = 0
                sa_changed = True
            if "plantLng" not in sa_cfg:
                sa_cfg["plantLng"] = 0
                sa_changed = True
            if "requireFacialVerification" not in sa_cfg:
                sa_cfg["requireFacialVerification"] = True
                sa_changed = True
            if "faceMatchTolerance" not in sa_cfg:
                sa_cfg["faceMatchTolerance"] = 0.55
                sa_changed = True
            if sa_changed:
                conn.execute(
                    "UPDATE module_settings SET config_json = ? WHERE module_key = 'staff_attendance'",
                    (json.dumps(sa_cfg, separators=(",", ":")),),
                )
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_face_profiles (
                user_id TEXT PRIMARY KEY,
                staff_name TEXT NOT NULL DEFAULT '',
                department TEXT NOT NULL DEFAULT 'Plant Management',
                face_descriptor TEXT NOT NULL DEFAULT '',
                face_status TEXT NOT NULL DEFAULT 'not_registered',
                pending_face_descriptor TEXT NOT NULL DEFAULT '',
                pending_requested_at_ist TEXT NOT NULL DEFAULT '',
                face_updated_by TEXT NOT NULL DEFAULT '',
                face_updated_at_ist TEXT NOT NULL DEFAULT '',
                last_review_remark TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_leaves (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                staff_id TEXT NOT NULL,
                staff_name TEXT NOT NULL,
                department TEXT NOT NULL DEFAULT 'Plant Management',
                leave_type TEXT NOT NULL,
                from_date TEXT NOT NULL,
                to_date TEXT NOT NULL,
                total_days REAL NOT NULL DEFAULT 1,
                reason TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Pending',
                reviewed_by TEXT NOT NULL DEFAULT '',
                review_remarks TEXT NOT NULL DEFAULT '',
                created_at_ist TEXT NOT NULL,
                reviewed_at_ist TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS wip_handovers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                from_stage TEXT NOT NULL,
                to_stage TEXT NOT NULL,
                model_or_batch TEXT NOT NULL,
                sent_qty INTEGER NOT NULL,
                received_qty INTEGER NOT NULL DEFAULT 0,
                shop_strength INTEGER,
                remarks TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Pending',
                sent_by TEXT NOT NULL,
                sent_by_id TEXT NOT NULL DEFAULT '',
                sent_at_ist TEXT NOT NULL,
                confirmed_by TEXT NOT NULL DEFAULT '',
                confirmed_remarks TEXT NOT NULL DEFAULT '',
                confirmed_at_ist TEXT NOT NULL DEFAULT '',
                work_date TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_shop_ownership (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                shop_name TEXT NOT NULL,
                line_name TEXT NOT NULL DEFAULT 'General',
                shift_name TEXT NOT NULL DEFAULT 'AB',
                primary_staff_id TEXT NOT NULL,
                primary_staff_name TEXT NOT NULL,
                updated_by TEXT NOT NULL DEFAULT '',
                updated_at_ist TEXT NOT NULL DEFAULT '',
                UNIQUE(shop_name, line_name, shift_name)
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_backup_assignments (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                ownership_id INTEGER NOT NULL,
                work_date TEXT NOT NULL,
                shop_name TEXT NOT NULL,
                line_name TEXT NOT NULL DEFAULT 'General',
                shift_name TEXT NOT NULL DEFAULT 'AB',
                primary_staff_id TEXT NOT NULL,
                primary_staff_name TEXT NOT NULL,
                backup_staff_id TEXT NOT NULL,
                backup_staff_name TEXT NOT NULL,
                reason TEXT NOT NULL DEFAULT '',
                assigned_by TEXT NOT NULL DEFAULT '',
                assigned_at_ist TEXT NOT NULL DEFAULT '',
                UNIQUE(ownership_id, work_date)
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS qc_rework_logs (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                defect_type TEXT NOT NULL,
                department TEXT NOT NULL,
                model_or_batch TEXT NOT NULL,
                qty INTEGER NOT NULL DEFAULT 1,
                remarks TEXT NOT NULL DEFAULT '',
                photo_url TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Pending Rework',
                logged_by TEXT NOT NULL,
                logged_at_ist TEXT NOT NULL,
                reworked_by TEXT NOT NULL DEFAULT '',
                reworked_at_ist TEXT NOT NULL DEFAULT '',
                rework_remarks TEXT NOT NULL DEFAULT '',
                cleared_by TEXT NOT NULL DEFAULT '',
                cleared_at_ist TEXT NOT NULL DEFAULT '',
                clear_remarks TEXT NOT NULL DEFAULT '',
                work_date TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS machine_downtime_logs (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                complaint_id INTEGER,
                machine_id TEXT NOT NULL,
                department TEXT NOT NULL,
                start_time_ist TEXT NOT NULL,
                start_ts INTEGER NOT NULL DEFAULT 0,
                fixed_time_ist TEXT NOT NULL DEFAULT '',
                fixed_ts INTEGER NOT NULL DEFAULT 0,
                total_minutes INTEGER NOT NULL DEFAULT 0,
                root_cause TEXT NOT NULL DEFAULT '',
                attended_by TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Open',
                source TEXT NOT NULL DEFAULT 'Manual',
                logged_by TEXT NOT NULL DEFAULT '',
                work_date TEXT NOT NULL DEFAULT '',
                updated_at_ist TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS shift_handovers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                department TEXT NOT NULL,
                shift_name TEXT NOT NULL DEFAULT 'Shift A',
                pending_jobs TEXT NOT NULL,
                machine_issues TEXT NOT NULL DEFAULT '',
                next_shift_priority TEXT NOT NULL,
                submitted_by TEXT NOT NULL,
                submitted_by_id TEXT NOT NULL DEFAULT '',
                submitted_at_ist TEXT NOT NULL,
                work_date TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS plant_notices (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                title TEXT NOT NULL,
                category TEXT NOT NULL DEFAULT 'Factory Circular',
                body TEXT NOT NULL,
                is_pinned INTEGER NOT NULL DEFAULT 0,
                posted_by TEXT NOT NULL,
                posted_by_id TEXT NOT NULL DEFAULT '',
                posted_at_ist TEXT NOT NULL,
                work_date TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS plant_notice_reads (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                notice_id INTEGER NOT NULL,
                user_id TEXT NOT NULL,
                staff_name TEXT NOT NULL,
                department TEXT NOT NULL DEFAULT 'Plant Management',
                read_at_ist TEXT NOT NULL,
                UNIQUE(notice_id, user_id)
            )
        """)
        # Race-safe idempotent migrations for concurrent WSGI workers
        lv_cols = {r[1] for r in conn.execute("PRAGMA table_info(staff_leaves)").fetchall()}
        for col_name, col_def in (
            ("approver_id", "TEXT NOT NULL DEFAULT ''"),
            ("approver_name", "TEXT NOT NULL DEFAULT ''"),
        ):
            if col_name not in lv_cols:
                try:
                    conn.execute(f"ALTER TABLE staff_leaves ADD COLUMN {col_name} {col_def}")
                except sqlite3.OperationalError:
                    pass
        nt_cols = {r[1] for r in conn.execute("PRAGMA table_info(plant_notices)").fetchall()}
        if "department" not in nt_cols:
            try:
                conn.execute("ALTER TABLE plant_notices ADD COLUMN department TEXT NOT NULL DEFAULT 'All Plant'")
            except sqlite3.OperationalError:
                pass
        sa_cols = {r[1] for r in conn.execute("PRAGMA table_info(staff_attendance)").fetchall()}
        for col_name, col_def in (
            ("face_verified", "INTEGER NOT NULL DEFAULT 0"),
            ("shift_name", "TEXT NOT NULL DEFAULT ''"),
            ("overtime_minutes", "INTEGER NOT NULL DEFAULT 0"),
        ):
            if col_name not in sa_cols:
                try:
                    conn.execute(f"ALTER TABLE staff_attendance ADD COLUMN {col_name} {col_def}")
                except sqlite3.OperationalError:
                    pass
        for tbl_name in ("otps", "reg_otps"):
            t_cols = {r[1] for r in conn.execute(f"PRAGMA table_info({tbl_name})").fetchall()}
            if "attempts" not in t_cols:
                try:
                    conn.execute(f"ALTER TABLE {tbl_name} ADD COLUMN attempts INTEGER NOT NULL DEFAULT 0")
                except sqlite3.OperationalError:
                    pass
        conn.commit()


def create_daily_backup():
    global _last_backup_date
    today = now_ist().strftime("%Y-%m-%d")
    if _last_backup_date == today:
        return
    if not os.path.exists(DB_PATH):
        return
    backup_file = os.path.join(BACKUP_DIR, f"triveni_ppc_{today}.db")
    if os.path.exists(backup_file):
        _last_backup_date = today
        return
    try:
        shutil.copy2(DB_PATH, backup_file)
        _last_backup_date = today
        files = sorted(
            [f for f in os.listdir(BACKUP_DIR) if f.startswith("triveni_ppc_") and f.endswith(".db")]
        )
        while len(files) > MAX_BACKUPS:
            os.remove(os.path.join(BACKUP_DIR, files.pop(0)))
    except Exception:
        pass


def get_doc(path="ppc/state"):
    with get_conn() as conn:
        row = conn.execute(
            "SELECT data, version, updated_at FROM docs WHERE path = ?", (path,)
        ).fetchone()
        if row:
            return json.loads(row[0]), row[1], row[2]
    return None, 0, None


def get_or_init_state():
    data, ver, upd = get_doc("ppc/state")
    if isinstance(data, dict):
        if not isinstance(data.get("users"), list) or not data["users"]:
            data["users"] = json.loads(json.dumps(DEFAULT_USERS))
        if not isinstance(data.get("roles"), list) or not data["roles"]:
            data["roles"] = json.loads(json.dumps(DEFAULT_ROLES))
        deploy_id = _get_deploy_id()
        if data.get("lastAnnouncedVersion") != deploy_id or (
            data.get("lastTgAnnouncedVersion") != deploy_id and (time.time() - _last_tg_auto_attempt >= 300)
        ):
            data, ver, upd = _ensure_app_update_announced(data, ver, upd)
        return data, ver, upd
    fresh = {
        "users": json.loads(json.dumps(DEFAULT_USERS)),
        "roles": json.loads(json.dumps(DEFAULT_ROLES)),
        "features": {
            "strictOverProductionBlock": True,
            "enableExtraProductionSection": True,
            "requireVerifiedForDownstream": False,
            "enablePowderColorShades": True,
            "enableBufferOpeningStock": True,
            "strict10CharLotFormat": True,
            "enableCustomShopNotes": True,
        },
        "customFields": [],
        "targets": [],
        "lots": [],
        "submissions": [],
        "extraProductions": [],
        "bufferStock": {},
        "audit": [],
        "notifications": [],
        "loginLogs": [],
        "telegram": {"botToken": "", "defaultChatId": "", "autoGroupUpdates": True},
        "lastAnnouncedVersion": _get_deploy_id(),
        "lastAnnouncedAt": now_ist().strftime("%d/%m/%Y, %I:%M %p"),
        "lastTgAnnouncedVersion": "",
        "lastTgAnnouncedAt": "",
    }
    fresh["notifications"].insert(0, {
        "id": f"appupd_{int(time.time()*1000)}",
        "type": "app_update",
        "title": APP_UPDATE_TITLE,
        "detail": f"v{APP_VERSION}\n{APP_UPDATE_NOTES}",
        "roles": None,
        "by": "System Update",
        "byId": "",
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [],
    })
    for u in fresh["users"]:
        if u.get("pin"):
            u["pinHash"] = generate_password_hash(str(u["pin"]))
            u["pin"] = ""
    ver, upd = save_doc("ppc/state", fresh)
    return fresh, ver, upd


def get_version(path="ppc/state"):
    with get_conn() as conn:
        row = conn.execute("SELECT version FROM docs WHERE path = ?", (path,)).fetchone()
        return row[0] if row else 0


def save_doc(path, payload):
    now_str = now_ist().isoformat(timespec="seconds")
    raw_json = json.dumps(payload, separators=(",", ":"))
    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute("SELECT version FROM docs WHERE path = ?", (path,)).fetchone()
        new_ver = (row[0] + 1) if row else 1
        conn.execute(
            "INSERT OR REPLACE INTO docs (path, data, version, updated_at) VALUES (?, ?, ?, ?)",
            (path, raw_json, new_ver, now_str),
        )
        conn.commit()
    create_daily_backup()
    return new_ver, now_str


def clean_phone(val):
    return re.sub(r"[^0-9]", "", str(val or ""))


def save_tg_link(login_id, chat_id):
    lid = str(login_id or "").strip().lower()
    cid = str(chat_id or "").strip()
    if not lid or not _is_private_chat_id(cid):
        return
    now_str = now_ist().isoformat(timespec="seconds")
    with get_conn() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO tg_links (login_id, chat_id, updated_at) VALUES (?, ?, ?)",
            (lid, cid, now_str),
        )
        conn.commit()


def get_tg_link(login_id):
    lid = str(login_id or "").strip().lower()
    if not lid:
        return ""
    with get_conn() as conn:
        row = conn.execute("SELECT chat_id FROM tg_links WHERE login_id = ?", (lid,)).fetchone()
        return str(row[0]).strip() if row else ""


def _verify_user_pin(user, pin_plain):
    pin_str = str(pin_plain or "").strip()
    if not pin_str:
        return False
    pin_hash = str(user.get("pinHash", "")).strip()
    if pin_hash:
        try:
            if check_password_hash(pin_hash, pin_str):
                return True
        except Exception:
            pass
    legacy_pin = str(user.get("pin", "")).strip()
    if legacy_pin and legacy_pin == pin_str:
        # Seamless upgrade to hashed password
        user["pinHash"] = generate_password_hash(pin_str)
        user["pin"] = ""
        return True
    return False


def _bump_session_ver(user):
    if isinstance(user, dict):
        user["sessionVer"] = int(user.get("sessionVer", 1) or 1) + 1


def _set_user_pin(user, new_pin_plain):
    user["pinHash"] = generate_password_hash(str(new_pin_plain).strip())
    user["pin"] = ""
    _bump_session_ver(user)


def _sanitize_user(u, viewer=None, can_see_private=True):
    out = dict(u)
    out.pop("pinHash", None)
    out.pop("sessionVer", None)
    out["pin"] = ""
    if viewer is not None and not can_see_private and out.get("id") != viewer.get("id"):
        out["mobile"] = ""
        out["telegramChatId"] = ""
        out.pop("lastLogin", None)
    return out


def _sanitize_state(data, actor=None):
    if not isinstance(data, dict):
        return data
    out = dict(data)
    is_adm = bool(actor and actor.get("role") == "admin")
    can_see_contacts = bool(
        actor is None
        or is_adm
        or _is_admin_or_manager_role(data, actor)
        or _user_has_perm(data, actor, "approveMembers")
        or _user_has_perm(data, actor, "modifyMembers")
    )
    if isinstance(out.get("users"), list):
        users_src = out["users"]
        if actor is not None and not is_adm:
            users_src = [u for u in users_src if isinstance(u, dict) and u.get("role") != "admin"]
        out["users"] = [_sanitize_user(u, viewer=actor, can_see_private=can_see_contacts) for u in users_src if isinstance(u, dict)]
    if isinstance(out.get("telegram"), dict):
        tg = dict(out["telegram"])
        has_tok = bool(str(tg.get("botToken", "")).strip() or os.environ.get("TELEGRAM_BOT_TOKEN", "").strip())
        tg["configured"] = has_tok
        tg["autoGroupUpdates"] = (tg.get("autoGroupUpdates", True) is not False)
        tg["botToken"] = ""
        tg.pop("webhookSecret", None)
        if actor is not None and not is_adm:
            tg["defaultChatId"] = ""
        out["telegram"] = tg
    if actor is not None and not is_adm:
        out["loginLogs"] = []
        out["audit"] = []
    out["appVersion"] = APP_VERSION
    out["appUpdateTitle"] = APP_UPDATE_TITLE
    out["appUpdateNotes"] = APP_UPDATE_NOTES
    ai_cfg = out.get("ai") if isinstance(out.get("ai"), dict) else {}
    env_gem = os.environ.get("GEMINI_API_KEY", "").strip()
    saved_gem = str(ai_cfg.get("geminiApiKey", "")).strip()
    out["ai"] = {
        "configured": bool(env_gem or saved_gem),
        "source": "env" if env_gem else ("admin" if saved_gem else ""),
        "geminiApiKey": "",
    }
    return out


def _get_current_user(data):
    uid = session.get("user_id")
    if not uid or not isinstance(data, dict):
        return None
    sess_sv = session.get("sv")
    for u in data.get("users", []):
        if u.get("id") == uid and not u.get("blocked") and not u.get("pending"):
            user_sv = int(u.get("sessionVer", 1) or 1)
            if sess_sv is not None and int(sess_sv) != user_sv:
                session.clear()
                return None
            if sess_sv is None and user_sv > 1:
                session.clear()
                return None
            return u
    return None


def _user_has_perm(data, user, perm_key):
    if not user:
        return False
    if user.get("role") == "admin":
        return True
    roles = data.get("roles") or DEFAULT_ROLES
    role_obj = next((r for r in roles if r.get("key") == user.get("role")), None)
    if not role_obj:
        role_obj = next((r for r in DEFAULT_ROLES if r.get("key") == user.get("role")), None)
    if not role_obj or not isinstance(role_obj.get("perms"), dict):
        return False
    perms = role_obj["perms"]
    if perm_key in perms:
        return bool(perms[perm_key])
    if perm_key in ("viewMembers", "approveMembers", "modifyMembers"):
        return bool(perms.get("manageMembers"))
    return False


def _preserve_secrets_on_put(existing, incoming, actor):
    """Preserve password hashes & telegram botToken when frontend sends sanitized/empty values."""
    if not isinstance(existing, dict):
        return incoming
    ex_users = {u.get("id"): u for u in (existing.get("users") or []) if isinstance(u, dict)}
    ex_users_by_lid = {str(u.get("loginId", "")).lower(): u for u in (existing.get("users") or []) if isinstance(u, dict)}

    can_edit_any_user = bool(actor and (actor.get("role") == "admin" or _user_has_perm(existing, actor, "modifyMembers")))
    can_approve_user = bool(actor and (actor.get("role") == "admin" or _user_has_perm(existing, actor, "approveMembers")))

    if can_edit_any_user:
        new_users = []
        for u in (incoming.get("users") or []):
            if not isinstance(u, dict):
                continue
            u_copy = dict(u)
            prev = ex_users.get(u_copy.get("id")) or ex_users_by_lid.get(str(u_copy.get("loginId", "")).lower())
            # Non-admin with modifyMembers cannot modify or elevate to admin
            if actor and actor.get("role") != "admin":
                if prev and prev.get("role") == "admin":
                    new_users.append(dict(prev))
                    continue
                if str(u_copy.get("role", "")).strip().lower() == "admin":
                    u_copy["role"] = prev.get("role", "supervisor") if prev else "supervisor"
            raw_pin = str(u_copy.get("pin", "")).strip()
            if raw_pin:
                _set_user_pin(u_copy, raw_pin)
            elif prev:
                if prev.get("pinHash"):
                    u_copy["pinHash"] = prev["pinHash"]
                    u_copy["pin"] = ""
                elif prev.get("pin"):
                    _set_user_pin(u_copy, prev["pin"])
                if not u_copy.get("line") and prev.get("line") in ("body", "door", "both"):
                    if actor and actor.get("role") not in ("admin", "manager"):
                        u_copy["line"] = prev["line"]
            if u_copy.get("line") not in ("body", "door", "both"):
                u_copy["line"] = ""
            new_users.append(u_copy)
        incoming["users"] = new_users
    else:
        # Preserve server users list; allow self-profile fields and (if approveMembers) pending approval/rejection only
        in_by_id = {u.get("id"): u for u in (incoming.get("users") or []) if isinstance(u, dict) and u.get("id")}
        actor_id = actor.get("id") if actor else None
        preserved_users = []
        for ex_u in (existing.get("users") or []):
            if not isinstance(ex_u, dict):
                continue
            uid_k = ex_u.get("id")
            in_u = in_by_id.get(uid_k)
            if can_approve_user and ex_u.get("pending"):
                if in_u is None:
                    # Pending registration was rejected/removed by approver
                    continue
                u_copy = dict(ex_u)
                if in_u.get("pending") is False:
                    u_copy["pending"] = False
                preserved_users.append(u_copy)
                continue
            u_copy = dict(ex_u)
            if uid_k == actor_id and isinstance(in_u, dict):
                for self_field in ("name", "designation", "plant", "responsibility", "mobile", "shift", "department", "aiLang", "aiVoice"):
                    if self_field in in_u:
                        u_copy[self_field] = in_u[self_field]
                if "avatar" in in_u and _is_valid_avatar_data(in_u.get("avatar")):
                    u_copy["avatar"] = str(in_u.get("avatar") or "").strip()
                in_line = str(in_u.get("line", "") or "").strip().lower()
                if in_line in ("body", "door", "both"):
                    if actor.get("role") in ("admin", "manager") or not u_copy.get("line"):
                        u_copy["line"] = in_line
            preserved_users.append(u_copy)
        incoming["users"] = preserved_users

    # Preserve sessionVer on all users and validate avatar URLs
    for u in (incoming.get("users") or []):
        if isinstance(u, dict):
            prev = ex_users.get(u.get("id"))
            if prev and prev.get("sessionVer") and not u.get("sessionVer"):
                u["sessionVer"] = prev["sessionVer"]
            if "avatar" in u and not _is_valid_avatar_data(u.get("avatar")):
                u["avatar"] = prev.get("avatar", "") if prev else ""

    # Preserve Telegram botToken & webhookSecret
    ex_tg = existing.get("telegram") if isinstance(existing.get("telegram"), dict) else {}
    in_tg = incoming.get("telegram") if isinstance(incoming.get("telegram"), dict) else {}
    if actor and actor.get("role") != "admin":
        incoming["telegram"] = ex_tg
    else:
        if not str(in_tg.get("botToken", "")).strip() and ex_tg.get("botToken"):
            in_tg["botToken"] = ex_tg["botToken"]
        if ex_tg.get("webhookSecret") and not str(in_tg.get("webhookSecret", "")).strip():
            in_tg["webhookSecret"] = ex_tg["webhookSecret"]
        in_tg.pop("configured", None)
        if "autoGroupUpdates" not in in_tg:
            in_tg["autoGroupUpdates"] = (ex_tg.get("autoGroupUpdates", True) is not False)
        else:
            in_tg["autoGroupUpdates"] = bool(in_tg.get("autoGroupUpdates"))
        incoming["telegram"] = in_tg
    if existing.get("lastAnnouncedVersion"):
        incoming["lastAnnouncedVersion"] = existing["lastAnnouncedVersion"]
    if existing.get("lastAnnouncedAt"):
        incoming["lastAnnouncedAt"] = existing["lastAnnouncedAt"]
    if existing.get("lastTgAnnouncedVersion"):
        incoming["lastTgAnnouncedVersion"] = existing["lastTgAnnouncedVersion"]
    if existing.get("lastTgAnnouncedAt"):
        incoming["lastTgAnnouncedAt"] = existing["lastTgAnnouncedAt"]

    # Preserve Gemini API key when incoming is blank (unless Admin clears via /api/ai/config)
    ex_ai = existing.get("ai") if isinstance(existing.get("ai"), dict) else {}
    in_ai = incoming.get("ai") if isinstance(incoming.get("ai"), dict) else {}
    if actor and actor.get("role") != "admin":
        if ex_ai:
            incoming["ai"] = ex_ai
        else:
            incoming.pop("ai", None)
    else:
        kept_key = str(in_ai.get("geminiApiKey", "")).strip() or str(ex_ai.get("geminiApiKey", "")).strip()
        incoming["ai"] = {"geminiApiKey": kept_key}

    # Strict Server-Side RBAC for non-admin PUT /api/doc payloads
    if actor and actor.get("role") != "admin":
        is_mod_del = _user_has_perm(existing, actor, "modifyDelete")
        can_reg_lot = _user_has_perm(existing, actor, "registerLots")
        can_target = _user_has_perm(existing, actor, "assignTargets")
        can_submit = _user_has_perm(existing, actor, "submitReports")
        can_verify = _user_has_perm(existing, actor, "verifyReports")

        # Admin-only keys: roles, features, customFields, loginLogs
        for adm_key in ("roles", "features", "customFields", "loginLogs"):
            if adm_key in existing:
                incoming[adm_key] = existing[adm_key]

        # Audit log is strictly append-only for non-admins (prevent wiping audit trail)
        ex_aud = existing.get("audit") if isinstance(existing.get("audit"), list) else []
        in_aud = incoming.get("audit") if isinstance(incoming.get("audit"), list) else []
        ex_aud_ids = {a.get("id") for a in ex_aud if isinstance(a, dict) and a.get("id")}
        new_aud = [a for a in in_aud if isinstance(a, dict) and a.get("id") and a.get("id") not in ex_aud_ids]
        incoming["audit"] = (new_aud[:10] + ex_aud)[:350]

        # Buffer stock: only modifyDelete
        if not is_mod_del and "bufferStock" in existing:
            incoming["bufferStock"] = existing["bufferStock"]

        # Targets: only assignTargets or modifyDelete
        if not (can_target or is_mod_del):
            incoming["targets"] = existing.get("targets", [])
        elif not is_mod_del:
            ex_t = existing.get("targets") if isinstance(existing.get("targets"), list) else []
            in_t = incoming.get("targets") if isinstance(incoming.get("targets"), list) else []
            ex_t_ids = {t.get("id") for t in ex_t if isinstance(t, dict) and t.get("id")}
            new_t = [t for t in in_t if isinstance(t, dict) and t.get("id") and t.get("id") not in ex_t_ids]
            incoming["targets"] = new_t + ex_t

        # Lots: registerLots can add new lots; only modifyDelete can edit/delete existing lots
        if not is_mod_del:
            ex_l = existing.get("lots") if isinstance(existing.get("lots"), list) else []
            if can_reg_lot:
                in_l = incoming.get("lots") if isinstance(incoming.get("lots"), list) else []
                ex_l_ids = {l.get("id") for l in ex_l if isinstance(l, dict) and l.get("id")}
                new_l = [l for l in in_l if isinstance(l, dict) and l.get("id") and l.get("id") not in ex_l_ids]
                incoming["lots"] = new_l + ex_l
            else:
                incoming["lots"] = ex_l

        # Submissions & ExtraProductions: only modifyDelete can delete/modify existing entries
        if not is_mod_del:
            ex_s = existing.get("submissions") if isinstance(existing.get("submissions"), list) else []
            in_s = incoming.get("submissions") if isinstance(incoming.get("submissions"), list) else []
            in_s_map = {s.get("id"): s for s in in_s if isinstance(s, dict) and s.get("id")}
            kept_s = []
            for es in ex_s:
                if not isinstance(es, dict):
                    continue
                es_copy = dict(es)
                if can_verify and es_copy.get("id") in in_s_map:
                    ins = in_s_map[es_copy.get("id")]
                    if ins.get("verified") is True and not es_copy.get("verified"):
                        es_copy["verified"] = True
                        es_copy["verifiedBy"] = actor.get("name", "")
                        es_copy["verifiedAt"] = ins.get("verifiedAt") or now_ist().strftime("%d/%m/%Y, %I:%M:%S %p")
                kept_s.append(es_copy)
            if can_submit:
                ex_s_ids = {s.get("id") for s in ex_s if isinstance(s, dict) and s.get("id")}
                new_s = [s for s in in_s if isinstance(s, dict) and s.get("id") and s.get("id") not in ex_s_ids]
                incoming["submissions"] = new_s + kept_s
            else:
                incoming["submissions"] = kept_s

            ex_ep = existing.get("extraProductions") if isinstance(existing.get("extraProductions"), list) else []
            if can_submit:
                in_ep = incoming.get("extraProductions") if isinstance(incoming.get("extraProductions"), list) else []
                ex_ep_ids = {x.get("id") for x in ex_ep if isinstance(x, dict) and x.get("id")}
                new_ep = [x for x in in_ep if isinstance(x, dict) and x.get("id") and x.get("id") not in ex_ep_ids]
                incoming["extraProductions"] = new_ep + ex_ep
            else:
                incoming["extraProductions"] = ex_ep

    return incoming


def _merge_concurrent_lists(existing, incoming, list_keys):
    """If another device saved while this client was editing, preserve items added by the other device."""
    for key in list_keys:
        ex_list = existing.get(key)
        in_list = incoming.get(key)
        if not isinstance(ex_list, list) or not isinstance(in_list, list):
            continue
        in_ids = {item.get("id") for item in in_list if isinstance(item, dict) and item.get("id")}
        extras = [item for item in ex_list if isinstance(item, dict) and item.get("id") and item.get("id") not in in_ids]
        if extras:
            incoming[key] = extras + in_list


@app.before_request
def enforce_same_origin_csrf():
    """Block cross-origin CSRF on all state-changing /api/* routes (exempting Telegram webhook)."""
    if request.method in ("GET", "HEAD", "OPTIONS"):
        return None
    if not request.path.startswith("/api/") or request.path == "/api/telegram/webhook":
        return None
    expected_host = (request.headers.get("X-Forwarded-Host") or request.host or "").split(",")[0].strip().lower()
    origin = str(request.headers.get("Origin", "") or "").strip()
    referer = str(request.headers.get("Referer", "") or "").strip()
    if origin and origin.lower() != "null":
        orig_host = (urlparse(origin).netloc or "").strip().lower()
        if orig_host and expected_host and orig_host != expected_host:
            return jsonify({"error": "Cross-origin request blocked."}), 403
    elif referer:
        ref_host = (urlparse(referer).netloc or "").strip().lower()
        if ref_host and expected_host and ref_host != expected_host:
            return jsonify({"error": "Cross-origin referer blocked."}), 403
    return None


@app.after_request
def add_headers(response):
    if request.path.startswith("/api/"):
        response.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    response.headers.setdefault("X-Content-Type-Options", "nosniff")
    response.headers.setdefault("X-Frame-Options", "DENY")
    response.headers.setdefault("Referrer-Policy", "strict-origin-when-cross-origin")
    response.headers.setdefault("Permissions-Policy", "geolocation=(self), microphone=(self), camera=(self), payment=(), usb=()")
    response.headers.setdefault(
        "Content-Security-Policy",
        "default-src 'self'; "
        "script-src 'self' 'unsafe-inline' 'wasm-unsafe-eval' https://cdn.jsdelivr.net https://unpkg.com; "
        "style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; "
        "font-src 'self' https://fonts.gstatic.com data:; "
        "img-src 'self' data: blob:; "
        "media-src 'self' blob: mediastream:; "
        "connect-src 'self' https://cdn.jsdelivr.net https://unpkg.com; "
        "worker-src 'self' blob:; "
        "frame-ancestors 'none'; base-uri 'self'; form-action 'self'",
    )
    if _is_https_request():
        response.headers.setdefault("Strict-Transport-Security", "max-age=31536000; includeSubDomains")
        try:
            cookies = response.headers.getlist("Set-Cookie")
            if cookies:
                del response.headers["Set-Cookie"]
                for ck in cookies:
                    if "secure" not in ck.lower():
                        ck = ck + "; Secure"
                    response.headers.add("Set-Cookie", ck)
        except Exception:
            pass
    return response


@app.route("/")
def index():
    _maybe_auto_announce_update(on_startup=False)
    resp = send_from_directory(BASE_DIR, "index.html")
    resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    resp.headers["Pragma"] = "no-cache"
    resp.headers["Expires"] = "0"
    return resp


@app.route("/manifest.json")
def manifest_file():
    resp = send_from_directory(BASE_DIR, "manifest.json", mimetype="application/manifest+json")
    resp.headers["Cache-Control"] = "no-cache"
    return resp


@app.route("/sw.js")
def sw_file():
    resp = send_from_directory(BASE_DIR, "sw.js", mimetype="application/javascript")
    resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    return resp


_CACHED_FALLBACK_ICON = None


@app.route("/icon.png")
def icon_file():
    global _CACHED_FALLBACK_ICON
    if os.path.exists(os.path.join(BASE_DIR, "icon.png")):
        return send_from_directory(BASE_DIR, "icon.png", mimetype="image/png")
    if _CACHED_FALLBACK_ICON is None:
        try:
            with open(os.path.join(BASE_DIR, "index.html"), "r", encoding="utf-8") as f:
                m = re.search(r'const LOGO_DATA_URI = "data:image/png;base64,([^"]+)"', f.read())
            if m:
                _CACHED_FALLBACK_ICON = base64.b64decode(m.group(1))
            else:
                _CACHED_FALLBACK_ICON = b""
        except Exception:
            _CACHED_FALLBACK_ICON = b""
    if _CACHED_FALLBACK_ICON:
        resp = Response(_CACHED_FALLBACK_ICON, mimetype="image/png")
        resp.headers["Cache-Control"] = "public, max-age=86400"
        return resp
    return "", 404


@app.route("/api/health", methods=["GET"])
def api_health():
    data, current_v, updated_at = get_doc("ppc/state")
    actor = _get_current_user(data) if isinstance(data, dict) else None
    if actor and actor.get("role") == "admin":
        backup_count = len(os.listdir(BACKUP_DIR)) if os.path.exists(BACKUP_DIR) else 0
        return jsonify({"status": "ok", "version": current_v, "updated_at": updated_at, "backups": backup_count})
    return jsonify({"status": "ok"})


@app.route("/api/public/roles", methods=["GET"])
def api_public_roles():
    data, _, _ = get_or_init_state()
    roles = data.get("roles") or DEFAULT_ROLES
    return jsonify({"roles": roles, "aiEnabled": is_module_enabled("ai_assistant")})


@app.route("/api/telegram/check-link", methods=["GET"])
def api_telegram_check_link():
    login_id = re.sub(r"\s+", "", str(request.args.get("loginId", "")).strip().lower())
    if not login_id:
        return jsonify({"linked": False})
    cid = get_tg_link(login_id)
    if not _is_private_chat_id(cid):
        tok, _ = _get_telegram_config()
        if tok:
            cid = _lookup_private_chat_id(tok, login_id)
            if cid:
                save_tg_link(login_id, cid)
    return jsonify({"linked": bool(_is_private_chat_id(cid))})


# ---------------- SERVER-SIDE AUTHENTICATION ----------------

@app.route("/api/auth/me", methods=["GET"])
def api_auth_me():
    data, current_v, _ = get_or_init_state()
    u = _get_current_user(data)
    if not u:
        return jsonify({"authenticated": False, "user": None, "v": current_v})
    return jsonify({"authenticated": True, "user": _sanitize_user(u), "v": current_v})


@app.route("/api/auth/login", methods=["POST"])
def api_auth_login():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()[:60]
    pin = str(body.get("pin", "")).strip()[:80]
    device = str(body.get("device", "Web")).strip()[:30]
    if not login_id or not pin:
        return jsonify({"error": "Enter User ID and Password."}), 400

    ip = _client_ip()
    rk_pair = f"login:{ip}:{login_id}"
    rk_ip = f"login_ip:{ip}"
    ok_pair, wait_pair = _rate_limit_check(rk_pair, max_attempts=5, window_sec=900, lock_sec=900)
    ok_ip, wait_ip = _rate_limit_check(rk_ip, max_attempts=25, window_sec=900, lock_sec=900)
    if not ok_pair or not ok_ip:
        wait_m = max(1, (max(wait_pair, wait_ip) + 59) // 60)
        return jsonify({"error": f"Too many failed login attempts. Try again in {wait_m} minute(s)."}), 429

    data, _, _ = get_or_init_state()
    user = next((u for u in data.get("users", []) if str(u.get("loginId", "")).strip().lower() == login_id), None)
    if not user or not _verify_user_pin(user, pin):
        _rate_limit_hit(rk_pair, max_attempts=5, window_sec=900, lock_sec=900)
        _rate_limit_hit(rk_ip, max_attempts=25, window_sec=900, lock_sec=900)
        return jsonify({"error": "Invalid User ID or Password."}), 401
    if user.get("pending"):
        return jsonify({"error": "Account is pending Admin/Manager approval."}), 403
    if user.get("blocked"):
        return jsonify({"error": "Account disabled."}), 403

    _rate_limit_clear(rk_pair)
    now_str = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p")
    user["lastLogin"] = now_str
    user_sv = int(user.get("sessionVer", 1) or 1)
    user["sessionVer"] = user_sv
    logs = data.get("loginLogs") if isinstance(data.get("loginLogs"), list) else []
    logs.insert(0, {
        "id": f"lg_{int(time.time()*1000)}",
        "userId": user.get("id"),
        "loginId": user.get("loginId"),
        "name": user.get("name"),
        "role": user.get("role"),
        "at": now_str,
        "date": now_ist().strftime("%Y-%m-%d"),
        "device": device or "Web",
    })
    data["loginLogs"] = logs[:100]
    new_v, _ = save_doc("ppc/state", data)

    session.clear()
    session.permanent = True
    session["user_id"] = user.get("id")
    session["role"] = user.get("role")
    session["sv"] = user_sv
    return jsonify({"ok": True, "user": _sanitize_user(user), "v": new_v})


@app.route("/api/auth/logout", methods=["POST"])
def api_auth_logout():
    session.clear()
    return jsonify({"ok": True})


@app.route("/api/auth/reg-otp/send", methods=["POST"])
def api_reg_otp_send():
    body = request.get_json(silent=True) or {}
    login_id = re.sub(r"\s+", "", str(body.get("loginId", "")).strip().lower())
    name = str(body.get("name", "")).strip()
    mobile = clean_phone(body.get("mobile", ""))
    if not login_id or len(mobile) < 10:
        return jsonify({"error": "Enter valid User ID and 10-digit Mobile No."}), 400

    ip = _client_ip()
    ok_r, wait_r = _rate_limit_check(f"regotp:{ip}:{login_id}", max_attempts=3, window_sec=600, lock_sec=600)
    ok_rip, wait_rip = _rate_limit_check(f"regotp_ip:{ip}", max_attempts=10, window_sec=600, lock_sec=600)
    if not ok_r or not ok_rip:
        wait_m = max(1, (max(wait_r, wait_rip) + 59) // 60)
        return jsonify({"error": f"Too many OTP requests. Wait {wait_m} minute(s) and try again."}), 429
    _rate_limit_hit(f"regotp:{ip}:{login_id}", max_attempts=3, window_sec=600, lock_sec=600)
    _rate_limit_hit(f"regotp_ip:{ip}", max_attempts=10, window_sec=600, lock_sec=600)

    data, _, _ = get_or_init_state()
    if any(str(u.get("loginId", "")).strip().lower() == login_id for u in data.get("users", [])):
        return jsonify({"error": f"User ID '{login_id}' is already taken."}), 409

    token, _ = _get_telegram_config()
    chat_id = get_tg_link(login_id)
    if token and not _is_private_chat_id(chat_id):
        chat_id = _lookup_private_chat_id(token, login_id)
        if chat_id:
            save_tg_link(login_id, chat_id)

    if token and not _is_private_chat_id(chat_id):
        return jsonify({"error": "Link @TriveniUnit5Bot first and tap Start."}), 400

    otp_code = str(secrets.randbelow(900000) + 100000)
    expires_at = int(time.time()) + OTP_TTL_SECONDS
    now_str = now_ist().strftime("%H:%M:%S")
    mob10 = mobile[-10:]

    with get_conn() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO reg_otps (login_id, mobile, code, verified, expires_at, created_at) VALUES (?, ?, ?, 0, ?, ?)",
            (login_id, mob10, otp_code, expires_at, now_str),
        )
        conn.commit()

    if token and _is_private_chat_id(chat_id):
        msg = (
            f"Triveni Almirah PPC — Registration OTP\n\n"
            f"Name: {name or login_id}\n"
            f"User ID: {login_id}\n"
            f"Mobile: +91 {mob10}\n"
            f"OTP: {otp_code}\n\n"
            f"Valid for 10 minutes. Enter this code in the app to verify your mobile number."
        )
        _send_telegram_async(token, chat_id, msg)

    return jsonify({"ok": True, "expiresInSec": OTP_TTL_SECONDS})


@app.route("/api/auth/reg-otp/verify", methods=["POST"])
def api_reg_otp_verify():
    body = request.get_json(silent=True) or {}
    login_id = re.sub(r"\s+", "", str(body.get("loginId", "")).strip().lower())
    mobile = clean_phone(body.get("mobile", ""))
    otp = str(body.get("otp", "")).strip()
    if not login_id or len(mobile) < 10 or len(otp) != 6:
        return jsonify({"error": "Enter the 6-digit OTP sent to Telegram."}), 400

    now_ts = int(time.time())
    mob10 = mobile[-10:]
    with get_conn() as conn:
        row = conn.execute(
            "SELECT mobile, code, expires_at, attempts FROM reg_otps WHERE login_id = ?", (login_id,)
        ).fetchone()
        if not row:
            return jsonify({"error": "No active OTP found. Tap Send OTP first."}), 400
        if now_ts > row[2]:
            conn.execute("DELETE FROM reg_otps WHERE login_id = ?", (login_id,))
            conn.commit()
            return jsonify({"error": "OTP expired. Tap Resend OTP."}), 400
        if row[0] != mob10:
            return jsonify({"error": "Mobile number changed. Tap Resend OTP."}), 400
        if not hmac.compare_digest(str(row[1]), otp):
            tries = int(row[3] or 0) + 1
            if tries >= 5:
                conn.execute("DELETE FROM reg_otps WHERE login_id = ?", (login_id,))
                conn.commit()
                return jsonify({"error": "Too many incorrect OTP attempts. Request a new OTP."}), 429
            conn.execute("UPDATE reg_otps SET attempts = ? WHERE login_id = ?", (tries, login_id))
            conn.commit()
            return jsonify({"error": f"Incorrect OTP ({5 - tries} attempts left)."}), 400
        conn.execute("UPDATE reg_otps SET verified = 1 WHERE login_id = ?", (login_id,))
        conn.commit()
    return jsonify({"ok": True, "verified": True})


@app.route("/api/auth/register", methods=["POST"])
def api_auth_register():
    body = request.get_json(silent=True) or {}
    name = str(body.get("name", "")).strip()
    mobile = clean_phone(body.get("mobile", ""))
    login_id = re.sub(r"\s+", "", str(body.get("loginId", "")).strip().lower())
    pin = str(body.get("pin", "")).strip()
    shop = str(body.get("shop", "all")).strip() or "all"
    department = str(body.get("department", "")).strip()[:80]
    role = str(body.get("role", "supervisor")).strip().lower() or "supervisor"
    line = str(body.get("line", "")).strip().lower()
    if line not in ("body", "door", "both"):
        line = ""
    tg_id = str(body.get("telegramChatId", "")).strip()
    if not _is_private_chat_id(tg_id):
        tg_id = get_tg_link(login_id)
        if not tg_id:
            tok, _ = _get_telegram_config()
            if tok:
                tg_id = _lookup_private_chat_id(tok, login_id)
                if tg_id:
                    save_tg_link(login_id, tg_id)

    if not name or len(mobile) < 10 or not login_id:
        return jsonify({"error": "Enter Full Name, 10-digit Mobile No., and User ID."}), 400
    tok_cfg, _ = _get_telegram_config()
    if tok_cfg and not _is_private_chat_id(tg_id):
        return jsonify({"error": "Link @TriveniUnit5Bot first and tap Start before registering."}), 400
    if not body.get("joinedGroup"):
        return jsonify({"error": "Please join the Plant Telegram Group first."}), 400
    if tok_cfg:
        now_ts = int(time.time())
        with get_conn() as conn:
            otp_row = conn.execute(
                "SELECT mobile, verified, expires_at FROM reg_otps WHERE login_id = ?", (login_id,)
            ).fetchone()
        if not otp_row or otp_row[1] != 1 or otp_row[0] != mobile[-10:] or now_ts > otp_row[2]:
            return jsonify({"error": "Verify your mobile number with Telegram OTP first."}), 400
    if len(pin) < 4:
        return jsonify({"error": "Password must be at least 4 characters."}), 400
    if role == "admin":
        role = "supervisor"

    data, _, _ = get_or_init_state()
    if any(str(u.get("loginId", "")).strip().lower() == login_id for u in data.get("users", [])):
        return jsonify({"error": f"User ID '{login_id}' is already taken."}), 409

    new_user = {
        "id": f"id_{int(time.time()*1000)}_{secrets.token_hex(2)}",
        "loginId": login_id,
        "name": name,
        "mobile": mobile,
        "telegramChatId": tg_id,
        "role": role,
        "shop": shop,
        "department": department,
        "line": line,
        "shift": "AB",
        "responsibility": f"Self-Registered ({role})",
        "blocked": False,
        "pending": True,
    }
    _set_user_pin(new_user, pin)
    data.setdefault("users", []).append(new_user)

    now_str = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p")
    data.setdefault("audit", []).insert(0, {
        "id": f"aud_{int(time.time()*1000)}",
        "at": now_str,
        "by": f"{name} ({role})",
        "action": "Self-Registered",
        "shop": "Members",
        "ref": login_id,
        "detail": f"{name} · Mob {mobile} (Pending Approval)",
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_{int(time.time()*1000)}",
        "type": "member_reg",
        "title": "Approve Member Registration",
        "detail": f"{name} ({role.upper()}) · ID: {login_id} · Mob: {mobile}",
        "roles": ["admin", "manager"],
        "by": name,
        "byId": new_user["id"],
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)
    with get_conn() as conn:
        conn.execute("DELETE FROM reg_otps WHERE login_id = ?", (login_id,))
        conn.commit()
    return jsonify({"ok": True, "loginId": login_id})


@app.route("/api/auth/change-password", methods=["POST"])
def api_auth_change_password():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401

    body = request.get_json(silent=True) or {}
    target_id = str(body.get("targetUserId", "")).strip() or actor.get("id")
    old_pin = str(body.get("oldPin", "")).strip()
    new_pin = str(body.get("newPin", "")).strip()
    if len(new_pin) < 4:
        return jsonify({"error": "New password must be at least 4 characters."}), 400

    is_self = (target_id == actor.get("id"))
    target = next((u for u in data.get("users", []) if u.get("id") == target_id), None)
    if not target:
        return jsonify({"error": "Member not found."}), 404
    if not is_self:
        can_reset_other = (actor.get("role") == "admin") or (
            _user_has_perm(data, actor, "modifyMembers") and target.get("role") != "admin"
        )
        if not can_reset_other:
            return jsonify({"error": "Permission denied to reset this member's password."}), 403

    if is_self and not _verify_user_pin(target, old_pin):
        return jsonify({"error": "Current password is incorrect."}), 400

    _set_user_pin(target, new_pin)
    if is_self:
        session["sv"] = int(target.get("sessionVer", 1) or 1)
    data.setdefault("audit", []).insert(0, {
        "id": f"pwd_{int(time.time()*1000)}",
        "at": now_ist().strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Password Changed" if is_self else "Admin Reset Password",
        "shop": "Account",
        "ref": target.get("name"),
        "detail": "Password updated securely",
    })
    data["audit"] = data["audit"][:350]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "v": new_v})


@app.route("/api/auth/set-line", methods=["POST"])
def api_auth_set_line():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401
    body = request.get_json(silent=True) or {}
    chosen = str(body.get("line", "")).strip().lower()
    if chosen not in ("body", "door", "both"):
        return jsonify({"error": "Select Body Line, Door Line, or Both Lines."}), 400
    cur_line = str(actor.get("line", "") or "").strip().lower()
    if actor.get("role") not in ("admin", "manager") and cur_line in ("body", "door", "both"):
        return jsonify({"error": "Working line is already saved in your profile. Contact Admin/Manager to change it."}), 403

    actor["line"] = chosen
    line_txt = "Body Line" if chosen == "body" else ("Door Line" if chosen == "door" else "Both Lines")
    shop_txt = str(actor.get("shop", "all") or "all").upper()
    now_str = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p")
    data.setdefault("audit", []).insert(0, {
        "id": f"ln_{int(time.time()*1000)}",
        "at": now_str,
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Working Line Selected",
        "shop": shop_txt,
        "ref": actor.get("loginId", ""),
        "detail": line_txt,
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_ln_{int(time.time()*1000)}",
        "type": "member",
        "title": "Working Line Selected",
        "detail": f"{actor.get('name')} · Shop: {shop_txt} · {line_txt}",
        "roles": None,
        "by": actor.get("name", "Member"),
        "byId": actor.get("id", ""),
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "user": _sanitize_user(actor), "v": new_v})


@app.route("/api/members/<member_id>", methods=["PUT", "POST"])
def api_update_member(member_id):
    """Atomic, RBAC-protected endpoint to modify an existing member's details, role, or department."""
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required. Please sign in again."}), 401
    if actor.get("role") != "admin" and not _user_has_perm(data, actor, "modifyMembers"):
        return jsonify({"error": "Permission denied. Only Admin or authorized roles can modify members."}), 403

    target = next((u for u in (data.get("users") or []) if isinstance(u, dict) and u.get("id") == member_id), None)
    if not target:
        return jsonify({"error": "Member not found."}), 404
    if actor.get("role") != "admin" and target.get("role") == "admin":
        return jsonify({"error": "Only Admin can modify an Admin account."}), 403

    body = request.get_json(silent=True) or {}
    nm = str(body.get("name", target.get("name", ""))).strip()[:100]
    lid = re.sub(r"\s+", "", str(body.get("loginId", target.get("loginId", ""))).strip().lower())[:50]
    mob = clean_phone(body.get("mobile", target.get("mobile", "")))
    new_pin = str(body.get("pin", "") or "").strip()
    new_role = str(body.get("role", target.get("role", "supervisor"))).strip().lower()
    new_blocked = bool(body.get("blocked", target.get("blocked", False)))
    new_dept = str(body.get("department", target.get("department", "")) or "").strip()[:80]
    new_shop = str(body.get("shop", target.get("shop", "all")) or "all").strip()[:40]
    new_line = str(body.get("line", target.get("line", "")) or "").strip().lower()
    new_tg = str(body.get("telegramChatId", target.get("telegramChatId", "")) or "").strip()[:40]
    new_desig = str(body.get("designation", target.get("designation", "")) or "").strip()[:80]
    new_resp = str(body.get("responsibility", target.get("responsibility", "")) or "").strip()[:140]

    if not nm or not lid:
        return jsonify({"error": "Full Name and Login User ID are required."}), 400
    if new_pin and len(new_pin) < 4:
        return jsonify({"error": "New Password must be at least 4 characters."}), 400
    if any(
        isinstance(x, dict) and x.get("id") != member_id and str(x.get("loginId", "")).strip().lower() == lid
        for x in (data.get("users") or [])
    ):
        return jsonify({"error": f"User ID '{lid}' is already taken."}), 409

    is_self = (target.get("id") == actor.get("id"))
    if is_self:
        new_role = str(target.get("role", "admin")).strip().lower()
        new_blocked = False
    else:
        if actor.get("role") != "admin" and new_role == "admin":
            return jsonify({"error": "Only Admin can assign the Admin role."}), 403
        valid_role_keys = {str(r.get("key", "")).strip().lower() for r in (data.get("roles") or DEFAULT_ROLES) if isinstance(r, dict)}
        if new_role not in valid_role_keys:
            return jsonify({"error": f"Invalid role '{new_role}'."}), 400

    if new_line not in ("body", "door", "both"):
        new_line = ""

    target["name"] = nm
    target["loginId"] = lid
    target["mobile"] = mob
    if new_pin:
        _set_user_pin(target, new_pin)
        if is_self:
            session["sv"] = int(target.get("sessionVer", 1) or 1)
    target["role"] = new_role
    target["blocked"] = new_blocked
    target["department"] = new_dept
    target["shop"] = new_shop
    target["line"] = new_line
    target["telegramChatId"] = new_tg
    target["designation"] = new_desig
    target["responsibility"] = new_resp

    now_dt = now_ist()
    dept_lbl = _staff_department_label(target)
    data.setdefault("audit", []).insert(0, {
        "id": f"mb_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Member Modified",
        "shop": dept_lbl,
        "ref": lid,
        "detail": f"{nm} ({new_role.upper()}) · {dept_lbl}{' · Blocked' if new_blocked else ''}",
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_mb_{int(time.time()*1000)}",
        "type": "member",
        "title": "Member Updated",
        "detail": f"{nm} ({new_role.upper()}) · {dept_lbl}",
        "roles": None,
        "by": actor.get("name", "Admin"),
        "byId": actor.get("id", ""),
        "at": now_dt.strftime("%I:%M %p"),
        "date": now_dt.strftime("%Y-%m-%d"),
        "readBy": [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "user": _sanitize_user(target), "v": new_v})


# ---------------- DATA & ATOMIC SUBMISSION ENDPOINTS ----------------

@app.route("/api/data", methods=["GET"])
def api_data():
    client_v = request.args.get("v", -1, type=int)
    data, current_v, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        # Unauthenticated clients only receive non-sensitive role list for registration dropdown
        public_doc = {
            "roles": data.get("roles", DEFAULT_ROLES),
            "users": [],
            "lots": [],
            "targets": [],
            "submissions": [],
            "extraProductions": [],
            "bufferStock": {},
            "notifications": [],
            "loginLogs": [],
            "telegram": {"configured": False, "defaultChatId": ""},
        }
        return jsonify({"v": 0, "authenticated": False, "docs": {"ppc/state": public_doc}})
    if client_v == current_v:
        return jsonify({"v": current_v, "authenticated": True})
    return jsonify({"v": current_v, "authenticated": True, "docs": {"ppc/state": _sanitize_state(data, actor=actor)}})


@app.route("/api/doc", methods=["PUT"])
def api_doc():
    path = request.args.get("path", "ppc/state").strip()
    if path not in ALLOWED_PATHS:
        return jsonify({"error": "Invalid document path"}), 400
    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return jsonify({"error": "Invalid JSON payload"}), 400

    existing, current_v, _ = get_or_init_state()
    actor = _get_current_user(existing)
    if not actor:
        return jsonify({"error": "Authentication required. Please sign in again."}), 401

    base_v = request.args.get("base_v", type=int)
    force_replace = request.args.get("force", "0") == "1"

    payload = _preserve_secrets_on_put(existing, payload, actor)

    # Conflict-free merge: if another device saved newer records, keep both!
    if base_v is not None and base_v < current_v and not force_replace:
        _merge_concurrent_lists(
            existing,
            payload,
            ["submissions", "extraProductions", "lots", "targets", "notifications", "loginLogs", "audit"],
        )

    new_ver, updated_at = save_doc("ppc/state", payload)
    return jsonify({"v": new_ver, "updated_at": updated_at, "ok": True})


@app.route("/api/submissions", methods=["POST"])
def api_create_submission():
    """Conflict-free atomic endpoint for shop report submissions (also used by offline queue)."""
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401
    if not _user_has_perm(data, actor, "submitReports"):
        return jsonify({"error": "Your role does not have permission to submit shop reports."}), 403

    body = request.get_json(silent=True) or {}
    sub = body.get("submission")
    if not isinstance(sub, dict) or not sub.get("id") or not sub.get("shop") or not sub.get("model"):
        return jsonify({"error": "Invalid submission payload."}), 400
    actor_role = str(actor.get("role", "")).lower()
    actor_shop = str(actor.get("shop", "all") or "all").lower()
    if actor_role not in ("admin", "incharge") and actor_shop != "all" and actor_shop != str(sub.get("shop", "")).lower():
        return jsonify({"error": "You can only submit reports for your assigned shop."}), 403
    actor_line = str(actor.get("line", "") or "").strip().lower()
    sub_b = _ai_whole(sub.get("bodyQty"))
    sub_d = _ai_whole(sub.get("doorQty"))
    if actor_role not in ("admin", "incharge"):
        if actor_role == "supervisor" and actor_line not in ("body", "door", "both"):
            return jsonify({"error": "Please select your working line first before submitting reports."}), 403
        if actor_line == "body" and sub_d > 0:
            return jsonify({"error": "Your profile is assigned to Body Line only. Door Qty must be 0."}), 403
        if actor_line == "door" and sub_b > 0:
            return jsonify({"error": "Your profile is assigned to Door Line only. Body Qty must be 0."}), 403

    subs = data.setdefault("submissions", [])
    # Deduplicate by id (safe for offline queue retries!)
    if not any(s.get("id") == sub.get("id") for s in subs if isinstance(s, dict)):
        sub["submittedBy"] = actor.get("name", sub.get("submittedBy", ""))
        subs.insert(0, sub)

        audit_item = body.get("audit")
        if isinstance(audit_item, dict):
            data.setdefault("audit", []).insert(0, audit_item)
            data["audit"] = data["audit"][:350]

        notif_item = body.get("notification")
        if isinstance(notif_item, dict):
            data.setdefault("notifications", []).insert(0, notif_item)
            data["notifications"] = data["notifications"][:80]

        new_v, _ = save_doc("ppc/state", data)
        return jsonify({"ok": True, "v": new_v, "id": sub["id"]})
    return jsonify({"ok": True, "v": get_version("ppc/state"), "id": sub["id"], "duplicate": True})


@app.route("/api/submissions/<sub_id>/verify", methods=["POST"])
def api_verify_submission(sub_id):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401
    if not _user_has_perm(data, actor, "verifyReports"):
        return jsonify({"error": "Your role does not have permission to verify reports."}), 403

    target = next((s for s in data.get("submissions", []) if s.get("id") == sub_id), None)
    if not target:
        return jsonify({"error": "Submission not found."}), 404
    if target.get("verified"):
        return jsonify({"ok": True, "v": get_version("ppc/state")})

    now_str = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p")
    target["verified"] = True
    target["verifiedBy"] = actor.get("name", "")
    target["verifiedAt"] = now_str
    data.setdefault("audit", []).insert(0, {
        "id": f"ver_{int(time.time()*1000)}",
        "at": now_str,
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Verified",
        "shop": target.get("shopName", target.get("shop", "")),
        "ref": target.get("lotNo") if target.get("lotNo") not in ("", "—", None) else target.get("model", ""),
        "detail": f"B:{target.get('bodyQty',0)}/D:{target.get('doorQty',0)}",
    })
    data["audit"] = data["audit"][:350]
    v_ref = target.get("lotNo") if target.get("lotNo") not in ("", "—", None) else target.get("model", "")
    v_shop = target.get("shopName", target.get("shop", ""))
    v_detail = f"{v_shop} · {v_ref} (Shift {target.get('shift','')}) · B:{target.get('bodyQty',0)}/D:{target.get('doorQty',0)}"
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_ver_{int(time.time()*1000)}",
        "type": "verify",
        "title": "Report Verified",
        "detail": v_detail,
        "roles": None,
        "by": actor.get("name", "Manager"),
        "byId": actor.get("id", ""),
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "v": new_v})


# ---------------- OTP RESET ENDPOINTS ----------------

@app.route("/api/otp/request", methods=["POST"])
def api_otp_request():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()
    name = str(body.get("name", "")).strip().lower()
    mobile = clean_phone(body.get("mobile", ""))

    if not login_id or not name or len(mobile) < 10:
        return jsonify({"error": "Enter User ID, Full Name, and 10-digit Mobile No."}), 400

    ip = _client_ip()
    ok_o, wait_o = _rate_limit_check(f"otpreq:{ip}:{login_id}", max_attempts=3, window_sec=600, lock_sec=600)
    ok_oip, wait_oip = _rate_limit_check(f"otpreq_ip:{ip}", max_attempts=10, window_sec=600, lock_sec=600)
    if not ok_o or not ok_oip:
        wait_m = max(1, (max(wait_o, wait_oip) + 59) // 60)
        return jsonify({"error": f"Too many OTP requests. Wait {wait_m} minute(s) and try again."}), 429
    _rate_limit_hit(f"otpreq:{ip}:{login_id}", max_attempts=3, window_sec=600, lock_sec=600)
    _rate_limit_hit(f"otpreq_ip:{ip}", max_attempts=10, window_sec=600, lock_sec=600)

    data, _, _ = get_or_init_state()
    users = (data or {}).get("users", [])
    user = next((u for u in users if str(u.get("loginId", "")).strip().lower() == login_id), None)
    if not user:
        return jsonify({"error": "No member found with that User ID."}), 404

    saved_mobile = clean_phone(user.get("mobile", ""))
    if not saved_mobile:
        return jsonify({"error": "No mobile number saved on this account. Ask Admin to add it."}), 400

    if str(user.get("name", "")).strip().lower() != name or saved_mobile[-10:] != mobile[-10:]:
        return jsonify({"error": "Name or Mobile Number does not match our records."}), 400

    otp_code = str(secrets.randbelow(900000) + 100000)
    expires_at = int(time.time()) + OTP_TTL_SECONDS
    now_str = now_ist().strftime("%H:%M:%S")

    with get_conn() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO otps (login_id, name, mobile, code, expires_at, created_at) VALUES (?, ?, ?, ?, ?, ?)",
            (login_id, user.get("name", ""), saved_mobile[-10:], otp_code, expires_at, now_str),
        )
        conn.commit()

    # Auto-send OTP ONLY to the user's private Telegram chat (never to a group)
    tg_sent = False
    tg_err = ""
    token, _ = _get_telegram_config()
    target_chat = str(user.get("telegramChatId", "")).strip()
    if not _is_private_chat_id(target_chat):
        found_cid = get_tg_link(login_id) or (_lookup_private_chat_id(token, login_id) if token else "")
        if found_cid:
            target_chat = found_cid
            user["telegramChatId"] = found_cid
            save_tg_link(login_id, found_cid)
            save_doc("ppc/state", data)
    if token and _is_private_chat_id(target_chat):
        msg = (
            f"Triveni Almirah PPC — Private Password Reset OTP\n\n"
            f"Member: {user.get('name', '')} ({login_id})\n"
            f"OTP: {otp_code}\n"
            f"Valid for 10 minutes. Do not share this code."
        )
        _send_telegram_async(token, target_chat, msg)
        tg_sent = True
    elif not _is_private_chat_id(target_chat):
        tg_err = "Private Telegram chat not linked. Open @TriveniUnit5Bot and tap Start first."

    return jsonify({
        "ok": True,
        "expiresInSec": OTP_TTL_SECONDS,
        "telegramSent": tg_sent,
        "telegramError": tg_err
    })


@app.route("/api/otp/pending", methods=["GET"])
def api_otp_pending():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _user_has_perm(data, actor, "approveMembers"):
        return jsonify({"error": "Permission denied."}), 403
    now_ts = int(time.time())
    with get_conn() as conn:
        conn.execute("DELETE FROM otps WHERE expires_at <= ?", (now_ts,))
        rows = conn.execute(
            "SELECT login_id, name, mobile, code, expires_at, created_at FROM otps ORDER BY expires_at DESC"
        ).fetchall()
        conn.commit()
    items = [
        {
            "loginId": r[0],
            "name": r[1],
            "mobile": r[2],
            "code": r[3],
            "expiresInSec": max(0, r[4] - now_ts),
            "createdAt": r[5],
        }
        for r in rows
    ]
    return jsonify({"otps": items})


@app.route("/api/otp/verify", methods=["POST"])
def api_otp_verify():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()
    otp = str(body.get("otp", "")).strip()
    new_pin = str(body.get("newPin", "")).strip()

    if not login_id or len(otp) != 6 or len(new_pin) < 4:
        return jsonify({"error": "Enter User ID, 6-digit OTP, and 4+ char new password."}), 400

    now_ts = int(time.time())
    with get_conn() as conn:
        row = conn.execute(
            "SELECT code, expires_at, attempts FROM otps WHERE login_id = ?", (login_id,)
        ).fetchone()
        if not row:
            return jsonify({"error": "No active OTP found. Request a new OTP."}), 400
        if now_ts > row[1]:
            conn.execute("DELETE FROM otps WHERE login_id = ?", (login_id,))
            conn.commit()
            return jsonify({"error": "OTP expired. Please request a new OTP."}), 400
        if not hmac.compare_digest(str(row[0]), otp):
            tries = int(row[2] or 0) + 1
            if tries >= 5:
                conn.execute("DELETE FROM otps WHERE login_id = ?", (login_id,))
                conn.commit()
                return jsonify({"error": "Too many incorrect OTP attempts. Request a new OTP."}), 429
            conn.execute("UPDATE otps SET attempts = ? WHERE login_id = ?", (tries, login_id))
            conn.commit()
            return jsonify({"error": f"Incorrect OTP ({5 - tries} attempts left)."}), 400
        conn.execute("DELETE FROM otps WHERE login_id = ?", (login_id,))
        conn.commit()

    data, _, _ = get_or_init_state()
    updated = False
    for u in data["users"]:
        if str(u.get("loginId", "")).strip().lower() == login_id:
            _set_user_pin(u, new_pin)
            updated = True
            break

    if not updated:
        return jsonify({"error": "User not found."}), 404

    audit = data.get("audit", [])
    audit.insert(0, {
        "id": f"otp_{now_ts}",
        "at": now_ist().strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{login_id} (Telegram OTP)",
        "action": "Password Reset (OTP)",
        "shop": "Account",
        "ref": login_id,
        "detail": "Password reset via 6-digit Telegram OTP"
    })
    data["audit"] = audit[:350]
    save_doc("ppc/state", data)
    return jsonify({"ok": True})


# ---------------- TELEGRAM BOT & WEBHOOK ----------------

def _get_telegram_config():
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    default_chat = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    data, _, _ = get_doc("ppc/state")
    if isinstance(data, dict) and isinstance(data.get("telegram"), dict):
        tg = data["telegram"]
        if not token:
            token = str(tg.get("botToken", "")).strip()
        if not default_chat:
            default_chat = str(tg.get("defaultChatId", "")).strip()
    return token, default_chat


def _send_telegram_message(token, chat_id, text, timeout=6):
    url = f"https://api.telegram.org/bot{token}/sendMessage"
    data = {"chat_id": str(chat_id).strip(), "text": text}
    if _TG_SESSION is not None:
        try:
            resp = _TG_SESSION.post(url, json=data, timeout=timeout)
            try:
                body = resp.json()
            except Exception:
                body = {}
            if resp.ok and body.get("ok"):
                return True, None
            return False, body.get("description") or f"HTTP {resp.status_code}"
        except Exception as e:
            return False, str(e)
    payload = json.dumps(data).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = json.loads(resp.read().decode("utf-8"))
            if body.get("ok"):
                return True, None
            return False, body.get("description", "Telegram API error")
    except urllib.error.HTTPError as e:
        try:
            err_body = json.loads(e.read().decode("utf-8"))
            return False, err_body.get("description", f"HTTP {e.code}")
        except Exception:
            return False, f"HTTP {e.code}"
    except Exception as e:
        return False, str(e)


def _is_private_chat_id(chat_id):
    s = str(chat_id or "").strip()
    return bool(re.fullmatch(r"[1-9][0-9]{4,19}", s))


def _lookup_private_chat_id(token, login_id):
    if not token or not login_id:
        return ""
    lid = str(login_id).strip().lower()
    url = f"https://api.telegram.org/bot{token}/getUpdates?limit=50"
    try:
        if _TG_SESSION is not None:
            resp = _TG_SESSION.get(url, timeout=5)
            body = resp.json() if resp.ok else {}
        else:
            with urllib.request.urlopen(url, timeout=5) as resp:
                body = json.loads(resp.read().decode("utf-8"))
        if not body.get("ok"):
            return ""
        for upd in reversed(body.get("result", [])):
            msg = upd.get("message") or {}
            chat = msg.get("chat") or {}
            if chat.get("type") != "private":
                continue
            txt = str(msg.get("text", "")).strip().lower()
            if txt == f"/start {lid}" or txt == lid:
                cid = str(chat.get("id", "")).strip()
                if _is_private_chat_id(cid):
                    return cid
    except Exception:
        pass
    return ""


def _send_telegram_async(token, chat_id, text):
    def _worker():
        _send_telegram_message(token, chat_id, text, timeout=8)
    threading.Thread(target=_worker, daemon=True).start()


def _tg_group_icon(category):
    return {
        "app_update": "🚀",
        "report": "📝",
        "verify": "✅",
        "lot": "📋",
        "target": "🎯",
        "member": "👤",
        "member_reg": "👤",
        "update": "🔔",
    }.get(str(category or "update").lower(), "🔔")


def _format_group_msg(title, detail="", actor_name="", category="update"):
    icon = _tg_group_icon(category)
    now_lbl = now_ist().strftime("%d/%m/%Y, %I:%M %p IST")
    parts = [f"{icon} Triveni PPC — {str(title or 'Update').strip()}"]
    det = str(detail or "").strip()
    if det:
        parts.append(det)
    by = str(actor_name or "").strip()
    parts.append(f"By: {by} · {now_lbl}" if by else now_lbl)
    return "\n".join(parts)


def _notify_group_async(data, title, detail="", actor_name="", category="update", force=False):
    tg_cfg = data.get("telegram") if isinstance(data, dict) and isinstance(data.get("telegram"), dict) else {}
    if not force and tg_cfg.get("autoGroupUpdates", True) is False:
        return False, "Auto group updates disabled."
    token, default_chat = _get_telegram_config()
    if not token or not default_chat:
        return False, "Telegram bot token or group chat ID not configured."
    msg = _format_group_msg(title, detail, actor_name, category)
    _send_telegram_async(token, default_chat, msg)
    return True, None


TG_DEPLOY_META_PATH = "system/tg_auto"


def _claim_tg_auto_slot(deploy_id, on_startup=False):
    """Cross-worker atomic claim via SQLite BEGIN IMMEDIATE.
    Returns ('code_update' | 'reload' | None).
    - 'code_update': code files changed (or retry after failed push).
    - 'reload': server reloaded on PythonAnywhere with unchanged code (deduped across workers for 45s).
    """
    now_ts = time.time()
    now_str = now_ist().isoformat(timespec="seconds")
    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute("SELECT data, version FROM docs WHERE path = ?", (TG_DEPLOY_META_PATH,)).fetchone()
        meta = json.loads(row[0]) if row else {}
        ver = (row[1] + 1) if row else 1

        last_tg_deploy = str(meta.get("lastTgDeployId", "") or "")
        last_claim_ts = float(meta.get("lastClaimTs", 0) or 0)
        last_reload_ts = float(meta.get("lastReloadTs", 0) or 0)
        last_reload_claim_ts = float(meta.get("lastReloadClaimTs", 0) or 0)

        kind = None
        if last_tg_deploy != deploy_id:
            cooldown = 15.0 if on_startup else 60.0
            if (now_ts - last_claim_ts) >= cooldown:
                kind = "code_update"
                meta["lastClaimTs"] = now_ts
        elif on_startup:
            if (now_ts - last_reload_ts) >= 45.0 and (now_ts - last_reload_claim_ts) >= 45.0:
                kind = "reload"
                meta["lastReloadClaimTs"] = now_ts

        if kind:
            conn.execute(
                "INSERT OR REPLACE INTO docs (path, data, version, updated_at) VALUES (?, ?, ?, ?)",
                (TG_DEPLOY_META_PATH, json.dumps(meta, separators=(",", ":")), ver, now_str),
            )
        conn.commit()
    return kind


def _mark_tg_auto_sent(deploy_id, kind):
    now_ts = time.time()
    now_str = now_ist().isoformat(timespec="seconds")
    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute("SELECT data, version FROM docs WHERE path = ?", (TG_DEPLOY_META_PATH,)).fetchone()
        meta = json.loads(row[0]) if row else {}
        ver = (row[1] + 1) if row else 1
        meta["lastTgDeployId"] = deploy_id
        meta["lastTgSentAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
        meta["lastReloadTs"] = now_ts
        meta["lastKind"] = kind
        conn.execute(
            "INSERT OR REPLACE INTO docs (path, data, version, updated_at) VALUES (?, ?, ?, ?)",
            (TG_DEPLOY_META_PATH, json.dumps(meta, separators=(",", ":")), ver, now_str),
        )
        conn.commit()


def _ensure_app_update_announced(data, ver, upd, on_startup=False):
    global _last_tg_auto_attempt
    deploy_id = _get_deploy_id()
    with _app_update_lock:
        fresh, fresh_v, fresh_u = get_doc("ppc/state")
        if isinstance(fresh, dict):
            data, ver, upd = fresh, fresh_v, fresh_u
        changed = False

        if data.get("lastAnnouncedVersion") != deploy_id:
            data["lastAnnouncedVersion"] = deploy_id
            data["lastAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
            notif = {
                "id": f"appupd_{int(time.time()*1000)}",
                "type": "app_update",
                "title": APP_UPDATE_TITLE,
                "detail": f"v{APP_VERSION}\n{APP_UPDATE_NOTES}",
                "roles": None,
                "by": "System Update",
                "byId": "",
                "at": now_ist().strftime("%I:%M %p"),
                "date": now_ist().strftime("%Y-%m-%d"),
                "readBy": [],
            }
            notifs = data.get("notifications") if isinstance(data.get("notifications"), list) else []
            notifs.insert(0, notif)
            data["notifications"] = notifs[:80]
            changed = True

        tg_cfg = data.get("telegram") if isinstance(data.get("telegram"), dict) else {}
        if tg_cfg.get("autoGroupUpdates", True) is not False:
            token, default_chat = _get_telegram_config()
            if token and default_chat:
                kind = _claim_tg_auto_slot(deploy_id, on_startup=on_startup)
                if kind == "code_update":
                    _last_tg_auto_attempt = time.time()
                    msg = _format_group_msg(
                        APP_UPDATE_TITLE,
                        f"Version: {APP_VERSION}\n\n{APP_UPDATE_NOTES}",
                        "System Update",
                        "app_update",
                    )
                    ok, err = _send_telegram_message(token, default_chat, msg, timeout=8)
                    if ok:
                        _mark_tg_auto_sent(deploy_id, kind)
                        data["lastTgAnnouncedVersion"] = deploy_id
                        data["lastTgAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
                        changed = True
                        print(f"[AutoUpdate] Telegram group code-update push sent for {deploy_id}", flush=True)
                    else:
                        print(f"[AutoUpdate] Telegram group code-update push FAILED for {deploy_id}: {err}", flush=True)
                elif kind == "reload":
                    _last_tg_auto_attempt = time.time()
                    msg = _format_group_msg(
                        "App Reloaded & Live",
                        f"Web app refreshed and reloaded on server.\nVersion: {APP_VERSION}",
                        "Server Reload",
                        "app_update",
                    )
                    ok, err = _send_telegram_message(token, default_chat, msg, timeout=8)
                    if ok:
                        _mark_tg_auto_sent(deploy_id, kind)
                        data["lastTgAnnouncedVersion"] = deploy_id
                        data["lastTgAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
                        changed = True
                        print(f"[AutoUpdate] Telegram group reload push sent for {deploy_id}", flush=True)
                    else:
                        print(f"[AutoUpdate] Telegram group reload push FAILED for {deploy_id}: {err}", flush=True)
            else:
                if time.time() - _last_tg_auto_attempt >= 300:
                    _last_tg_auto_attempt = time.time()
                    print("[AutoUpdate] Skipped Telegram push: bot token or group chat ID missing", flush=True)

        if changed:
            ver, upd = save_doc("ppc/state", data)
    return data, ver, upd


def _maybe_auto_announce_update(on_startup=False):
    try:
        data, ver, upd = get_doc("ppc/state")
        if not isinstance(data, dict):
            return
        deploy_id = _get_deploy_id()
        if on_startup or data.get("lastAnnouncedVersion") != deploy_id or data.get("lastTgAnnouncedVersion") != deploy_id:
            _ensure_app_update_announced(data, ver, upd, on_startup=on_startup)
    except Exception as e:
        print(f"[AutoUpdate] Error: {e}", flush=True)


def _tg_check_rate_limit(user_id):
    now = time.time()
    key = str(user_id or "anon")
    with _tg_notify_lock:
        recent = [t for t in _tg_notify_reqs.get(key, []) if now - t < 60.0]
        if len(recent) >= 24:
            _tg_notify_reqs[key] = recent
            return False
        recent.append(now)
        _tg_notify_reqs[key] = recent
        return True


def _get_telegram_webhook_secret(data=None):
    env_sec = os.environ.get("TELEGRAM_WEBHOOK_SECRET", "").strip()
    if env_sec:
        return env_sec
    if data is None:
        data, _, _ = get_doc("ppc/state")
    if isinstance(data, dict) and isinstance(data.get("telegram"), dict):
        return str(data["telegram"].get("webhookSecret", "") or "").strip()
    return ""


@app.route("/api/telegram/webhook", methods=["POST"])
def api_telegram_webhook():
    """Instant Telegram Webhook: verified via secret token; never overwrites an already-linked user's chat ID."""
    data, _, _ = get_or_init_state()
    expected_secret = _get_telegram_webhook_secret(data)
    if expected_secret:
        got_secret = str(request.headers.get("X-Telegram-Bot-Api-Secret-Token", "") or "").strip()
        if not got_secret or not hmac.compare_digest(expected_secret, got_secret):
            return jsonify({"error": "Invalid webhook secret."}), 403

    upd = request.get_json(silent=True) or {}
    msg = upd.get("message") or {}
    chat = msg.get("chat") or {}
    if chat.get("type") != "private":
        return jsonify({"ok": True})
    cid = str(chat.get("id", "")).strip()
    txt = str(msg.get("text", "")).strip()
    if not _is_private_chat_id(cid) or not txt:
        return jsonify({"ok": True})

    token, _ = _get_telegram_config()
    low = txt.lower().strip()
    lid = ""
    if low.startswith("/start "):
        lid = low.split(" ", 1)[1].strip()
    elif not low.startswith("/"):
        lid = low

    if lid:
        matched_user = next(
            (u for u in data.get("users", []) if str(u.get("loginId", "")).strip().lower() == lid),
            None,
        )
        if matched_user:
            existing_cid = str(matched_user.get("telegramChatId", "") or "").strip()
            if _is_private_chat_id(existing_cid) and existing_cid != cid:
                if token:
                    _send_telegram_async(
                        token,
                        cid,
                        f"Account '{lid}' is already linked to another Telegram chat. Contact Admin to update it.",
                    )
                return jsonify({"ok": True, "linked": False})
            matched_user["telegramChatId"] = cid
            save_tg_link(lid, cid)
            save_doc("ppc/state", data)
            if token:
                _send_telegram_async(
                    token,
                    cid,
                    f"✅ Linked! Hello {matched_user.get('name', lid)}, you will receive approvals & OTPs here.",
                )
            return jsonify({"ok": True, "linked": lid})

        save_tg_link(lid, cid)
        if token:
            _send_telegram_async(
                token,
                cid,
                f"✅ Chat linked for User ID '{lid}'. Now submit your registration in the app to receive your approval message here.",
            )
        return jsonify({"ok": True, "linked": lid})

    if token and low == "/start":
        _send_telegram_async(
            token,
            cid,
            "Welcome to Triveni Almirah PPC Bot! Reply with your exact App User ID (e.g. rahul01) to link your private chat for approvals & OTPs.",
        )
    return jsonify({"ok": True})


@app.route("/api/telegram/set-webhook", methods=["POST"])
def api_telegram_set_webhook():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can configure Telegram Webhook."}), 403
    body = request.get_json(silent=True) or {}
    token = str(body.get("botToken", "")).strip()
    if not token:
        token, _ = _get_telegram_config()
    if not token:
        return jsonify({"error": "Save Bot Token first."}), 400
    tg_cfg = data.setdefault("telegram", {})
    wh_secret = str(tg_cfg.get("webhookSecret", "") or "").strip() or os.environ.get("TELEGRAM_WEBHOOK_SECRET", "").strip()
    if not wh_secret:
        wh_secret = secrets.token_hex(24)
        tg_cfg["webhookSecret"] = wh_secret
        save_doc("ppc/state", data)
    host = request.host_url.rstrip("/")
    if host.startswith("http://"):
        host = "https://" + host[len("http://"):]
    webhook_url = f"{host}/api/telegram/webhook"
    url = f"https://api.telegram.org/bot{token}/setWebhook"
    wh_payload = {"url": webhook_url, "secret_token": wh_secret}
    try:
        if _TG_SESSION is not None:
            resp = _TG_SESSION.post(url, json=wh_payload, timeout=8)
            res = resp.json() if resp.ok else {"ok": False, "description": f"HTTP {resp.status_code}"}
        else:
            req = urllib.request.Request(
                url,
                data=json.dumps(wh_payload).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=8) as r:
                res = json.loads(r.read().decode("utf-8"))
        if res.get("ok"):
            return jsonify({"ok": True, "webhookUrl": webhook_url, "secretProtected": True})
        return jsonify({"error": res.get("description", "Failed to set webhook.")}), 502
    except Exception as e:
        return jsonify({"error": str(e)}), 502


@app.route("/api/telegram/send", methods=["POST"])
def api_telegram_send():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _user_has_perm(data, actor, "approveMembers"):
        return jsonify({"error": "Permission denied."}), 403

    body = request.get_json(silent=True) or {}
    text = str(body.get("text", "")).strip()
    private_only = bool(body.get("privateOnly", False))
    login_id = str(body.get("loginId", "")).strip().lower()
    if not text:
        return jsonify({"error": "Message text is required."}), 400
    token, default_chat = _get_telegram_config()
    if not token:
        return jsonify({"error": "Telegram Bot Token not configured in Admin Control."}), 400
    chat_id = str(body.get("chatId", "")).strip()
    if private_only:
        if not _is_private_chat_id(chat_id) and login_id:
            found_cid = get_tg_link(login_id) or _lookup_private_chat_id(token, login_id)
            if found_cid:
                chat_id = found_cid
                save_tg_link(login_id, found_cid)
                for u in data.get("users", []):
                    if str(u.get("loginId", "")).strip().lower() == login_id:
                        u["telegramChatId"] = found_cid
                        save_doc("ppc/state", data)
                        break
        if not _is_private_chat_id(chat_id):
            return jsonify({"error": "Member has not linked their private Telegram chat yet. Ask them to open @TriveniUnit5Bot and tap Start."}), 400
    else:
        chat_id = chat_id or default_chat
        if not chat_id:
            return jsonify({"error": "No Telegram Chat ID provided."}), 400
    _send_telegram_async(token, chat_id, text)
    return jsonify({"ok": True, "queued": True, "chatId": chat_id})


@app.route("/api/telegram/test", methods=["POST"])
def api_telegram_test():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can test Telegram Bot."}), 403

    body = request.get_json(silent=True) or {}
    token = str(body.get("botToken", "")).strip()
    chat_id = str(body.get("chatId", "")).strip()
    if not token or not chat_id:
        cfg_token, cfg_chat = _get_telegram_config()
        token = token or cfg_token
        chat_id = chat_id or cfg_chat
    if not token or not chat_id:
        return jsonify({"error": "Enter both Bot Token and Chat ID to test."}), 400
    ok, err = _send_telegram_message(
        token,
        chat_id,
        "Triveni Almirah PPC — Telegram Bot is connected and working!"
    )
    if not ok:
        return jsonify({"error": err or "Telegram test failed."}), 502
    return jsonify({"ok": True})


@app.route("/api/telegram/notify-group", methods=["POST"])
def api_telegram_notify_group():
    # Automatic Telegram Group pushes are restricted strictly to code changes and PythonAnywhere reloads.
    return jsonify({
        "ok": True,
        "sent": False,
        "reason": "In-app permission, setting, and report changes do not auto-push to the Telegram Group."
    })


@app.route("/api/telegram/broadcast", methods=["POST"])
def api_telegram_broadcast():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can broadcast app updates."}), 403
    body = request.get_json(silent=True) or {}
    title = str(body.get("title", "")).strip()[:120] or APP_UPDATE_TITLE
    detail = str(body.get("detail", "")).strip()[:900] or f"v{APP_VERSION}\n{APP_UPDATE_NOTES}"
    mark_ver = bool(body.get("markCurrentVersion", False))
    by_name = actor.get("name", "Admin")

    notifs = data.get("notifications") if isinstance(data.get("notifications"), list) else []
    notifs.insert(0, {
        "id": f"bcast_{int(time.time()*1000)}",
        "type": "app_update",
        "title": title,
        "detail": detail,
        "roles": None,
        "by": by_name,
        "byId": "",
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [],
    })
    data["notifications"] = notifs[:80]
    deploy_id = _get_deploy_id()
    if mark_ver:
        data["lastAnnouncedVersion"] = deploy_id
        data["lastAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")

    token, default_chat = _get_telegram_config()
    tg_sent = False
    tg_err = ""
    if token and default_chat:
        msg = _format_group_msg(title, detail, by_name, "app_update")
        tg_sent, err = _send_telegram_message(token, default_chat, msg, timeout=8)
        if tg_sent and mark_ver:
            _mark_tg_auto_sent(deploy_id, "manual_broadcast")
            data["lastTgAnnouncedVersion"] = deploy_id
            data["lastTgAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
        elif not tg_sent:
            tg_err = err or "Telegram send failed."
    else:
        tg_err = "Bot Token or Plant Group Chat ID is not configured."

    new_v, _ = save_doc("ppc/state", data)

    return jsonify({"ok": True, "v": new_v, "telegramSent": tg_sent, "telegramError": tg_err})



def is_module_enabled(module_key):
    key = str(module_key or "").strip()
    if not key:
        return False
    with get_conn() as conn:
        row = conn.execute(
            "SELECT is_enabled FROM module_settings WHERE module_key = ?", (key,)
        ).fetchone()
    return bool(row and int(row[0]) == 1)


def require_module(module_key):
    """Reusable Flask route guard: blocks access with HTTP 403 when Admin disables a module."""
    def decorator(fn):
        @wraps(fn)
        def wrapper(*args, **kwargs):
            if not is_module_enabled(module_key):
                return jsonify({"error": "Module disabled by Admin"}), 403
            return fn(*args, **kwargs)
        return wrapper
    return decorator


# === VANI HYBRID AI (GOOGLE AI STUDIO / GEMINI FREE TIER: AUDIO STT + CHAT + FEEDBACK) ===
def _get_gemini_api_key(data=None):
    env_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if env_key:
        return env_key, "env"
    if data is None:
        data, _, _ = get_doc("ppc/state")
    if isinstance(data, dict) and isinstance(data.get("ai"), dict):
        saved = str(data["ai"].get("geminiApiKey", "")).strip()
        if saved:
            return saved, "admin"
    return "", ""


def _ai_check_rate_limit(user_id):
    now = time.time()
    key = str(user_id or "anon")
    with _ai_rate_lock:
        recent = [t for t in _ai_user_reqs.get(key, []) if now - t < 60.0]
        if len(recent) >= AI_RATE_LIMIT_PER_MIN:
            _ai_user_reqs[key] = recent
            return False
        recent.append(now)
        _ai_user_reqs[key] = recent
        return True


def _ai_whole(v):
    try:
        n = float(v)
        if n != n:
            return 0
        return max(0, int(round(n)))
    except Exception:
        return 0


def _ai_norm_model(m):
    return str(m or "").strip().upper()


def _ai_tab_allowed(data, actor, tab_key):
    if not tab_key or tab_key not in AI_VALID_TABS:
        return None
    mod_k = AI_TAB_MODULE_MAP.get(tab_key)
    if mod_k and not is_module_enabled(mod_k):
        return "home"
    if tab_key == "admin" and actor.get("role") != "admin":
        return "home"
    if tab_key == "members" and not (
        _user_has_perm(data, actor, "viewMembers")
        or _user_has_perm(data, actor, "approveMembers")
        or _user_has_perm(data, actor, "modifyMembers")
    ):
        return "home"
    if tab_key == "reports" and not _user_has_perm(data, actor, "viewReports"):
        return "home"
    return tab_key


def _build_ai_plant_context(data, actor):
    """Build a compact, module-aware, role-gated, PII-free Inside-Plant Operations snapshot for Vani."""
    now_dt = now_ist()
    today = now_dt.strftime("%Y-%m-%d")
    features = data.get("features") if isinstance(data.get("features"), dict) else {}
    must_ver = bool(features.get("requireVerifiedForDownstream", False))
    use_buf = bool(features.get("enableBufferOpeningStock", True))

    flags, _ = get_active_modules_map()
    enabled_mods = [k for k, v in flags.items() if v]
    disabled_mods = [k for k, v in flags.items() if not v]

    actor_role = str(actor.get("role") or "supervisor").strip().lower()
    actor_uid = str(actor.get("id") or "").strip()
    actor_name = str(actor.get("name") or "Staff").strip()
    actor_dept = _staff_department_label(actor)
    is_mgr_or_admin = _is_admin_or_manager_role(data, actor)
    can_view_all_att = _can_view_all_attendance(data, actor)

    # ---- 1. PRODUCTION (ALWAYS ACTIVE) ----
    lots = [l for l in (data.get("lots") or []) if isinstance(l, dict) and not l.get("archived")]
    subs = [s for s in (data.get("submissions") or []) if isinstance(s, dict) and not s.get("reverted")]
    targets = [t for t in (data.get("targets") or []) if isinstance(t, dict)]
    buf_map = data.get("bufferStock") if isinstance(data.get("bufferStock"), dict) else {}

    def shop_lot_tot(shop_k, lot_id, only_ver=False):
        b = d = 0
        for s in subs:
            if s.get("shop") != shop_k or s.get("lotId") != lot_id:
                continue
            if only_ver and not s.get("verified"):
                continue
            b += _ai_whole(s.get("bodyQty"))
            d += _ai_whole(s.get("doorQty"))
        return b, d

    def shop_model_tot(shop_k, model_n=None, only_ver=False):
        b = d = 0
        for s in subs:
            if s.get("shop") != shop_k:
                continue
            if only_ver and not s.get("verified"):
                continue
            if model_n and _ai_norm_model(s.get("model")) != model_n:
                continue
            b += _ai_whole(s.get("bodyQty"))
            d += _ai_whole(s.get("doorQty"))
        return b, d

    def downstream_avail(shop_k, model_n=None):
        prev_k = "mc" if shop_k == "fab" else ("fab" if shop_k == "nc" else "nc")
        up_b, up_d = shop_model_tot(prev_k, model_n, must_ver)
        bf_b = bf_d = 0
        if use_buf:
            lot_by_id = {l.get("id"): l for l in (data.get("lots") or []) if isinstance(l, dict)}
            for k, v in buf_map.items():
                if not isinstance(v, dict):
                    continue
                if shop_k == "fab" and k.startswith("fab_lot__"):
                    lid = k[len("fab_lot__"):]
                    lo = lot_by_id.get(lid)
                    if not model_n or (lo and _ai_norm_model(lo.get("model")) == model_n):
                        bf_b += _ai_whole(v.get("bodyQty"))
                        bf_d += _ai_whole(v.get("doorQty"))
                elif "__" in k and not k.startswith("fab_lot__"):
                    sk, mk = k.split("__", 1)
                    if sk == shop_k and (not model_n or _ai_norm_model(mk) == model_n):
                        bf_b += _ai_whole(v.get("bodyQty"))
                        bf_d += _ai_whole(v.get("doorQty"))
        own_b, own_d = shop_model_tot(shop_k, model_n, False)
        open_b, open_d = up_b + bf_b, up_d + bf_d
        return {
            "doneBody": own_b, "doneDoor": own_d,
            "availBody": max(0, open_b - own_b),
            "availDoor": max(0, open_d - own_d),
        }

    mc_tot_b = mc_tot_d = mc_done_b = mc_done_d = mc_rem_b = mc_rem_d = 0
    active_lots_cnt = 0
    for l in lots:
        lb = _ai_whole(l.get("bodyQty"))
        ld = _ai_whole(l.get("doorQty"))
        mcb, mcd = shop_lot_tot("mc", l.get("id"), False)
        fbb, fbd = shop_lot_tot("fab", l.get("id"), False)
        if (lb > 0 or ld > 0) and mcb >= lb and mcd >= ld and fbb >= lb and fbd >= ld:
            continue
        active_lots_cnt += 1
        mc_tot_b += lb
        mc_tot_d += ld
        mc_done_b += mcb
        mc_done_d += mcd
        mc_rem_b += max(0, lb - mcb)
        mc_rem_d += max(0, ld - mcd)

    fab_all = downstream_avail("fab")
    nc_all = downstream_avail("nc")
    fit_all = downstream_avail("fit")

    target_b = sum(_ai_whole(t.get("bodyQty")) for t in targets) or mc_tot_b
    target_d = sum(_ai_whole(t.get("doorQty")) for t in targets) or mc_tot_d
    ach_pct = min(100, int(round((fit_all["doneBody"] / target_b) * 100))) if target_b > 0 else 0

    today_out = {k: {"shiftA_B": 0, "shiftA_D": 0, "shiftB_B": 0, "shiftB_D": 0} for k in ("mc", "fab", "nc", "fit")}
    for s in subs:
        if s.get("date") == today and s.get("shop") in today_out:
            sh = "shiftB" if s.get("shift") == "B" else "shiftA"
            today_out[s["shop"]][f"{sh}_B"] += _ai_whole(s.get("bodyQty"))
            today_out[s["shop"]][f"{sh}_D"] += _ai_whole(s.get("doorQty"))

    bottlenecks = []
    for label, stats in [("Fabrication", fab_all), ("Powder Coating", nc_all), ("Fitting Shop", fit_all)]:
        if stats["availBody"] >= 100 or stats["availDoor"] >= 100:
            bottlenecks.append(f"{label} (B:{stats['availBody']}/D:{stats['availDoor']})")

    ctx = {
        "todayIst": today,
        "nowIst": now_dt.strftime("%I:%M %p IST"),
        "user": {
            "name": actor_name,
            "role": actor_role,
            "department": actor_dept,
            "isAdminOrManager": is_mgr_or_admin,
            "canViewAllAttendance": can_view_all_att,
        },
        "enabledModules": enabled_mods,
        "disabledModules": disabled_mods,
        "production": {
            "activeLots": active_lots_cnt,
            "targetBody": target_b,
            "targetDoor": target_d,
            "achievedBody": fit_all["doneBody"],
            "achievedDoor": fit_all["doneDoor"],
            "achievedPct": ach_pct,
            "todayOutputByShop": today_out,
            "shopBalances": {
                "machineShopRem": f"B{mc_rem_b}/D{mc_rem_d}",
                "fabricationAvail": f"B{fab_all['availBody']}/D{fab_all['availDoor']}",
                "powderCoatingAvail": f"B{nc_all['availBody']}/D{nc_all['availDoor']}",
                "fittingAvail": f"B{fit_all['availBody']}/D{fit_all['availDoor']}",
            },
            "bottlenecks": bottlenecks,
        },
    }

    if is_mgr_or_admin or _user_has_perm(data, actor, "verifyReports"):
        ctx["production"]["pendingVerifications"] = sum(1 for s in subs if not s.get("verified"))

    # ---- 2. PLANT COMPLAINTS (ONLY IF ENABLED) ----
    if flags.get("plant_complaints"):
        try:
            with get_conn() as conn:
                c_rows = conn.execute(
                    """
                    SELECT id, machine_or_station, department, category, priority, status, assigned_to
                    FROM plant_complaints
                    WHERE status IN ('Open', 'In-Progress')
                    ORDER BY CASE priority WHEN 'Line-Stoppage' THEN 0 WHEN 'Urgent' THEN 1 ELSE 2 END, id DESC
                    LIMIT 12
                    """
                ).fetchall()
                tot_act = conn.execute(
                    "SELECT COUNT(*) FROM plant_complaints WHERE status IN ('Open', 'In-Progress')"
                ).fetchone()[0]
                tot_urg = conn.execute(
                    "SELECT COUNT(*) FROM plant_complaints WHERE status IN ('Open', 'In-Progress') AND priority = 'Urgent'"
                ).fetchone()[0]
                tot_stop = conn.execute(
                    "SELECT COUNT(*) FROM plant_complaints WHERE status IN ('Open', 'In-Progress') AND priority = 'Line-Stoppage'"
                ).fetchone()[0]
            ctx["complaints"] = {
                "activeCount": int(tot_act or 0),
                "urgentCount": int(tot_urg or 0),
                "lineStoppageCount": int(tot_stop or 0),
                "topOpen": [
                    {
                        "id": r[0], "machine": r[1], "department": r[2],
                        "category": r[3], "priority": r[4], "status": r[5],
                    }
                    for r in c_rows[:5]
                ],
            }
        except Exception:
            pass

    # ---- 3. STAFF ATTENDANCE (ONLY IF ENABLED; ROLE-GATED: ADMIN, MANAGER & INCHARGE) ----
    if flags.get("staff_attendance"):
        try:
            _, att_recs, att_sum, _, past_cutoff = _evaluate_daily_attendance(data, today)
            my_att = next((r for r in att_recs if r["user_id"] == actor_uid), None)
            if can_view_all_att:
                absent_list = [f"{r['staff_name']} ({r['department']})" for r in att_recs if r["status"] == "Absent"][:10]
                leave_list = [f"{r['staff_name']} ({r['department']})" for r in att_recs if r["status"] == "On Leave"][:10]
                not_in_list = [f"{r['staff_name']} ({r['department']})" for r in att_recs if r["status"] == "Not Checked In"][:8]
                ctx["staffAttendance"] = {
                    "scope": "plant_wide_staff",
                    "totalStaff": att_sum["totalStaff"],
                    "onDuty": att_sum["onDuty"],
                    "present": att_sum["present"],
                    "late": att_sum["late"],
                    "halfDay": att_sum["halfDay"],
                    "onLeave": att_sum["onLeave"],
                    "absent": att_sum["absent"],
                    "notCheckedIn": att_sum["notCheckedIn"],
                    "pastCutoff": past_cutoff,
                    "absentStaff": absent_list,
                    "onLeaveStaff": leave_list,
                    "notCheckedInStaff": not_in_list,
                }
            else:
                ctx["staffAttendance"] = {
                    "scope": "self_only",
                    "myStatus": my_att["status"] if my_att else "Not Checked In",
                    "myCheckIn": my_att["check_in_ist"] if my_att else "",
                    "myCheckOut": my_att["check_out_ist"] if my_att else "",
                }
        except Exception:
            pass

    # ---- 4. STAFF LEAVE (ONLY IF ENABLED; ROLE-GATED) ----
    if flags.get("staff_leave"):
        try:
            with get_conn() as conn:
                if is_mgr_or_admin:
                    p_rows = conn.execute(
                        """
                        SELECT id, staff_name, department, leave_type, from_date, to_date, total_days
                        FROM staff_leaves WHERE status = 'Pending'
                        ORDER BY id DESC LIMIT 8
                        """
                    ).fetchall()
                    p_cnt = conn.execute("SELECT COUNT(*) FROM staff_leaves WHERE status = 'Pending'").fetchone()[0]
                    ctx["staffLeave"] = {
                        "scope": "approval_queue",
                        "pendingCount": int(p_cnt or 0),
                        "pendingList": [
                            {
                                "id": r[0], "staff": r[1], "department": r[2],
                                "type": r[3], "from": r[4], "to": r[5], "days": r[6],
                            }
                            for r in p_rows[:5]
                        ],
                    }
                else:
                    m_rows = conn.execute(
                        """
                        SELECT id, leave_type, from_date, to_date, total_days, status, reviewed_by
                        FROM staff_leaves WHERE staff_id = ?
                        ORDER BY id DESC LIMIT 4
                        """,
                        (actor_uid,),
                    ).fetchall()
                    ctx["staffLeave"] = {
                        "scope": "self_only",
                        "myRecentLeaves": [
                            {
                                "id": r[0], "type": r[1], "from": r[2], "to": r[3],
                                "days": r[4], "status": r[5], "reviewedBy": r[6] or "",
                            }
                            for r in m_rows
                        ],
                    }
        except Exception:
            pass

    # ---- 5. STAFF BACKUP COVERAGE (ONLY IF ENABLED) ----
    if flags.get("staff_backup_coverage"):
        try:
            bk = _evaluate_backup_coverage(data, today)
            unattended = []
            for o in bk.get("ownerships", []):
                if o.get("needs_backup"):
                    if is_mgr_or_admin:
                        unattended.append(f"{o['shop_name']} ({o['line_name']}) — {o['primary_staff_name']} {o['primary_status']}")
                    else:
                        unattended.append(f"{o['shop_name']} ({o['line_name']})")
            ctx["backupCoverage"] = {
                "needsBackupCount": int(bk.get("needsBackupCount", 0)),
                "coveredCount": int(bk.get("coveredCount", 0)),
                "unattendedShops": unattended[:6],
            }
        except Exception:
            pass

    # ---- 6. QC & REWORK (ONLY IF ENABLED) ----
    if flags.get("qc_rework"):
        try:
            with get_conn() as conn:
                q_pend = conn.execute("SELECT COUNT(*) FROM qc_rework_logs WHERE status = 'Pending Rework'").fetchone()[0]
                q_rew = conn.execute("SELECT COUNT(*) FROM qc_rework_logs WHERE status = 'Reworked'").fetchone()[0]
                q_rows = conn.execute(
                    """
                    SELECT model_or_batch, defect_type, department, qty, status
                    FROM qc_rework_logs WHERE status != 'Cleared'
                    ORDER BY id DESC LIMIT 4
                    """
                ).fetchall()
            ctx["qcRework"] = {
                "pendingReworkCount": int(q_pend or 0),
                "reworkedAwaitingClearance": int(q_rew or 0),
                "openTotal": int((q_pend or 0) + (q_rew or 0)),
                "recentOpen": [
                    {"model": r[0], "defect": r[1], "department": r[2], "qty": r[3], "status": r[4]}
                    for r in q_rows
                ],
            }
        except Exception:
            pass

    # ---- 7. MACHINE DOWNTIME (ONLY IF ENABLED) ----
    if flags.get("machine_downtime"):
        try:
            now_ts = int(now_dt.timestamp())
            with get_conn() as conn:
                d_rows = conn.execute(
                    """
                    SELECT machine_id, department, start_ts, total_minutes, status, work_date
                    FROM machine_downtime_logs
                    WHERE status = 'Open' OR work_date = ?
                    ORDER BY CASE status WHEN 'Open' THEN 0 ELSE 1 END, id DESC
                    LIMIT 25
                    """,
                    (today,),
                ).fetchall()
            open_machines = []
            today_mins = 0
            for r in d_rows:
                mins = int(r[3] or 0)
                if r[4] == "Open":
                    mins = max(1, int(round(max(0, now_ts - int(r[2] or now_ts)) / 60.0)))
                    open_machines.append({"machine": r[0], "department": r[1], "openMinutes": mins})
                if r[5] == today or r[4] == "Open":
                    today_mins += mins
            ctx["machineDowntime"] = {
                "openCount": len(open_machines),
                "todayTotalMinutes": today_mins,
                "activeMachines": open_machines[:5],
            }
        except Exception:
            pass

    # ---- 8. WIP STAGE HANDOVER (ONLY IF ENABLED) ----
    if flags.get("wip_stage_handover"):
        try:
            with get_conn() as conn:
                w_rows = conn.execute(
                    """
                    SELECT from_stage, to_stage, model_or_batch, sent_qty
                    FROM wip_handovers WHERE status = 'Pending'
                    ORDER BY id DESC LIMIT 6
                    """
                ).fetchall()
                w_cnt = conn.execute("SELECT COUNT(*) FROM wip_handovers WHERE status = 'Pending'").fetchone()[0]
                w_units = conn.execute("SELECT COALESCE(SUM(sent_qty), 0) FROM wip_handovers WHERE status = 'Pending'").fetchone()[0]
            ctx["wipHandover"] = {
                "pendingCount": int(w_cnt or 0),
                "pendingUnits": int(w_units or 0),
                "recentPending": [f"{r[0]}->{r[1]}: {r[2]} ({r[3]})" for r in w_rows[:4]],
            }
        except Exception:
            pass

    # ---- 9. SHIFT HANDOVER (ONLY IF ENABLED) ----
    if flags.get("shift_handover"):
        try:
            with get_conn() as conn:
                sh_cnt = conn.execute("SELECT COUNT(*) FROM shift_handovers WHERE work_date = ?", (today,)).fetchone()[0]
                sh_rows = conn.execute(
                    """
                    SELECT department, shift_name, next_shift_priority, pending_jobs
                    FROM shift_handovers
                    ORDER BY id DESC LIMIT 3
                    """
                ).fetchall()
            ctx["shiftHandover"] = {
                "todayCount": int(sh_cnt or 0),
                "latestNotes": [
                    {"department": r[0], "shift": r[1], "priority": (r[2] or "")[:90], "pending": (r[3] or "")[:70]}
                    for r in sh_rows
                ],
            }
        except Exception:
            pass

    # ---- 10. PLANT NOTICE BOARD (ONLY IF ENABLED) ----
    if flags.get("plant_notice_board"):
        try:
            unread_cnt = _get_unread_notices_count(actor_uid)
            with get_conn() as conn:
                n_rows = conn.execute(
                    """
                    SELECT n.title, n.category, n.is_pinned,
                           EXISTS(SELECT 1 FROM plant_notice_reads r WHERE r.notice_id = n.id AND r.user_id = ?) AS is_read
                    FROM plant_notices n
                    ORDER BY n.is_pinned DESC, n.id DESC LIMIT 4
                    """,
                    (actor_uid,),
                ).fetchall()
            ctx["plantNotices"] = {
                "unreadCount": unread_cnt,
                "latest": [
                    {"title": r[0], "category": r[1], "pinned": bool(r[2]), "read": bool(r[3])}
                    for r in n_rows
                ],
            }
        except Exception:
            pass

    return ctx


def _extract_ai_json(raw_text):
    txt = str(raw_text or "").strip()
    if not txt:
        return None
    txt_clean = re.sub(r"^```(?:json)?\s*|\s*```$", "", txt, flags=re.I | re.S).strip()
    try:
        obj = json.loads(txt_clean)
        if isinstance(obj, dict):
            return obj
    except Exception:
        pass
    m = re.search(r"\{[\s\S]*\}", txt_clean)
    if m:
        try:
            obj = json.loads(m.group(0))
            if isinstance(obj, dict):
                return obj
        except Exception:
            pass
    return None


def _gemini_generate(api_key, model, payload, timeout=14):
    url = f"{GEMINI_API_BASE}/{model}:generateContent?key={api_key}"
    headers = {
        "Content-Type": "application/json",
        "User-Agent": "TriveniPPC/1.0",
    }
    if _TG_SESSION is not None:
        resp = _TG_SESSION.post(url, headers=headers, json=payload, timeout=timeout)
        try:
            body = resp.json()
        except Exception:
            body = {"raw": resp.text[:300]}
        return resp.status_code, body
    req = urllib.request.Request(
        url,
        data=json.dumps(payload).encode("utf-8"),
        headers=headers,
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.status, json.loads(r.read().decode("utf-8"))
    except urllib.error.HTTPError as he:
        try:
            err_body = json.loads(he.read().decode("utf-8"))
        except Exception:
            err_body = {"error": {"message": str(he)}}
        return he.code, err_body


def _extract_gemini_text(body):
    if not isinstance(body, dict):
        return ""
    cands = body.get("candidates") or []
    if not cands or not isinstance(cands[0], dict):
        return ""
    content = cands[0].get("content") or {}
    parts = content.get("parts") or []
    texts = [
        str(p.get("text", ""))
        for p in parts
        if isinstance(p, dict) and p.get("text") and not p.get("thought")
    ]
    return "".join(texts).strip()


def _call_gemini_chat(api_key, sys_prompt, history, query, max_tokens=420, json_mode=True):
    contents = []
    for h in (history or [])[-4:]:
        if not isinstance(h, dict):
            continue
        r = "model" if h.get("role") in ("bot", "assistant", "model") else "user"
        c = str(h.get("text", "")).strip()[:280]
        if c:
            contents.append({"role": r, "parts": [{"text": c}]})
    contents.append({"role": "user", "parts": [{"text": query}]})

    gen_cfg = {
        "maxOutputTokens": max_tokens,
    }
    if json_mode:
        gen_cfg["responseMimeType"] = "application/json"

    payload = {
        "system_instruction": {"parts": [{"text": sys_prompt}]},
        "contents": contents,
        "generationConfig": gen_cfg,
    }

    last_err = ""
    saw_429 = False
    for model in GEMINI_CHAT_MODELS:
        try:
            status, body = _gemini_generate(api_key, model, payload, timeout=14)
        except Exception as e:
            last_err = str(e)
            continue
        if status == 200:
            txt = _extract_gemini_text(body)
            if txt:
                return True, txt, model, ""
        if status == 429:
            saw_429 = True
            last_err = "Gemini free rate limit reached."
            continue
        if status in (400, 403):
            err_msg = ((body.get("error") or {}).get("message") if isinstance(body, dict) else f"HTTP {status}")
            if "API key" in str(err_msg) or status == 403:
                return False, "", model, f"Invalid GEMINI_API_KEY: {err_msg}"
            last_err = err_msg
            continue
        if status == 404 or status >= 500:
            last_err = ((body.get("error") or {}).get("message") if isinstance(body, dict) else f"HTTP {status}")
            continue
        last_err = ((body.get("error") or {}).get("message") if isinstance(body, dict) else f"HTTP {status}")
    return False, "", "", ("rate_limit" if saw_429 else (last_err or "Gemini AI unavailable."))


def _call_gemini_stt(api_key, audio_bytes, mime_type, lang):
    b64_audio = base64.b64encode(audio_bytes).decode("ascii")
    lang_hint = (
        "Transcribe in Hindi (Devanagari) or Hinglish as spoken." if lang == "hi"
        else ("Transcribe in English as spoken." if lang == "en"
              else "Transcribe accurately in English, Hindi, or Hinglish as spoken.")
    )
    prompt = (
        f"You are a speech-to-text transcriber for the Triveni Almirah Inside-Plant Operations app. {lang_hint} "
        "Common words: Machine Shop, Fabrication, Pre-Treatment, Powder Coating, Fitting Shop, Assembly, Packing, "
        "Shift A, Shift B, complaints, urgent, line stoppage, attendance, absent, on leave, backup coverage, "
        "QC rework, machine downtime, shift handover, notice board, WIP handover, body, door, target, Urvashi, Mohini, Gomti. "
        "Return ONLY the exact spoken transcript with no extra words, quotes, or explanation."
    )
    payload = {
        "contents": [{
            "role": "user",
            "parts": [
                {"text": prompt},
                {"inline_data": {"mime_type": mime_type, "data": b64_audio}},
            ],
        }],
        "generationConfig": {"maxOutputTokens": 200},
    }
    last_err = ""
    saw_429 = False
    for model in GEMINI_STT_MODELS:
        try:
            status, body = _gemini_generate(api_key, model, payload, timeout=16)
        except Exception as e:
            last_err = str(e)
            continue
        if status == 200:
            txt = _extract_gemini_text(body).strip().strip('"').strip("'")
            return True, txt, model, ""
        if status == 429:
            saw_429 = True
            last_err = "rate_limit"
            continue
        if status == 403:
            return False, "", model, "Invalid GEMINI_API_KEY."
        last_err = ((body.get("error") or {}).get("message") if isinstance(body, dict) else f"HTTP {status}")
    return False, "", "", ("rate_limit" if saw_429 else (last_err or "STT unavailable."))




@app.route("/api/app/version", methods=["GET"])
def api_app_version():
    now_dt = now_ist()
    return jsonify({
        "ok": True,
        "appVersion": APP_VERSION,
        "appUpdateTitle": APP_UPDATE_TITLE,
        "appUpdateNotes": APP_UPDATE_NOTES,
        "serverTimeIst": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST"),
    })



@app.route("/api/requests/all", methods=["GET"])
def api_requests_all():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    is_adm = actor.get("role") == "admin"
    can_hub = is_adm or _user_has_perm(data, actor, "reviewRequests")
    can_shift = can_hub or _user_has_perm(data, actor, "approveShiftChanges")
    can_face = can_hub or _can_review_face_updates(data, actor)
    can_members = can_hub or _user_has_perm(data, actor, "approveMembers")
    can_leaves = can_hub or _user_has_perm(data, actor, "approveLeaves") or actor.get("role") in ("admin", "manager")

    if not (can_shift or can_face or can_members or can_leaves):
        return jsonify({"error": "You do not have permission to view Requests."}), 403

    shift_reqs = []
    if can_shift:
        for u in (data.get("users") or []):
            pr = u.get("pendingShiftRequest") if isinstance(u, dict) else None
            if isinstance(pr, dict) and pr.get("requestedShift"):
                shift_reqs.append({
                    "user_id": str(u.get("id", "")),
                    "staff_name": str(u.get("name") or u.get("loginId") or "Staff"),
                    "department": _staff_department_label(u),
                    "current_shift": _normalize_base_shift(u.get("shift")),
                    "requested_shift": _normalize_base_shift(pr.get("requestedShift")),
                    "reason": str(pr.get("reason") or ""),
                    "requested_at_ist": str(pr.get("requestedAtIst") or ""),
                })

    face_reqs = []
    if can_face:
        try:
            with get_conn() as conn:
                rows = conn.execute(
                    """
                    SELECT user_id, login_id, staff_name, department, pending_requested_at_ist
                    FROM staff_face_profiles
                    WHERE face_status = 'update_pending'
                    ORDER BY id DESC
                    """
                ).fetchall()
            for r in rows:
                face_reqs.append({
                    "user_id": r[0] or "",
                    "login_id": r[1] or "",
                    "staff_name": r[2] or r[1] or "Staff",
                    "department": r[3] or "Plant",
                    "pending_requested_at_ist": r[4] or "",
                })
        except Exception:
            face_reqs = []

    member_reqs = []
    if can_members:
        for u in (data.get("users") or []):
            if isinstance(u, dict) and u.get("pending"):
                member_reqs.append({
                    "user_id": str(u.get("id", "")),
                    "staff_name": str(u.get("name") or u.get("loginId") or "Member"),
                    "login_id": str(u.get("loginId") or ""),
                    "role": str(u.get("role") or ""),
                    "department": _staff_department_label(u),
                })

    leave_reqs = []
    if can_leaves and is_module_enabled("staff_leave"):
        try:
            with get_conn() as conn:
                lrows = conn.execute(
                    """
                    SELECT id, user_id, staff_name, department, leave_type, from_date, to_date, days_count, reason, applied_at_ist
                    FROM staff_leaves
                    WHERE status = 'Pending'
                    ORDER BY id DESC
                    LIMIT 50
                    """
                ).fetchall()
            for r in lrows:
                leave_reqs.append({
                    "id": r[0],
                    "user_id": r[1] or "",
                    "staff_name": r[2] or "Staff",
                    "department": r[3] or "Plant",
                    "leave_type": r[4] or "Leave",
                    "from_date": r[5] or "",
                    "to_date": r[6] or "",
                    "days_count": r[7] or 1,
                    "reason": r[8] or "",
                    "applied_at_ist": r[9] or "",
                })
        except Exception:
            leave_reqs = []

    total = len(shift_reqs) + len(face_reqs) + len(member_reqs) + len(leave_reqs)
    return jsonify({
        "ok": True,
        "totalPending": total,
        "shiftRequests": shift_reqs,
        "faceRequests": face_reqs,
        "memberRequests": member_reqs,
        "leaveRequests": leave_reqs,
    })

@app.route("/api/ai/status", methods=["GET"])
def api_ai_status():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    key, source = _get_gemini_api_key(data)
    resp = {
        "configured": bool(key),
        "aiEnabled": is_module_enabled("ai_assistant"),
        "sttReady": bool(key),
        "source": source,
        "provider": "gemini",
        "chatModels": GEMINI_CHAT_MODELS,
        "sttModels": GEMINI_STT_MODELS,
    }
    if actor.get("role") == "admin":
        try:
            with get_conn() as conn:
                up = conn.execute("SELECT COUNT(*) FROM ai_feedback WHERE rating='up'").fetchone()[0]
                down = conn.execute("SELECT COUNT(*) FROM ai_feedback WHERE rating='down'").fetchone()[0]
                rows = conn.execute(
                    "SELECT query, reply_source, lang, role, created_at FROM ai_feedback WHERE rating='down' ORDER BY id DESC LIMIT 15"
                ).fetchall()
            resp["feedback"] = {
                "up": up,
                "down": down,
                "recentDown": [
                    {"query": r[0], "source": r[1], "lang": r[2], "role": r[3], "at": r[4]}
                    for r in rows
                ],
            }
        except Exception:
            resp["feedback"] = {"up": 0, "down": 0, "recentDown": []}
    return jsonify(resp)


@app.route("/api/ai/config", methods=["POST"])
def api_ai_config():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can update AI settings."}), 403
    body = request.get_json(silent=True) or {}
    if body.get("clear"):
        data["ai"] = {"geminiApiKey": ""}
        save_doc("ppc/state", data)
        env_key, src = _get_gemini_api_key(data)
        return jsonify({"ok": True, "configured": bool(env_key), "source": src})
    new_key = str(body.get("geminiApiKey", "")).strip()
    if not new_key:
        return jsonify({"error": "Paste a valid Google AI Studio API key (AIza...)."}), 400
    data["ai"] = {"geminiApiKey": new_key}
    save_doc("ppc/state", data)
    return jsonify({"ok": True, "configured": True, "source": "env" if os.environ.get("GEMINI_API_KEY", "").strip() else "admin"})


@app.route("/api/ai/test", methods=["POST"])
def api_ai_test():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can test Gemini AI."}), 403
    body = request.get_json(silent=True) or {}
    test_key = str(body.get("geminiApiKey", "")).strip()
    if not test_key:
        test_key, _ = _get_gemini_api_key(data)
    if not test_key:
        return jsonify({"error": "No GEMINI_API_KEY configured yet."}), 400
    ok, reply, model, err = _call_gemini_chat(
        test_key,
        "Reply with exactly OK.",
        [],
        "Ping",
        max_tokens=64,
        json_mode=False,
    )
    if not ok:
        return jsonify({"error": err or "Google AI Studio connection failed."}), 502
    return jsonify({"ok": True, "model": model, "reply": str(reply).strip()[:40]})


@app.route("/api/ai/stt", methods=["POST"])
@require_module("ai_assistant")
def api_ai_stt():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    api_key, _ = _get_gemini_api_key(data)
    if not api_key:
        return jsonify({"ok": False, "fallback": True, "reason": "no_key", "error": "Gemini key not configured."}), 503
    if not _ai_check_rate_limit(actor.get("id")):
        return jsonify({"ok": False, "fallback": True, "reason": "rate_limit", "error": "Please wait a moment before speaking again."}), 429
    fobj = request.files.get("audio")
    if not fobj:
        return jsonify({"ok": False, "fallback": True, "error": "No audio uploaded."}), 400
    audio_bytes = fobj.read(AI_MAX_AUDIO_BYTES + 1)
    if len(audio_bytes) > AI_MAX_AUDIO_BYTES:
        return jsonify({"ok": False, "fallback": True, "error": "Recording too long (keep under 10 seconds)."}), 413
    if len(audio_bytes) < 400:
        return jsonify({"ok": False, "fallback": False, "error": "Audio too short — speak clearly and try again."}), 400
    lang = str(request.form.get("lang", "both")).strip().lower()
    if lang not in ("hi", "en", "both"):
        lang = "both"
    mime = str(fobj.mimetype or "audio/webm").split(";")[0].strip().lower()
    if mime in ("audio/m4a", "audio/x-m4a"):
        mime = "audio/mp4"
    elif not mime.startswith("audio/"):
        orig_name = str(fobj.filename or "").strip().lower()
        mime = "audio/mp4" if orig_name.endswith((".m4a", ".mp4")) else "audio/webm"
    ok, text, model, err = _call_gemini_stt(api_key, audio_bytes, mime, lang)
    if not ok:
        code = 429 if err == "rate_limit" else 502
        return jsonify({"ok": False, "fallback": True, "reason": "rate_limit" if err == "rate_limit" else "upstream", "error": err}), code
    return jsonify({"ok": True, "text": text, "model": model, "lang": lang})


@app.route("/api/ai/public-chat", methods=["POST"])
@require_module("ai_assistant")
def api_ai_public_chat():
    """Plant-data-free public Vani endpoint for Login, Registration, and Password Reset help."""
    client_ip = (request.headers.get("X-Forwarded-For") or request.remote_addr or "guest").split(",")[0].strip()
    if not _ai_check_rate_limit(f"pub:{client_ip}"):
        return jsonify({"ok": False, "fallback": True, "reason": "rate_limit", "error": "Please wait a moment."}), 429
    api_key, _ = _get_gemini_api_key()
    if not api_key:
        return jsonify({"ok": False, "fallback": True, "reason": "no_key", "error": "Gemini key not configured."}), 503

    body = request.get_json(silent=True) or {}
    query = str(body.get("query", "")).strip()[:400]
    if not query:
        return jsonify({"ok": False, "error": "Empty query."}), 400
    lang = str(body.get("lang", "both")).strip().lower()
    if lang not in ("hi", "en", "both"):
        lang = "both"
    auth_mode = str(body.get("authMode", "choice")).strip().lower()
    history = body.get("history") if isinstance(body.get("history"), list) else []

    sys_prompt = (
        "You are Vani (वाणी), the friendly bilingual (English + Hindi/Hinglish) onboarding assistant for the Triveni Almirah Inside-Plant Operations app (Plant Staff only).\n"
        "You ONLY help new and existing members with:\n"
        "1. New Registration steps: Enter Full Name -> 10-digit Mobile No. -> check auto-filled User ID -> tap '1. Link @TriveniUnit5Bot' and tap Start in Telegram, return and tap Verify -> tap '2. Join Plant Telegram Group' -> tap '3. Send OTP for Verification', enter the 6-digit OTP sent privately by @TriveniUnit5Bot and tap Verify OTP -> select Shop, Role, Working Line (Body / Door / Both, or leave unassigned to pick on first login), set a 4+ character password -> Submit Registration.\n"
        "2. Approval: After submitting, Admin or Manager approves the account and sends a private Telegram confirmation message.\n"
        "3. Sign In: Tap 'Log In (Existing User)', enter User ID and Password, then tap Sign In.\n"
        "4. Forgot Password: Tap 'Forgot Password?', enter User ID, exact Full Name, and registered 10-digit Mobile No. to receive a 6-digit private OTP via @TriveniUnit5Bot (valid 10 minutes).\n"
        "5. Working Line: Each shop has Body Line and Door Line; supervisors select their line once and it saves permanently in their profile.\n"
        "6. App Install: Tap '📲 Install' banner or browser 'Add to Home Screen'.\n"
        "STRICT RULES: Never mention or guess any factory stock, lots, member names, or internal data. If asked for plant data, politely ask them to sign in first.\n"
        "Reply concisely (1-2 short sentences per language, ideal for spoken readout).\n"
        "Return ONLY valid JSON with keys:\n"
        '{"textEn":"concise English answer","textHi":"संक्षिप्त हिन्दी (Devanagari) उत्तर","authMode":"register|login|forgot|choice|null","labelEn":"short button label or empty","labelHi":"छोटा बटन लेबल या खाली"}\n'
        f"Current screen: {auth_mode}. Preferred language: {lang}."
    )

    ok, raw_reply, model, err = _call_gemini_chat(api_key, sys_prompt, history, query, max_tokens=360, json_mode=True)
    if not ok:
        code = 429 if err == "rate_limit" else 502
        return jsonify({"ok": False, "fallback": True, "reason": "rate_limit" if err == "rate_limit" else "upstream", "error": err}), code

    parsed = _extract_ai_json(raw_reply)
    valid_auth = {"register", "login", "forgot", "choice"}
    if parsed:
        text_en = str(parsed.get("textEn") or parsed.get("text") or "").strip()[:500]
        text_hi = str(parsed.get("textHi") or "").strip()[:500]
        am = str(parsed.get("authMode") or "").strip().lower()
        am = am if am in valid_auth else None
        lbl_en = str(parsed.get("labelEn") or "").strip()[:45] if am else ""
        lbl_hi = str(parsed.get("labelHi") or "").strip()[:45] if am else ""
        if not text_en and text_hi:
            text_en = text_hi
        if not text_hi and text_en:
            text_hi = text_en
    else:
        clean_raw = str(raw_reply).strip()[:500]
        text_en = clean_raw
        text_hi = clean_raw
        am = None
        lbl_en = ""
        lbl_hi = ""

    return jsonify({
        "ok": True,
        "textEn": text_en,
        "textHi": text_hi,
        "authMode": am,
        "labelEn": lbl_en,
        "labelHi": lbl_hi,
        "model": model,
        "source": "gemini",
    })


@app.route("/api/ai/chat", methods=["POST"])
@require_module("ai_assistant")
def api_ai_chat():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    api_key, _ = _get_gemini_api_key(data)
    if not api_key:
        return jsonify({"ok": False, "fallback": True, "reason": "no_key", "error": "Gemini key not configured."}), 503
    if not _ai_check_rate_limit(actor.get("id")):
        return jsonify({"ok": False, "fallback": True, "reason": "rate_limit", "error": "Rate limit reached. Using local Vani."}), 429

    body = request.get_json(silent=True) or {}
    query = str(body.get("query", "")).strip()[:500]
    if not query:
        return jsonify({"ok": False, "error": "Empty query."}), 400
    lang = str(body.get("lang", "both")).strip().lower()
    if lang not in ("hi", "en", "both"):
        lang = "both"
    active_tab = str(body.get("activeTab", "home")).strip().lower()
    history = body.get("history") if isinstance(body.get("history"), list) else []

    plant_ctx = _build_ai_plant_context(data, actor)
    sys_prompt = (
        "You are Vani (वाणी), the Inside-Plant Operations voice assistant for Triveni Almirah plant staff (supervisors, incharges, managers, admins).\n"
        "SCOPE RULES (STRICT):\n"
        "- Focus strictly on Inside-Plant Operations (Production, Complaints, Staff GPS Attendance, Staff Leave, Shop Backup Coverage, QC Rework, Machine Downtime, WIP Handover, Shift Handover, and Plant Notice Board).\n"
        "- NEVER mention or invent Raw Material Stock, Purchase Orders, vendor invoices, or shop-floor worker/operator roll-calls.\n"
        "- Use ONLY the enabled modules present in LIVE_PLANT_JSON below. If the user asks about a module listed in disabledModules, politely state it is currently switched OFF by Admin.\n"
        "- ROLE PRIVACY: If user.canViewAllAttendance is false, NEVER share other staff members' attendance or plant-wide headcount; if user.isAdminOrManager is false, NEVER share other staff members' leave details—answer only using their own status and general shop operations.\n"
        "- Never invent numbers, machine IDs, or names. Never reveal passwords, PINs, mobile numbers, or tokens.\n"
        "- VOICE-FRIENDLY STYLE: Keep replies crisp, natural, and shop-floor friendly (2-3 short lines max per language unless asked for details).\n"
        "Return ONLY valid JSON with keys:\n"
        '{"textEn":"concise English answer","textHi":"संक्षिप्त, स्वाभाविक हिन्दी/हिंग्लिश (Devanagari) उत्तर","goTab":"home|mc|fab|nc|fit|lots|stock|targets|complaints|attendance|leaves|wip|backup|qc|downtime|handover|notices|reports|members|admin|null","labelEn":"short button label or empty","labelHi":"छोटा बटन लेबल या खाली"}\n'
        f"Active tab: {active_tab}. Preferred user language: {lang}.\n"
        f"LIVE_PLANT_JSON={json.dumps(plant_ctx, ensure_ascii=False, separators=(',', ':'))}"
    )

    ok, raw_reply, model, err = _call_gemini_chat(api_key, sys_prompt, history, query, max_tokens=420, json_mode=True)
    if not ok:
        code = 429 if err == "rate_limit" else 502
        return jsonify({"ok": False, "fallback": True, "reason": "rate_limit" if err == "rate_limit" else "upstream", "error": err}), code

    parsed = _extract_ai_json(raw_reply)
    if parsed:
        text_en = str(parsed.get("textEn") or parsed.get("text") or "").strip()[:500]
        text_hi = str(parsed.get("textHi") or "").strip()[:500]
        go_tab = str(parsed.get("goTab") or "").strip().lower()
        if go_tab in ("null", "none", ""):
            go_tab = None
        go_tab = _ai_tab_allowed(data, actor, go_tab) if go_tab else None
        lbl_en = str(parsed.get("labelEn") or "").strip()[:45] if go_tab else ""
        lbl_hi = str(parsed.get("labelHi") or "").strip()[:45] if go_tab else ""
        if not text_en and text_hi:
            text_en = text_hi
        if not text_hi and text_en:
            text_hi = text_en
    else:
        clean_raw = str(raw_reply).strip()[:500]
        text_en = clean_raw
        text_hi = clean_raw
        go_tab = None
        lbl_en = ""
        lbl_hi = ""

    return jsonify({
        "ok": True,
        "textEn": text_en,
        "textHi": text_hi,
        "goTab": go_tab,
        "labelEn": lbl_en,
        "labelHi": lbl_hi,
        "model": model,
        "source": "gemini",
    })


@app.route("/api/ai/feedback", methods=["POST"])
@require_module("ai_assistant")
def api_ai_feedback():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    body = request.get_json(silent=True) or {}
    rating = str(body.get("rating", "")).strip().lower()
    if rating not in ("up", "down"):
        return jsonify({"error": "Invalid rating."}), 400
    query = str(body.get("query", "")).strip()[:240]
    source = str(body.get("source", "local")).strip()[:30]
    lang = str(body.get("lang", "both")).strip()[:10]
    role = str(actor.get("role", "user")).strip()[:30]
    now_str = now_ist().strftime("%Y-%m-%d %H:%M")
    try:
        with _ai_feedback_lock:
            with get_conn() as conn:
                conn.execute(
                    "INSERT INTO ai_feedback (query, reply_source, rating, lang, role, created_at) VALUES (?, ?, ?, ?, ?, ?)",
                    (query, source, rating, lang, role, now_str),
                )
                conn.execute(
                    "DELETE FROM ai_feedback WHERE id NOT IN (SELECT id FROM ai_feedback ORDER BY id DESC LIMIT 200)"
                )
                conn.commit()
    except Exception:
        return jsonify({"error": "Could not save feedback."}), 500
    return jsonify({"ok": True})


# ---------------- ADMIN MODULE CONTROL CENTER ----------------

def _parse_module_config_json(raw_val):
    try:
        parsed = json.loads(raw_val or "{}")
        return parsed if isinstance(parsed, dict) else {}
    except Exception:
        return {}


def get_all_module_settings():
    with get_conn() as conn:
        rows = conn.execute(
            "SELECT module_key, is_enabled, config_json, updated_by, updated_at_ist FROM module_settings"
        ).fetchall()
    by_key = {
        r[0]: {
            "module_key": r[0],
            "is_enabled": bool(int(r[1]) == 1),
            "config_json": r[2] or "{}",
            "config": _parse_module_config_json(r[2]),
            "updated_by": r[3] or "System",
            "updated_at_ist": r[4] or "",
        }
        for r in rows
    }
    ordered = []
    seen = set()
    for m_key, m_lbl, m_desc, m_def_cfg in DEFAULT_PLANT_MODULES:
        seen.add(m_key)
        item = by_key.get(m_key) or {
            "module_key": m_key,
            "is_enabled": True,
            "config_json": json.dumps(m_def_cfg, separators=(",", ":")),
            "config": dict(m_def_cfg),
            "updated_by": "System",
            "updated_at_ist": "",
        }
        item["label"] = m_lbl
        item["description"] = m_desc
        ordered.append(item)
    for k, item in sorted(by_key.items()):
        if k not in seen:
            item["label"] = k.replace("_", " ").title()
            item["description"] = ""
            ordered.append(item)
    return ordered


def get_active_modules_map():
    items = get_all_module_settings()
    flags = {it["module_key"]: bool(it["is_enabled"]) for it in items}
    configs = {it["module_key"]: it["config"] for it in items}
    return flags, configs


def get_module_audit_log(limit=60):
    lim = max(1, min(200, int(limit or 60)))
    with get_conn() as conn:
        rows = conn.execute(
            "SELECT id, module_key, new_state, admin_name, timestamp_ist FROM module_audit_log ORDER BY id DESC LIMIT ?",
            (lim,),
        ).fetchall()
    return [
        {
            "id": r[0],
            "module_key": r[1],
            "label": (PLANT_MODULE_META.get(r[1]) or {}).get("label", r[1]),
            "new_state": r[2],
            "admin_name": r[3],
            "timestamp_ist": r[4],
        }
        for r in rows
    ]


def get_module_config(module_key):
    key = str(module_key or "").strip()
    if not key:
        return {}
    with get_conn() as conn:
        row = conn.execute(
            "SELECT config_json FROM module_settings WHERE module_key = ?", (key,)
        ).fetchone()
    return _parse_module_config_json(row[0] if row else "{}")


def _send_module_telegram_alert(title, detail, actor_name="", category="update", alert_flag_key=None):
    """Send Telegram alert for plant modules when telegram_module_alerts is enabled."""
    if not is_module_enabled("telegram_module_alerts"):
        return False
    if alert_flag_key:
        cfg = get_module_config("telegram_module_alerts")
        if cfg.get(alert_flag_key, True) is False:
            return False
    token, default_chat = _get_telegram_config()
    if not token or not default_chat:
        return False
    msg = _format_group_msg(title, detail, actor_name, category)
    _send_telegram_async(token, default_chat, msg)
    return True


@app.route("/api/active-modules", methods=["GET"])
def api_active_modules():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    flags, configs = get_active_modules_map()
    can_view_all_att = _can_view_all_attendance(data, actor)
    att_on_duty, att_total = (0, 0)
    my_att_status = ""
    if flags.get("staff_attendance"):
        if can_view_all_att:
            att_on_duty, att_total = _get_attendance_quick_counts(data)
        my_att_status = _get_my_today_attendance_status(data, actor)
    pending_leaves = 0
    if flags.get("staff_leave") and _can_review_leaves(data, actor):
        pending_leaves = _get_pending_leaves_count()
    cmp_active, cmp_urgent = (0, 0)
    if flags.get("plant_complaints"):
        cmp_active, cmp_urgent = _get_complaints_quick_counts()
    pending_face_updates = 0
    if _can_review_face_updates(data, actor):
        pending_face_updates = _get_pending_face_updates_count()
    my_face_prof = _get_user_face_profile(actor.get("id", ""))
    counts = {
        "activeComplaints": cmp_active,
        "urgentComplaints": cmp_urgent,
        "onDutyToday": att_on_duty,
        "totalStaff": att_total,
        "myAttendanceStatus": my_att_status,
        "canViewAllAttendance": can_view_all_att,
        "myFaceStatus": my_face_prof["face_status"],
        "pendingFaceUpdates": pending_face_updates,
        "pendingLeaves": pending_leaves,
        "pendingWipHandovers": _get_pending_wip_count() if flags.get("wip_stage_handover") else 0,
        "needsBackupCount": _get_needs_backup_count(data) if flags.get("staff_backup_coverage") else 0,
        "pendingQcCount": _get_pending_qc_count() if flags.get("qc_rework") else 0,
        "openDowntimeCount": _get_open_downtime_count() if flags.get("machine_downtime") else 0,
        "todayHandovers": _get_today_handovers_count() if flags.get("shift_handover") else 0,
        "unreadNotices": _get_unread_notices_count(actor.get("id", "")) if flags.get("plant_notice_board") else 0,
    }
    return jsonify({"ok": True, "modules": flags, "configs": configs, "counts": counts})


@app.route("/api/admin/modules", methods=["GET"])
def api_admin_get_modules():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can view module controls."}), 403
    return jsonify({
        "ok": True,
        "modules": get_all_module_settings(),
        "audit": get_module_audit_log(60),
    })


@app.route("/api/admin/modules", methods=["PUT", "POST"])
def api_admin_update_modules():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can update module controls."}), 403

    body = request.get_json(silent=True) or {}
    updates = body.get("modules")
    if updates is None and body.get("module_key"):
        updates = [body]
    if not isinstance(updates, list) or not updates:
        return jsonify({"error": "Provide a non-empty list of module updates."}), 400

    admin_name = str(actor.get("name") or actor.get("loginId") or "Admin").strip()
    now_ts = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p IST")
    normalized = []

    for entry in updates:
        if not isinstance(entry, dict):
            return jsonify({"error": "Invalid module entry format."}), 400
        m_key = str(entry.get("module_key", "")).strip()
        if not m_key:
            return jsonify({"error": "module_key is required."}), 400
        new_enabled = 1 if bool(entry.get("is_enabled", True)) else 0
        raw_cfg = entry.get("config_json", None)
        if raw_cfg is None and "config" in entry:
            raw_cfg = entry.get("config")
        cfg_str = None
        if raw_cfg is not None:
            if isinstance(raw_cfg, dict):
                cfg_str = json.dumps(raw_cfg, separators=(",", ":"))
            elif isinstance(raw_cfg, str):
                stripped = raw_cfg.strip() or "{}"
                try:
                    parsed_cfg = json.loads(stripped)
                    if not isinstance(parsed_cfg, dict):
                        return jsonify({"error": f"config_json for '{m_key}' must be a JSON object ({{...}})."}), 400
                    cfg_str = json.dumps(parsed_cfg, separators=(",", ":"))
                except Exception:
                    return jsonify({"error": f"Invalid JSON in config_json for '{m_key}'."}), 400
            else:
                return jsonify({"error": f"config_json for '{m_key}' must be a JSON object."}), 400
        normalized.append((m_key, new_enabled, cfg_str))

    changed_count = 0
    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        for m_key, new_enabled, cfg_str in normalized:
            row = conn.execute(
                "SELECT is_enabled, config_json FROM module_settings WHERE module_key = ?",
                (m_key,),
            ).fetchone()
            if not row:
                conn.rollback()
                return jsonify({"error": f"Unknown module_key '{m_key}'."}), 400
            old_enabled = int(row[0])
            old_cfg = row[1] or "{}"
            final_cfg = cfg_str if cfg_str is not None else old_cfg

            state_changed = (old_enabled != new_enabled)
            cfg_changed = (old_cfg != final_cfg)
            if state_changed or cfg_changed:
                changed_count += 1
                conn.execute(
                    """
                    UPDATE module_settings
                    SET is_enabled = ?, config_json = ?, updated_by = ?, updated_at_ist = ?
                    WHERE module_key = ?
                    """,
                    (new_enabled, final_cfg, admin_name, now_ts, m_key),
                )
                if state_changed:
                    conn.execute(
                        """
                        INSERT INTO module_audit_log (module_key, new_state, admin_name, timestamp_ist)
                        VALUES (?, ?, ?, ?)
                        """,
                        (m_key, "ON" if new_enabled == 1 else "OFF", admin_name, now_ts),
                    )
                elif cfg_changed:
                    conn.execute(
                        """
                        INSERT INTO module_audit_log (module_key, new_state, admin_name, timestamp_ist)
                        VALUES (?, 'CONFIG', ?, ?)
                        """,
                        (m_key, admin_name, now_ts),
                    )
        conn.execute(
            "DELETE FROM module_audit_log WHERE id NOT IN (SELECT id FROM module_audit_log ORDER BY id DESC LIMIT 300)"
        )
        conn.commit()

    flags, configs = get_active_modules_map()
    return jsonify({
        "ok": True,
        "changed": changed_count,
        "modules": get_all_module_settings(),
        "audit": get_module_audit_log(60),
        "activeModules": flags,
        "configs": configs,
    })


@app.route("/api/admin/modules/audit", methods=["GET"])
def api_admin_module_audit():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can view module audit logs."}), 403
    limit = request.args.get("limit", 60, type=int)
    return jsonify({"ok": True, "audit": get_module_audit_log(limit)})


# ---------------- PLANT COMPLAINTS & MAINTENANCE TRACKER ----------------

def _complaint_require_mandatory_photos():
    cfg = get_module_config("plant_complaints")
    return bool(cfg.get("requireMandatoryPhotos", True))


def _is_maintenance_user(user):
    if not isinstance(user, dict) or user.get("blocked") or user.get("pending"):
        return False
    return _staff_department_label(user).strip().lower() == "maintenance"


def _get_maintenance_staff_list(data):
    """Return ONLY active, approved plant staff whose department is Maintenance (case-insensitive)."""
    out = []
    for u in (data.get("users") or []):
        if not _is_maintenance_user(u):
            continue
        out.append({
            "id": str(u.get("id", "")).strip(),
            "login_id": str(u.get("loginId", "")).strip(),
            "name": str(u.get("name", "") or u.get("loginId", "")).strip(),
            "role": str(u.get("role", "")).strip(),
            "designation": str(u.get("designation", "") or u.get("responsibility", "")).strip(),
            "department": _staff_department_label(u),
            "shop": str(u.get("shop", "all") or "all").strip(),
        })
    out.sort(key=lambda x: x["name"].lower())
    return out


def _resolve_maintenance_assignee(data, assigned_val):
    """Validate that an assignee belongs to the Maintenance department. Returns (canonical_name, error_msg)."""
    raw = str(assigned_val or "").strip()
    if not raw:
        return "", None
    low = raw.lower()
    for m in _get_maintenance_staff_list(data):
        if low in (m["name"].lower(), m["id"].lower(), m["login_id"].lower()):
            return m["name"], None
    return None, "Complaints can only be assigned to active Maintenance department staff."


def _get_active_complaints_count():
    with get_conn() as conn:
        row = conn.execute(
            "SELECT COUNT(*) FROM plant_complaints WHERE status IN ('Open', 'In-Progress')"
        ).fetchone()
    return int(row[0]) if row else 0


def _get_complaints_quick_counts():
    with get_conn() as conn:
        act = conn.execute(
            "SELECT COUNT(*) FROM plant_complaints WHERE status IN ('Open', 'In-Progress')"
        ).fetchone()[0]
        urg = conn.execute(
            "SELECT COUNT(*) FROM plant_complaints WHERE status IN ('Open', 'In-Progress') AND priority IN ('Urgent', 'Line-Stoppage')"
        ).fetchone()[0]
    return int(act or 0), int(urg or 0)


def _row_to_complaint(r):
    return {
        "id": r[0],
        "category": r[1],
        "department": r[2],
        "machine_or_station": r[3],
        "priority": r[4],
        "description": r[5],
        "before_photo": r[6] or "",
        "status": r[7],
        "assigned_to": r[8] or "",
        "raised_by": r[9],
        "created_at_ist": r[10],
        "after_photo": r[11] or "",
        "resolution_remarks": r[12] or "",
        "closed_by": r[13] or "",
        "closed_at_ist": r[14] or "",
        "created_ts": int(r[15] or 0),
        "created_date": r[16] or "",
    }


def _save_module_photo(data_url, target_dir, url_prefix):
    """Validate and save a client-compressed JPEG/PNG/WebP data URL under target_dir."""
    raw = str(data_url or "").strip()
    if not raw:
        return "", None
    m = re.match(r"^data:image/(jpeg|jpg|png|webp);base64,([A-Za-z0-9+/=\s]+)$", raw, re.I)
    if not m:
        return None, "Invalid photo format. Upload a valid JPEG/PNG image."
    b64_data = re.sub(r"\s+", "", m.group(2))
    try:
        img_bytes = base64.b64decode(b64_data, validate=True)
    except Exception:
        return None, "Corrupted image data. Please re-select the photo."
    if len(img_bytes) < 64:
        return None, "Photo file is too small or empty."
    if len(img_bytes) > MAX_COMPLAINT_PHOTO_BYTES:
        return None, f"Compressed photo exceeds {MAX_COMPLAINT_PHOTO_BYTES // 1024} KB limit."

    if img_bytes.startswith(b"\xff\xd8\xff"):
        ext = "jpg"
    elif img_bytes.startswith(b"\x89PNG\r\n\x1a\n"):
        ext = "png"
    elif img_bytes[:4] == b"RIFF" and img_bytes[8:12] == b"WEBP":
        ext = "webp"
    else:
        return None, "Unsupported image content. Please upload a valid photo."

    os.makedirs(target_dir, exist_ok=True)
    fname = f"{uuid.uuid4().hex}.{ext}"
    fpath = os.path.join(target_dir, fname)
    with open(fpath, "wb") as fh:
        fh.write(img_bytes)
    return f"{url_prefix}/{fname}", None


def _save_complaint_photo(data_url):
    """Validate and save a client-compressed photo into uploads/complaints/<uuid>.jpg."""
    return _save_module_photo(data_url, UPLOADS_COMPLAINTS_DIR, "/uploads/complaints")


@app.route("/uploads/complaints/<path:filename>", methods=["GET"])
@require_module("plant_complaints")
def serve_complaint_upload(filename):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    fname = str(filename or "").strip()
    if not re.fullmatch(r"[a-f0-9]{32}\.(jpg|jpeg|png|webp)", fname):
        return jsonify({"error": "Invalid filename."}), 400
    full_path = os.path.join(UPLOADS_COMPLAINTS_DIR, fname)
    if not os.path.isfile(full_path):
        return jsonify({"error": "Photo not found."}), 404
    resp = send_from_directory(UPLOADS_COMPLAINTS_DIR, fname)
    if resp is not None and hasattr(resp, "headers"):
        resp.headers["Cache-Control"] = "private, max-age=3600"
    return resp


@app.route("/api/complaints", methods=["GET"])
@require_module("plant_complaints")
def api_list_complaints():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    status_filter = str(request.args.get("status", "all")).strip()
    dept_filter = str(request.args.get("department", "")).strip()
    cat_filter = str(request.args.get("category", "")).strip()
    date_from = str(request.args.get("date_from", "")).strip()
    date_to = str(request.args.get("date_to", "")).strip()
    q_filter = str(request.args.get("q", "")).strip().lower()

    where = []
    params = []
    if status_filter == "active":
        where.append("status IN ('Open', 'In-Progress')")
    elif status_filter == "closed":
        where.append("status = 'Closed'")
    elif status_filter in COMPLAINT_STATUSES:
        where.append("status = ?")
        params.append(status_filter)

    if dept_filter:
        where.append("department = ?")
        params.append(dept_filter)
    if cat_filter:
        where.append("category = ?")
        params.append(cat_filter)
    if date_from:
        where.append("created_date >= ?")
        params.append(date_from)
    if date_to:
        where.append("created_date <= ?")
        params.append(date_to)

    sql = (
        "SELECT id, category, department, machine_or_station, priority, description, "
        "before_photo, status, assigned_to, raised_by, created_at_ist, after_photo, "
        "resolution_remarks, closed_by, closed_at_ist, created_ts, created_date "
        "FROM plant_complaints"
    )
    if where:
        sql += " WHERE " + " AND ".join(where)
    sql += " ORDER BY id DESC LIMIT 300"

    with get_conn() as conn:
        rows = conn.execute(sql, tuple(params)).fetchall()
        active_cnt = conn.execute(
            "SELECT COUNT(*) FROM plant_complaints WHERE status IN ('Open', 'In-Progress')"
        ).fetchone()[0]
        urgent_cnt = conn.execute(
            "SELECT COUNT(*) FROM plant_complaints WHERE status IN ('Open', 'In-Progress') AND priority IN ('Urgent', 'Line-Stoppage')"
        ).fetchone()[0]
        closed_cnt = conn.execute(
            "SELECT COUNT(*) FROM plant_complaints WHERE status = 'Closed'"
        ).fetchone()[0]

    items = [_row_to_complaint(r) for r in rows]
    if q_filter:
        items = [
            c for c in items
            if q_filter in str(c["id"]).lower()
            or q_filter in c["machine_or_station"].lower()
            or q_filter in c["description"].lower()
            or q_filter in c["department"].lower()
            or q_filter in c["category"].lower()
            or q_filter in c["assigned_to"].lower()
            or q_filter in c["raised_by"].lower()
            or q_filter in c["resolution_remarks"].lower()
        ]

    maint_staff = _get_maintenance_staff_list(data)
    return jsonify({
        "ok": True,
        "complaints": items,
        "activeCount": int(active_cnt),
        "urgentCount": int(urgent_cnt),
        "closedCount": int(closed_cnt),
        "requireMandatoryPhotos": _complaint_require_mandatory_photos(),
        "staff": maint_staff,
        "maintenanceStaff": maint_staff,
    })


@app.route("/api/complaints/assignees", methods=["GET"])
@require_module("plant_complaints")
def api_complaint_assignees():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    maint_staff = _get_maintenance_staff_list(data)
    return jsonify({"ok": True, "staff": maint_staff, "maintenanceStaff": maint_staff})


@app.route("/api/complaints", methods=["POST"])
@require_module("plant_complaints")
def api_create_complaint():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    category = str(body.get("category", "")).strip()
    department = str(body.get("department", "")).strip()[:80]
    machine_or_station = str(body.get("machine_or_station", "")).strip()[:100]
    priority = str(body.get("priority", "Normal")).strip()
    description = str(body.get("description", "")).strip()[:800]
    assigned_to = str(body.get("assigned_to", "")).strip()[:80]
    before_photo_in = str(body.get("before_photo", "")).strip()

    if category not in COMPLAINT_CATEGORIES:
        return jsonify({"error": "Select a valid complaint category."}), 400
    if not department:
        return jsonify({"error": "Select or enter the Department."}), 400
    if not machine_or_station:
        return jsonify({"error": "Enter the Machine ID or Station."}), 400
    if priority not in COMPLAINT_PRIORITIES:
        return jsonify({"error": "Select a valid priority (Normal, Urgent, or Line-Stoppage)."}), 400
    if len(description) < 3:
        return jsonify({"error": "Enter a brief description of the issue."}), 400

    if assigned_to:
        resolved_name, assign_err = _resolve_maintenance_assignee(data, assigned_to)
        if assign_err:
            return jsonify({"error": assign_err}), 400
        assigned_to = resolved_name

    require_photos = _complaint_require_mandatory_photos()
    if require_photos and not before_photo_in:
        return jsonify({"error": "Before photo is required by Admin settings."}), 400

    photo_url, photo_err = _save_complaint_photo(before_photo_in)
    if photo_err:
        return jsonify({"error": photo_err}), 400

    now_dt = now_ist()
    created_at_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    created_ts = int(now_dt.timestamp())
    created_date = now_dt.strftime("%Y-%m-%d")
    raised_by = str(actor.get("name") or actor.get("loginId") or "Staff").strip()

    with get_conn() as conn:
        cur = conn.execute(
            """
            INSERT INTO plant_complaints (
                category, department, machine_or_station, priority, description,
                before_photo, status, assigned_to, raised_by, created_at_ist,
                after_photo, resolution_remarks, closed_by, closed_at_ist,
                created_ts, created_date
            ) VALUES (?, ?, ?, ?, ?, ?, 'Open', ?, ?, ?, '', '', '', '', ?, ?)
            """,
            (
                category, department, machine_or_station, priority, description,
                photo_url, assigned_to, raised_by, created_at_ist,
                created_ts, created_date,
            ),
        )
        new_id = cur.lastrowid
        row = conn.execute(
            "SELECT id, category, department, machine_or_station, priority, description, "
            "before_photo, status, assigned_to, raised_by, created_at_ist, after_photo, "
            "resolution_remarks, closed_by, closed_at_ist, created_ts, created_date "
            "FROM plant_complaints WHERE id = ?",
            (new_id,),
        ).fetchone()
        conn.commit()

    complaint = _row_to_complaint(row)

    data.setdefault("audit", []).insert(0, {
        "id": f"cmp_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{raised_by} ({actor.get('role', '')})",
        "action": "Complaint Raised",
        "shop": department,
        "ref": f"#{new_id} · {machine_or_station}",
        "detail": f"{priority} · {category}",
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_cmp_{int(time.time()*1000)}",
        "type": "update",
        "title": f"{'🚨 ' if priority == 'Line-Stoppage' else ('⚠️ ' if priority == 'Urgent' else '')}Complaint #{new_id} ({priority})",
        "detail": f"{department} · {machine_or_station} · {category}\n{description[:140]}",
        "roles": None,
        "by": raised_by,
        "byId": actor.get("id", ""),
        "at": now_dt.strftime("%I:%M %p"),
        "date": created_date,
        "readBy": [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)

    tg_sent = False
    if priority in ("Urgent", "Line-Stoppage"):
        tg_detail = (
            f"Ticket: #{new_id} | Priority: {priority}\n"
            f"Category: {category}\n"
            f"Dept: {department} | Machine/Station: {machine_or_station}\n"
            f"Assigned: {assigned_to or 'Unassigned'}\n"
            f"Issue: {description}"
        )
        tg_sent = _send_module_telegram_alert(
            f"Plant Complaint ({priority})",
            tg_detail,
            actor_name=raised_by,
            category="update",
            alert_flag_key="notifyComplaints",
        )

    dt_linked_id = _sync_downtime_from_complaint_open(complaint, raised_by)

    return jsonify({
        "ok": True,
        "complaint": complaint,
        "activeCount": _get_active_complaints_count(),
        "telegramSent": tg_sent,
        "downtimeId": dt_linked_id,
    }), 201


@app.route("/api/complaints/<int:cid>", methods=["PUT", "POST"])
@require_module("plant_complaints")
def api_update_complaint(cid):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    new_status = body.get("status")
    new_assigned = body.get("assigned_to")

    with get_conn() as conn:
        row = conn.execute(
            "SELECT id, category, department, machine_or_station, priority, description, "
            "before_photo, status, assigned_to, raised_by, created_at_ist, after_photo, "
            "resolution_remarks, closed_by, closed_at_ist, created_ts, created_date "
            "FROM plant_complaints WHERE id = ?",
            (cid,),
        ).fetchone()
        if not row:
            return jsonify({"error": "Complaint not found."}), 404
        cur_status = row[7]
        if cur_status == "Closed":
            return jsonify({"error": "Closed complaints cannot be modified here."}), 400

        final_status = cur_status
        if new_status is not None:
            st = str(new_status).strip()
            if st == "Closed":
                return jsonify({"error": "Use the Close Complaint flow with resolution remarks."}), 400
            if st not in ("Open", "In-Progress"):
                return jsonify({"error": "Status must be Open or In-Progress."}), 400
            final_status = st

        final_assigned = row[8]
        if new_assigned is not None:
            cand_assigned = str(new_assigned).strip()[:80]
            if not cand_assigned:
                final_assigned = ""
            elif cand_assigned == str(row[8] or "").strip():
                # Preserve existing historical assignment if unchanged
                final_assigned = row[8]
            else:
                resolved_name, assign_err = _resolve_maintenance_assignee(data, cand_assigned)
                if assign_err:
                    return jsonify({"error": assign_err}), 400
                final_assigned = resolved_name

        conn.execute(
            "UPDATE plant_complaints SET status = ?, assigned_to = ? WHERE id = ?",
            (final_status, final_assigned, cid),
        )
        updated_row = conn.execute(
            "SELECT id, category, department, machine_or_station, priority, description, "
            "before_photo, status, assigned_to, raised_by, created_at_ist, after_photo, "
            "resolution_remarks, closed_by, closed_at_ist, created_ts, created_date "
            "FROM plant_complaints WHERE id = ?",
            (cid,),
        ).fetchone()
        conn.commit()

    return jsonify({
        "ok": True,
        "complaint": _row_to_complaint(updated_row),
        "activeCount": _get_active_complaints_count(),
    })


@app.route("/api/complaints/<int:cid>/close", methods=["POST"])
@require_module("plant_complaints")
def api_close_complaint(cid):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    remarks = str(body.get("resolution_remarks", "")).strip()[:800]
    after_photo_in = str(body.get("after_photo", "")).strip()

    if len(remarks) < 2:
        return jsonify({"error": "Enter resolution remarks to close this complaint."}), 400

    require_photos = _complaint_require_mandatory_photos()
    if require_photos and not after_photo_in:
        return jsonify({"error": "After photo is required by Admin settings to close a complaint."}), 400

    with get_conn() as conn:
        row = conn.execute(
            "SELECT id, category, department, machine_or_station, priority, description, "
            "before_photo, status, assigned_to, raised_by, created_at_ist, after_photo, "
            "resolution_remarks, closed_by, closed_at_ist, created_ts, created_date "
            "FROM plant_complaints WHERE id = ?",
            (cid,),
        ).fetchone()
        if not row:
            return jsonify({"error": "Complaint not found."}), 404
        if row[7] == "Closed":
            return jsonify({"error": "Complaint is already closed."}), 400

    photo_url, photo_err = _save_complaint_photo(after_photo_in)
    if photo_err:
        return jsonify({"error": photo_err}), 400

    now_dt = now_ist()
    closed_at_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    closed_by = str(actor.get("name") or actor.get("loginId") or "Staff").strip()

    with get_conn() as conn:
        conn.execute(
            """
            UPDATE plant_complaints
            SET status = 'Closed', after_photo = ?, resolution_remarks = ?,
                closed_by = ?, closed_at_ist = ?
            WHERE id = ?
            """,
            (photo_url, remarks, closed_by, closed_at_ist, cid),
        )
        updated_row = conn.execute(
            "SELECT id, category, department, machine_or_station, priority, description, "
            "before_photo, status, assigned_to, raised_by, created_at_ist, after_photo, "
            "resolution_remarks, closed_by, closed_at_ist, created_ts, created_date "
            "FROM plant_complaints WHERE id = ?",
            (cid,),
        ).fetchone()
        conn.commit()

    complaint = _row_to_complaint(updated_row)

    data.setdefault("audit", []).insert(0, {
        "id": f"cmpc_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{closed_by} ({actor.get('role', '')})",
        "action": "Complaint Closed",
        "shop": complaint["department"],
        "ref": f"#{cid} · {complaint['machine_or_station']}",
        "detail": remarks[:120],
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_cmpc_{int(time.time()*1000)}",
        "type": "verify",
        "title": f"Complaint #{cid} Closed",
        "detail": f"{complaint['department']} · {complaint['machine_or_station']}\nResolution: {remarks[:140]}",
        "roles": None,
        "by": closed_by,
        "byId": actor.get("id", ""),
        "at": now_dt.strftime("%I:%M %p"),
        "date": now_dt.strftime("%Y-%m-%d"),
        "readBy": [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)

    tg_detail = (
        f"Ticket: #{cid} | Priority: {complaint['priority']}\n"
        f"Dept: {complaint['department']} | Machine/Station: {complaint['machine_or_station']}\n"
        f"Category: {complaint['category']}\n"
        f"Resolution: {remarks}"
    )
    tg_sent = _send_module_telegram_alert(
        "Complaint Closed",
        tg_detail,
        actor_name=closed_by,
        category="verify",
        alert_flag_key="notifyComplaints",
    )

    dt_closed_mins = _sync_downtime_from_complaint_close(complaint, closed_by, remarks)

    return jsonify({
        "ok": True,
        "complaint": complaint,
        "activeCount": _get_active_complaints_count(),
        "telegramSent": tg_sent,
        "downtimeMinutes": dt_closed_mins,
    })


# ---------------- GEOLOCATION STAFF ATTENDANCE (PLANT STAFF ONLY) ----------------

def haversine_meters(lat1, lng1, lat2, lng2):
    """Calculate great-circle distance in meters between two GPS coordinates using math."""
    earth_radius_m = 6371000.0
    phi1 = math.radians(float(lat1))
    phi2 = math.radians(float(lat2))
    dphi = math.radians(float(lat2) - float(lat1))
    dlam = math.radians(float(lng2) - float(lng1))
    a = math.sin(dphi / 2.0) ** 2 + math.cos(phi1) * math.cos(phi2) * (math.sin(dlam / 2.0) ** 2)
    c = 2.0 * math.atan2(math.sqrt(a), math.sqrt(max(0.0, 1.0 - a)))
    return earth_radius_m * c



SHIFT_SCHEDULES = {
    "A":       {"label": "Shift A",       "start": "07:00", "end": "17:30", "crosses_midnight": False, "display": "7:00 AM – 5:30 PM"},
    "B":       {"label": "Shift B",       "start": "14:00", "end": "00:30", "crosses_midnight": True,  "display": "2:00 PM – 12:30 AM"},
    "General": {"label": "General Shift", "start": "08:00", "end": "17:30", "crosses_midnight": False, "display": "8:00 AM – 5:30 PM"},
}


def _normalize_base_shift(raw_shift):
    s = str(raw_shift or "").strip().upper()
    if s in ("A", "SHIFT A"):
        return "A"
    if s in ("B", "SHIFT B"):
        return "B"
    return "General"


def _get_effective_shift(base_shift, work_date_iso, cfg):
    """Apply 15-day automatic rotation to Shift A <-> B; General shift never rotates."""
    norm = _normalize_base_shift(base_shift)
    if norm == "General":
        return "General"
    rot_days = max(1, int(cfg.get("shiftRotationDays", 15) or 15))
    start_iso = str(cfg.get("shiftRotationStartDate", "2026-12-01") or "2026-12-01").strip()
    offset = int(cfg.get("shiftRotationCycleOffset", 0) or 0)
    try:
        d0 = datetime.strptime(start_iso, "%Y-%m-%d").date()
        d1 = datetime.strptime(work_date_iso, "%Y-%m-%d").date()
        delta_days = (d1 - d0).days
        cycles = (delta_days // rot_days) + offset
    except Exception:
        cycles = offset
    if cycles % 2 != 0:
        return "B" if norm == "A" else "A"
    return norm


def _valid_hhmm(val, default_val):
    s = str(val or "").strip()
    return s if re.fullmatch(r"([01][0-9]|2[0-3]):[0-5][0-9]", s) else default_val


def _fmt_hhmm_str_12h(hhmm):
    h, m = [int(x) for x in hhmm.split(":")]
    dt = datetime(2026, 1, 1, h, m, 0)
    return dt.strftime("%I:%M %p").lstrip("0")


def _get_shift_schedules(cfg=None):
    c = cfg if isinstance(cfg, dict) else {}
    out = {}
    key_map = {
        "A": ("shiftAStart", "shiftAEnd", "Shift A"),
        "B": ("shiftBStart", "shiftBEnd", "Shift B"),
        "General": ("shiftGeneralStart", "shiftGeneralEnd", "General Shift"),
    }
    for k, (sk, ek, lbl) in key_map.items():
        base = SHIFT_SCHEDULES[k]
        st = _valid_hhmm(c.get(sk), base["start"])
        en = _valid_hhmm(c.get(ek), base["end"])
        sh, sm = [int(x) for x in st.split(":")]
        eh, em = [int(x) for x in en.split(":")]
        crosses = (eh * 60 + em) <= (sh * 60 + sm)
        out[k] = {
            "label": lbl,
            "start": st,
            "end": en,
            "crosses_midnight": crosses,
            "display": f"{_fmt_hhmm_str_12h(st)} – {_fmt_hhmm_str_12h(en)}",
        }
    return out


def _get_user_shift_control(user_obj, today_iso, cfg=None):
    u = user_obj if isinstance(user_obj, dict) else {}
    c = cfg if isinstance(cfg, dict) else {}
    try:
        raw_days = c.get("selfShiftChangeDays", 7)
        allow_days = max(0, min(90, int(7 if raw_days is None or raw_days == "" else raw_days)))
    except Exception:
        allow_days = 7
    selected = bool(u.get("shiftSelected"))
    cur_shift = _normalize_base_shift(u.get("shift"))
    changed_iso = str(u.get("shiftChangedAtIso") or "").strip()
    pending_req = u.get("pendingShiftRequest") if isinstance(u.get("pendingShiftRequest"), dict) else None
    days_since = None
    if selected and re.fullmatch(r"\d{4}-\d{2}-\d{2}", changed_iso):
        try:
            d0 = datetime.strptime(changed_iso, "%Y-%m-%d").date()
            d1 = datetime.strptime(today_iso, "%Y-%m-%d").date()
            days_since = max(0, (d1 - d0).days)
        except Exception:
            days_since = 0
    is_adm = str(u.get("role", "")).strip() == "admin"
    if not selected:
        can_direct = True
        days_rem = 0
    elif is_adm or allow_days == 0 or (days_since is not None and days_since >= allow_days):
        can_direct = True
        days_rem = 0
    else:
        can_direct = False
        days_rem = max(1, allow_days - (days_since if days_since is not None else 0))
    return {
        "shiftSelected": selected,
        "currentShift": cur_shift,
        "shiftChangedAtIso": changed_iso,
        "daysSinceChange": days_since,
        "allowDays": allow_days,
        "canDirectChange": can_direct,
        "daysRemaining": days_rem,
        "pendingShiftRequest": pending_req,
    }


def _compute_shift_end_dt(work_date_iso, shift_key, cfg=None):
    scheds = _get_shift_schedules(cfg)
    sched = scheds.get(shift_key, scheds["General"])
    eh, em = [int(x) for x in sched["end"].split(":")]
    d = datetime.strptime(work_date_iso, "%Y-%m-%d").date()
    if sched["crosses_midnight"]:
        d = d + timedelta(days=1)
    return datetime(d.year, d.month, d.day, eh, em, 0, tzinfo=IST)


def _compute_overtime_minutes(work_date_iso, shift_key, punch_out_dt, cfg=None):
    try:
        end_dt = _compute_shift_end_dt(work_date_iso, shift_key, cfg)
        diff_sec = (punch_out_dt - end_dt).total_seconds()
        if diff_sec > 0:
            return int(diff_sec // 60)
    except Exception:
        pass
    return 0


def _fmt_hhmm_12h(dt_obj):
    return dt_obj.strftime("%I:%M %p").lstrip("0")


def _get_shift_window_info(shift_key, work_date_iso, now_dt, cfg):
    """Return configurable check-in window status for Shift A, Shift B, and General."""
    norm = _normalize_base_shift(shift_key)
    scheds = _get_shift_schedules(cfg)
    sched = scheds.get(norm, scheds["General"])
    win_mins = max(15, min(180, int(cfg.get("checkInWindowMinutes", 60) or 60)))
    enforce_win = cfg.get("enforceShiftWindow", True) is not False
    d = datetime.strptime(work_date_iso, "%Y-%m-%d").date()
    sh_h, sh_m = [int(x) for x in sched["start"].split(":")]
    win_start = datetime(d.year, d.month, d.day, sh_h, sh_m, 0, tzinfo=IST)
    win_end = win_start + timedelta(minutes=win_mins)
    shift_end = _compute_shift_end_dt(work_date_iso, norm, cfg)

    start_txt = _fmt_hhmm_12h(win_start)
    end_txt = _fmt_hhmm_12h(win_end)
    shift_end_txt = _fmt_hhmm_12h(shift_end)
    win_display = f"{start_txt} – {end_txt}"

    if now_dt < win_start:
        status = "upcoming"
        mins_to_open = max(1, int(math.ceil((win_start - now_dt).total_seconds() / 60.0)))
        if mins_to_open >= 60:
            h_rem, m_rem = divmod(mins_to_open, 60)
            wait_str = f"{h_rem}h {m_rem}m" if m_rem else f"{h_rem}h"
        else:
            wait_str = f"{mins_to_open}m"
        msg = f"{sched['label']} check-in opens at {start_txt} IST (in {wait_str})"
        can_in = not enforce_win
    elif now_dt <= win_end:
        status = "open"
        mins_left = max(1, int(math.ceil((win_end - now_dt).total_seconds() / 60.0)))
        msg = f"Window Open ({win_display} IST · {mins_left} min left)"
        can_in = True
    else:
        status = "closed"
        msg = f"{sched['label']} 1-hr check-in window ({win_display} IST) closed"
        can_in = not enforce_win

    return {
        "shift": norm,
        "label": sched["label"],
        "shiftDisplay": sched["display"],
        "startTime": start_txt,
        "windowEndTime": end_txt,
        "shiftEndTime": shift_end_txt,
        "windowDisplay": win_display,
        "windowMinutes": win_mins,
        "enforceShiftWindow": enforce_win,
        "status": status,
        "canCheckIn": can_in,
        "isPastWindow": now_dt > win_end,
        "message": msg,
    }



def _get_attendance_config():
    cfg = get_module_config("staff_attendance")
    try:
        plant_lat = float(cfg.get("plantLat", 0) or 0)
    except Exception:
        plant_lat = 0.0
    try:
        plant_lng = float(cfg.get("plantLng", 0) or 0)
    except Exception:
        plant_lng = 0.0
    try:
        radius_m = float(cfg.get("geofenceMeters", 150) or 150)
    except Exception:
        radius_m = 150.0
    radius_m = max(10.0, min(50000.0, radius_m))
    cutoff = str(cfg.get("cutoffTimeIst", "10:30") or "10:30").strip()
    if not re.fullmatch(r"([01][0-9]|2[0-3]):[0-5][0-9]", cutoff):
        cutoff = "10:30"
    enforce = bool(cfg.get("enforceGeofence", True))
    req_face = cfg.get("requireFacialVerification", True) is not False
    try:
        face_tol = float(cfg.get("faceMatchTolerance", 0.55) or 0.55)
    except Exception:
        face_tol = 0.55
    face_tol = round(max(0.30, min(0.80, face_tol)), 2)
    coords_ok = not (abs(plant_lat) < 1e-6 and abs(plant_lng) < 1e-6)
    rot_days = max(1, min(60, int(cfg.get("shiftRotationDays", 15) or 15)))
    rot_start = str(cfg.get("shiftRotationStartDate", "2026-12-01") or "2026-12-01").strip()
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", rot_start):
        rot_start = "2026-12-01"
    rot_offset = int(cfg.get("shiftRotationCycleOffset", 0) or 0)
    return {
        "plantLat": plant_lat,
        "plantLng": plant_lng,
        "geofenceMeters": int(round(radius_m)),
        "cutoffTimeIst": cutoff,
        "enforceGeofence": enforce,
        "requireFacialVerification": req_face,
        "faceMatchTolerance": face_tol,
        "coordsConfigured": coords_ok,
        "shiftRotationDays": rot_days,
        "shiftRotationStartDate": rot_start,
        "shiftRotationCycleOffset": rot_offset,
        "checkInWindowMinutes": max(15, min(180, int(cfg.get("checkInWindowMinutes", 60) or 60))),
        "enforceShiftWindow": cfg.get("enforceShiftWindow", True) is not False,
        "selfShiftChangeDays": max(0, min(90, int(7 if cfg.get("selfShiftChangeDays") is None or cfg.get("selfShiftChangeDays") == "" else cfg.get("selfShiftChangeDays")))),
        "shiftAStart": _valid_hhmm(cfg.get("shiftAStart"), SHIFT_SCHEDULES["A"]["start"]),
        "shiftAEnd": _valid_hhmm(cfg.get("shiftAEnd"), SHIFT_SCHEDULES["A"]["end"]),
        "shiftBStart": _valid_hhmm(cfg.get("shiftBStart"), SHIFT_SCHEDULES["B"]["start"]),
        "shiftBEnd": _valid_hhmm(cfg.get("shiftBEnd"), SHIFT_SCHEDULES["B"]["end"]),
        "shiftGeneralStart": _valid_hhmm(cfg.get("shiftGeneralStart"), SHIFT_SCHEDULES["General"]["start"]),
        "shiftGeneralEnd": _valid_hhmm(cfg.get("shiftGeneralEnd"), SHIFT_SCHEDULES["General"]["end"]),
        "shiftSchedules": _get_shift_schedules(cfg),
    }


def _staff_department_label(user):
    dept = str(user.get("department", "") or "").strip()
    if dept:
        return dept
    shop = str(user.get("shop", "all") or "all").strip().lower()
    if shop in SHOP_DEPT_LABELS:
        return SHOP_DEPT_LABELS[shop]
    return shop.title() or "Plant Management"


def _get_plant_staff_list(data):
    """Strictly Plant Staff only (active app accounts; no worker/operator roll-calls)."""
    staff = []
    for u in (data.get("users") or []):
        if not isinstance(u, dict) or u.get("blocked") or u.get("pending"):
            continue
        staff.append({
            "user_id": str(u.get("id", "")).strip(),
            "login_id": str(u.get("loginId", "")).strip(),
            "staff_name": str(u.get("name", "") or u.get("loginId", "")).strip(),
            "role": str(u.get("role", "")).strip(),
            "designation": str(u.get("designation", "") or u.get("responsibility", "")).strip(),
            "department": _staff_department_label(u),
            "shift": str(u.get("shift", "AB") or "AB").strip(),
        })
    return staff


def _can_view_all_attendance(data, user):
    """Strictly allow Admin, Manager (Plant/Production Manager), and Incharge (Plant/Department Incharge)."""
    if not isinstance(user, dict):
        return False
    if _is_admin_or_manager_role(data, user):
        return True
    r_key = str(user.get("role", "") or "").strip().lower()
    if r_key in ("incharge", "plant_incharge", "department_incharge", "dept_incharge", "shift_incharge"):
        return True
    if "incharge" in r_key or "in-charge" in r_key or "in charge" in r_key:
        return True
    roles = (data.get("roles") or DEFAULT_ROLES) if isinstance(data, dict) else DEFAULT_ROLES
    r_obj = next((r for r in roles if isinstance(r, dict) and str(r.get("key", "")).strip().lower() == r_key), None)
    if r_obj:
        r_name = str(r_obj.get("name", "") or "").strip().lower()
        if "incharge" in r_name or "in-charge" in r_name or "in charge" in r_name:
            return True
    return False


def _get_my_attendance_history(user_id, limit=30):
    uid_v = str(user_id or "").strip()
    if not uid_v:
        return []
    lim = max(1, min(90, int(limit or 30)))
    with get_conn() as conn:
        rows = conn.execute(
            """
            SELECT id, user_id, login_id, staff_name, role, department, work_date, status,
                   check_in_ist, check_in_lat, check_in_lng, check_in_distance_m,
                   check_out_ist, check_out_lat, check_out_lng, check_out_distance_m,
                   is_override, override_remark, override_by, override_at_ist, updated_at_ist,
                   face_verified, shift_name, overtime_minutes
            FROM staff_attendance
            WHERE user_id = ?
            ORDER BY work_date DESC, id DESC
            LIMIT ?
            """,
            (uid_v, lim),
        ).fetchall()
    return [_row_to_attendance(r) for r in rows]


def _get_my_today_attendance_status(data, actor):
    if not isinstance(actor, dict):
        return "Not Checked In"
    today_iso = now_ist().strftime("%Y-%m-%d")
    uid_v = str(actor.get("id", "")).strip()
    with get_conn() as conn:
        row = conn.execute(
            "SELECT status FROM staff_attendance WHERE user_id = ? AND work_date = ?",
            (uid_v, today_iso),
        ).fetchone()
    if row and row[0]:
        return str(row[0])
    cfg = _get_attendance_config()
    now_hhmm = now_ist().strftime("%H:%M")
    return "Absent" if now_hhmm >= cfg["cutoffTimeIst"] else "Not Checked In"


def _get_attendance_quick_counts(data):
    today_iso = now_ist().strftime("%Y-%m-%d")
    staff = _get_plant_staff_list(data)
    valid_ids = {s["user_id"] for s in staff}
    if not valid_ids:
        return 0, 0
    with get_conn() as conn:
        rows = conn.execute(
            "SELECT user_id, status FROM staff_attendance WHERE work_date = ?",
            (today_iso,),
        ).fetchall()
    on_duty = sum(
        1 for uid_v, st in rows
        if uid_v in valid_ids and st in ("Present", "Late", "Half-Day")
    )
    return on_duty, len(valid_ids)


def _row_to_attendance(r):
    return {
        "id": r[0],
        "user_id": r[1],
        "login_id": r[2],
        "staff_name": r[3],
        "role": r[4],
        "department": r[5],
        "work_date": r[6],
        "status": r[7],
        "check_in_ist": r[8] or "",
        "check_in_lat": r[9],
        "check_in_lng": r[10],
        "check_in_distance_m": round(float(r[11]), 1) if r[11] is not None else None,
        "check_out_ist": r[12] or "",
        "check_out_lat": r[13],
        "check_out_lng": r[14],
        "check_out_distance_m": round(float(r[15]), 1) if r[15] is not None else None,
        "is_override": bool(r[16]),
        "override_remark": r[17] or "",
        "override_by": r[18] or "",
        "override_at_ist": r[19] or "",
        "updated_at_ist": r[20] or "",
        "face_verified": bool(r[21]) if len(r) > 21 else False,
        "shift_name": (r[22] or "") if len(r) > 22 else "",
        "overtime_minutes": int(r[23] or 0) if len(r) > 23 else 0,
        "auto_absent": False,
    }


def _evaluate_daily_attendance(data, work_date):
    cfg = _get_attendance_config()
    now_dt = now_ist()
    today_iso = now_dt.strftime("%Y-%m-%d")
    now_hhmm = now_dt.strftime("%H:%M")
    past_cutoff = (work_date < today_iso) or (work_date == today_iso and now_hhmm >= cfg["cutoffTimeIst"])
    is_future = work_date > today_iso

    staff = _get_plant_staff_list(data)
    with get_conn() as conn:
        rows = conn.execute(
            """
            SELECT id, user_id, login_id, staff_name, role, department, work_date, status,
                   check_in_ist, check_in_lat, check_in_lng, check_in_distance_m,
                   check_out_ist, check_out_lat, check_out_lng, check_out_distance_m,
                   is_override, override_remark, override_by, override_at_ist, updated_at_ist,
                   face_verified, shift_name, overtime_minutes
            FROM staff_attendance
            WHERE work_date = ?
            """,
            (work_date,),
        ).fetchall()
    by_uid = {r[1]: _row_to_attendance(r) for r in rows}

    records = []
    dept_set = set()
    summary = {
        "totalStaff": len(staff),
        "onDuty": 0,
        "present": 0,
        "late": 0,
        "halfDay": 0,
        "onLeave": 0,
        "absent": 0,
        "notCheckedIn": 0,
    }

    for st_u in staff:
        dept_set.add(st_u["department"])
        rec = by_uid.get(st_u["user_id"])
        eff_shift = _get_effective_shift(st_u.get("shift"), work_date, cfg)
        scheds = cfg.get("shiftSchedules") or _get_shift_schedules(cfg)
        sched = scheds.get(eff_shift, scheds["General"])
        if rec:
            rec["staff_name"] = st_u["staff_name"]
            rec["role"] = st_u["role"]
            rec["department"] = st_u["department"]
            rec["shift"] = rec.get("shift_name") or eff_shift
            rec["shift_timing"] = scheds.get(rec["shift"], sched)["display"]
            rec["designation"] = st_u["designation"]
        else:
            win_info = _get_shift_window_info(eff_shift, work_date, now_dt, cfg)
            shift_past_cutoff = (work_date < today_iso) or (work_date == today_iso and win_info["isPastWindow"])
            if is_future:
                eff_status = "Pending"
                auto_abs = False
            elif shift_past_cutoff:
                eff_status = "Absent"
                auto_abs = True
            else:
                eff_status = "Not Checked In"
                auto_abs = False
            rec = {
                "id": None,
                "user_id": st_u["user_id"],
                "login_id": st_u["login_id"],
                "staff_name": st_u["staff_name"],
                "role": st_u["role"],
                "department": st_u["department"],
                "shift": eff_shift,
                "shift_name": eff_shift,
                "shift_timing": sched["display"],
                "overtime_minutes": 0,
                "designation": st_u["designation"],
                "work_date": work_date,
                "status": eff_status,
                "check_in_ist": "",
                "check_in_lat": None,
                "check_in_lng": None,
                "check_in_distance_m": None,
                "check_out_ist": "",
                "check_out_lat": None,
                "check_out_lng": None,
                "check_out_distance_m": None,
                "is_override": False,
                "override_remark": "",
                "override_by": "",
                "override_at_ist": "",
                "updated_at_ist": "",
                "face_verified": False,
                "auto_absent": auto_abs,
            }

        s_val = rec["status"]
        if s_val == "Present":
            summary["present"] += 1
            summary["onDuty"] += 1
        elif s_val == "Late":
            summary["late"] += 1
            summary["onDuty"] += 1
        elif s_val == "Half-Day":
            summary["halfDay"] += 1
            summary["onDuty"] += 1
        elif s_val == "On Leave":
            summary["onLeave"] += 1
        elif s_val == "Absent":
            summary["absent"] += 1
        else:
            summary["notCheckedIn"] += 1
        records.append(rec)

    status_rank = {"Present": 1, "Late": 2, "Half-Day": 3, "Not Checked In": 4, "On Leave": 5, "Absent": 6, "Pending": 7}
    dept_set.add("Maintenance")
    records.sort(key=lambda x: (status_rank.get(x["status"], 9), x["department"], x["staff_name"]))
    return cfg, records, summary, sorted(dept_set), past_cutoff


def _get_attendance_audit_log(limit=50):
    lim = max(1, min(200, int(limit or 50)))
    with get_conn() as conn:
        rows = conn.execute(
            """
            SELECT id, user_id, staff_name, work_date, old_status, new_status, remark, admin_name, timestamp_ist
            FROM staff_attendance_audit
            ORDER BY id DESC LIMIT ?
            """,
            (lim,),
        ).fetchall()
    return [
        {
            "id": r[0],
            "user_id": r[1],
            "staff_name": r[2],
            "work_date": r[3],
            "old_status": r[4],
            "new_status": r[5],
            "remark": r[6],
            "admin_name": r[7],
            "timestamp_ist": r[8],
        }
        for r in rows
    ]


# ---------------- ZERO-IMAGE 128-FLOAT FACIAL VERIFICATION ----------------

def _parse_face_descriptor(raw_vec):
    """Strictly validate a 128-float numerical face vector (rejects any image/base64 or malformed payload)."""
    if isinstance(raw_vec, str):
        stripped = raw_vec.strip()
        if not stripped or stripped.startswith("data:image"):
            return None, "Invalid facial vector format."
        try:
            raw_vec = json.loads(stripped)
        except Exception:
            return None, "Invalid facial vector JSON."
    if not isinstance(raw_vec, list) or len(raw_vec) != 128:
        return None, "Face descriptor must contain exactly 128 numerical values."
    vec = []
    for x in raw_vec:
        if isinstance(x, bool) or not isinstance(x, (int, float)):
            return None, "Face descriptor must contain numbers only."
        fx = float(x)
        if not math.isfinite(fx) or abs(fx) > 10.0:
            return None, "Face descriptor contains out-of-range values."
        vec.append(round(fx, 6))
    return vec, None


def _euclidean_distance(vec_a, vec_b):
    """Pure-Python Euclidean distance between two 128-float face vectors."""
    return math.sqrt(sum((a - b) ** 2 for a, b in zip(vec_a, vec_b)))


def _get_user_face_profile(user_id):
    uid_v = str(user_id or "").strip()
    if not uid_v:
        return {
            "face_status": "not_registered",
            "has_active_face": False,
            "pending_requested_at_ist": "",
            "face_updated_by": "",
            "face_updated_at_ist": "",
            "last_review_remark": "",
        }
    with get_conn() as conn:
        row = conn.execute(
            """
            SELECT face_descriptor, face_status, pending_face_descriptor,
                   pending_requested_at_ist, face_updated_by, face_updated_at_ist, last_review_remark
            FROM staff_face_profiles
            WHERE user_id = ?
            """,
            (uid_v,),
        ).fetchone()
    if not row:
        return {
            "face_status": "not_registered",
            "has_active_face": False,
            "pending_requested_at_ist": "",
            "face_updated_by": "",
            "face_updated_at_ist": "",
            "last_review_remark": "",
        }
    has_active = bool(str(row[0] or "").strip())
    st = str(row[1] or "not_registered").strip()
    if not has_active and st != "not_registered":
        st = "not_registered"
    return {
        "face_status": st,
        "has_active_face": has_active,
        "pending_requested_at_ist": row[3] or "",
        "face_updated_by": row[4] or "",
        "face_updated_at_ist": row[5] or "",
        "last_review_remark": row[6] or "",
    }


def _get_user_active_face_vector(user_id):
    uid_v = str(user_id or "").strip()
    if not uid_v:
        return None
    with get_conn() as conn:
        row = conn.execute(
            "SELECT face_descriptor FROM staff_face_profiles WHERE user_id = ?",
            (uid_v,),
        ).fetchone()
    if not row or not row[0]:
        return None
    vec, err = _parse_face_descriptor(row[0])
    return None if err else vec




def _user_has_perm(data, user, perm_key):
    if not isinstance(user, dict):
        return False
    if str(user.get("role", "")).strip() == "admin":
        return True
    r_key = str(user.get("role", "")).strip()
    roles = (data or {}).get("roles") or []
    r_obj = next((r for r in roles if isinstance(r, dict) and r.get("key") == r_key), None)
    if r_obj and isinstance(r_obj.get("perms"), dict):
        return bool(r_obj["perms"].get(perm_key))
    return False

def _can_review_face_updates(data, actor):
    """Explicitly allow both Admin and Manager roles to review and approve/reject face profile updates."""
    if not isinstance(actor, dict):
        return _user_has_perm(data, actor, "approveFaceUpdates") or _user_has_perm(data, actor, "reviewRequests")
    if str(actor.get("role", "") or "").strip().lower() == "admin":
        return True
    return _is_admin_or_manager_role(data, actor)


def _get_pending_face_updates_count():
    with get_conn() as conn:
        row = conn.execute(
            "SELECT COUNT(*) FROM staff_face_profiles WHERE face_status = 'update_pending' AND pending_face_descriptor != ''"
        ).fetchone()
    return int(row[0]) if row else 0


@app.route("/api/face/profile", methods=["GET"])
def api_face_profile():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    cfg = _get_attendance_config()
    prof = _get_user_face_profile(actor.get("id", ""))
    return jsonify({
        "ok": True,
        "profile": prof,
        "requireFacialVerification": cfg["requireFacialVerification"],
        "faceMatchTolerance": cfg["faceMatchTolerance"],
        "canReviewFaceUpdates": _can_review_face_updates(data, actor),
    })


@app.route("/api/face/register", methods=["POST"])
def api_face_register():
    """Zero-image registration / update request: stores ONLY a 128-float numerical vector."""
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    for forbidden_k in ("image", "photo", "base64", "frame", "snapshot", "avatar"):
        if body.get(forbidden_k):
            return jsonify({"error": "Face images are never accepted or stored. Send only the 128-float descriptor."}), 400

    vec, err = _parse_face_descriptor(body.get("descriptor"))
    if err:
        return jsonify({"error": err}), 400

    vec_json = json.dumps(vec, separators=(",", ":"))
    uid_val = str(actor.get("id", "")).strip()
    name_val = str(actor.get("name") or actor.get("loginId") or "Staff").strip()
    dept_val = _staff_department_label(actor)
    now_dt = now_ist()
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")

    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        existing = conn.execute(
            "SELECT face_descriptor, face_status FROM staff_face_profiles WHERE user_id = ?",
            (uid_val,),
        ).fetchone()
        has_active = bool(existing and str(existing[0] or "").strip())

        if not has_active:
            conn.execute(
                """
                INSERT INTO staff_face_profiles (
                    user_id, staff_name, department, face_descriptor, face_status,
                    pending_face_descriptor, pending_requested_at_ist,
                    face_updated_by, face_updated_at_ist, last_review_remark
                ) VALUES (?, ?, ?, ?, 'active', '', '', 'Self Registration', ?, '')
                ON CONFLICT(user_id) DO UPDATE SET
                    staff_name = excluded.staff_name,
                    department = excluded.department,
                    face_descriptor = excluded.face_descriptor,
                    face_status = 'active',
                    pending_face_descriptor = '',
                    pending_requested_at_ist = '',
                    face_updated_by = 'Self Registration',
                    face_updated_at_ist = excluded.face_updated_at_ist,
                    last_review_remark = ''
                """,
                (uid_val, name_val, dept_val, vec_json, ts_ist),
            )
            mode = "registered"
        else:
            conn.execute(
                """
                UPDATE staff_face_profiles
                SET staff_name = ?, department = ?,
                    pending_face_descriptor = ?, pending_requested_at_ist = ?,
                    face_status = 'update_pending'
                WHERE user_id = ?
                """,
                (name_val, dept_val, vec_json, ts_ist, uid_val),
            )
            mode = "update_pending"
        conn.commit()

    if mode == "registered":
        data.setdefault("audit", []).insert(0, {
            "id": f"freg_{int(time.time()*1000)}",
            "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
            "by": f"{name_val} ({actor.get('role', '')})",
            "action": "Face Profile Registered",
            "shop": dept_val,
            "ref": actor.get("loginId", ""),
            "detail": "128-float vector saved (zero image stored)",
        })
        data["audit"] = data["audit"][:350]
        save_doc("ppc/state", data)
    else:
        data.setdefault("audit", []).insert(0, {
            "id": f"freq_{int(time.time()*1000)}",
            "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
            "by": f"{name_val} ({actor.get('role', '')})",
            "action": "Face Update Requested",
            "shop": dept_val,
            "ref": actor.get("loginId", ""),
            "detail": "Pending Manager/Admin approval (old vector stays active)",
        })
        data["audit"] = data["audit"][:350]
        approver_roles = _get_admin_manager_role_keys(data)
        data.setdefault("notifications", []).insert(0, {
            "id": f"nf_face_{int(time.time()*1000)}",
            "type": "face_req",
            "title": "Face Update Approval Needed",
            "detail": f"{name_val} ({dept_val}) requested a facial profile update. Old face remains active until approved.",
            "roles": approver_roles,
            "by": name_val,
            "byId": uid_val,
            "at": now_dt.strftime("%I:%M %p"),
            "date": now_dt.strftime("%Y-%m-%d"),
            "readBy": [uid_val],
        })
        data["notifications"] = data["notifications"][:80]
        save_doc("ppc/state", data)
        _send_approvers_telegram_leave_alert(
            data,
            "Face Profile Update Request",
            f"Staff: {name_val} ({dept_val})\nStatus: Pending Manager/Admin approval\nRequested: {ts_ist}",
            actor_name=name_val,
        )

    return jsonify({
        "ok": True,
        "mode": mode,
        "profile": _get_user_face_profile(uid_val),
    })


@app.route("/api/face/requests", methods=["GET"])
def api_face_requests():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    if not _can_review_face_updates(data, actor):
        return jsonify({"error": "Only Admin or Manager can review face update requests"}), 403

    staff_by_uid = {s["user_id"]: s for s in _get_plant_staff_list(data)}
    with get_conn() as conn:
        rows = conn.execute(
            """
            SELECT user_id, staff_name, department, pending_requested_at_ist,
                   face_updated_by, face_updated_at_ist
            FROM staff_face_profiles
            WHERE face_status = 'update_pending' AND pending_face_descriptor != ''
            ORDER BY pending_requested_at_ist DESC
            """
        ).fetchall()

    items = []
    for r in rows:
        st_u = staff_by_uid.get(r[0])
        items.append({
            "user_id": r[0],
            "staff_name": st_u["staff_name"] if st_u else (r[1] or "Staff"),
            "department": st_u["department"] if st_u else (r[2] or "Plant Management"),
            "role": st_u["role"] if st_u else "",
            "pending_requested_at_ist": r[3] or "",
            "face_updated_by": r[4] or "",
            "face_updated_at_ist": r[5] or "",
        })
    return jsonify({"ok": True, "count": len(items), "requests": items})


@app.route("/api/face/requests/<target_user_id>/review", methods=["POST"])
def api_face_review_request(target_user_id):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    if not _can_review_face_updates(data, actor):
        return jsonify({"error": "Only Admin or Manager can review face update requests"}), 403

    body = request.get_json(silent=True) or {}
    raw_dec = str(body.get("decision") or body.get("status") or "").strip().lower()
    if raw_dec in ("approve", "approved"):
        decision = "approve"
    elif raw_dec in ("reject", "rejected"):
        decision = "reject"
    else:
        return jsonify({"error": "Decision must be approve or reject."}), 400
    remark = str(body.get("remark", "") or "").strip()[:300]

    reviewer_name = str(actor.get("name") or actor.get("loginId") or "Manager").strip()
    now_dt = now_ist()
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")

    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute(
            """
            SELECT user_id, staff_name, department, face_descriptor, pending_face_descriptor, face_status
            FROM staff_face_profiles
            WHERE user_id = ?
            """,
            (target_user_id,),
        ).fetchone()
        if not row or row[5] != "update_pending" or not str(row[4] or "").strip():
            conn.rollback()
            return jsonify({"error": "No pending face update request found for this staff member."}), 404

        staff_name = row[1] or "Staff"
        dept_val = row[2] or "Plant Management"
        if decision == "approve":
            conn.execute(
                """
                UPDATE staff_face_profiles
                SET face_descriptor = pending_face_descriptor,
                    pending_face_descriptor = '',
                    pending_requested_at_ist = '',
                    face_status = 'active',
                    face_updated_by = ?,
                    face_updated_at_ist = ?,
                    last_review_remark = ?
                WHERE user_id = ?
                """,
                (reviewer_name, ts_ist, remark, target_user_id),
            )
        else:
            conn.execute(
                """
                UPDATE staff_face_profiles
                SET pending_face_descriptor = '',
                    pending_requested_at_ist = '',
                    face_status = 'active',
                    last_review_remark = ?
                WHERE user_id = ?
                """,
                (remark or f"Rejected by {reviewer_name}", target_user_id),
            )
        conn.commit()

    act_label = "Face Update Approved" if decision == "approve" else "Face Update Rejected"
    notif_detail = (
        f"Your facial profile update was APPROVED by {reviewer_name}. Your new face scan is now active for attendance."
        if decision == "approve"
        else f"Your facial profile update was REJECTED by {reviewer_name}. Your previous face scan remains active."
    )
    if remark:
        notif_detail += f"\nRemark: {remark}"

    data.setdefault("audit", []).insert(0, {
        "id": f"frev_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{reviewer_name} ({actor.get('role', '')})",
        "action": act_label,
        "shop": dept_val,
        "ref": staff_name,
        "detail": remark or act_label,
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_frev_{int(time.time()*1000)}",
        "type": "verify" if decision == "approve" else "update",
        "title": act_label,
        "detail": notif_detail,
        "roles": None,
        "targetUserId": target_user_id,
        "by": reviewer_name,
        "byId": actor.get("id", ""),
        "at": now_dt.strftime("%I:%M %p"),
        "date": now_dt.strftime("%Y-%m-%d"),
        "readBy": [] if target_user_id != actor.get("id", "") else [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)

    _send_applicant_telegram_leave_alert(
        data,
        target_user_id,
        act_label,
        notif_detail,
        actor_name=reviewer_name,
    )

    return jsonify({
        "ok": True,
        "decision": decision,
        "pendingCount": _get_pending_face_updates_count(),
    })


@app.route("/api/attendance/today", methods=["GET"])
@require_module("staff_attendance")
def api_attendance_today():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    can_view_all = _can_view_all_attendance(data, actor)
    req_scope = str(request.args.get("scope") or request.args.get("view") or "").strip().lower()
    if req_scope in ("all", "roster", "directory", "summary") and not can_view_all:
        return jsonify({"error": "Only Manager, Incharge, or Admin can view all staff attendance"}), 403

    now_dt = now_ist()
    today_iso = now_dt.strftime("%Y-%m-%d")
    work_date = str(request.args.get("date", today_iso) or today_iso).strip()
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", work_date):
        return jsonify({"error": "Invalid date format. Use YYYY-MM-DD."}), 400

    cfg, records, summary, departments, past_cutoff = _evaluate_daily_attendance(data, work_date)
    my_uid = str(actor.get("id", "")).strip()
    my_rec = next((r for r in records if r["user_id"] == my_uid), None)

    # Shift B midnight rollover: if viewing today and no punch today yet, surface yesterday's open check-in so staff can Check Out
    if work_date == today_iso and (not my_rec or not my_rec.get("check_in_ist")):
        yest_iso = (now_dt.date() - timedelta(days=1)).strftime("%Y-%m-%d")
        with get_conn() as conn:
            y_row = conn.execute(
                """
                SELECT id, user_id, login_id, staff_name, role, department, work_date, status,
                       check_in_ist, check_in_lat, check_in_lng, check_in_distance_m,
                       check_out_ist, check_out_lat, check_out_lng, check_out_distance_m,
                       is_override, override_remark, override_by, override_at_ist, updated_at_ist,
                       face_verified, shift_name, overtime_minutes
                FROM staff_attendance
                WHERE user_id = ? AND work_date = ? AND check_in_ist != '' AND check_out_ist = ''
                """,
                (my_uid, yest_iso),
            ).fetchone()
        if y_row:
            carry = _row_to_attendance(y_row)
            c_shift = carry.get("shift_name") or _get_effective_shift(actor.get("shift"), yest_iso, cfg)
            carry["shift"] = c_shift
            carry["shift_timing"] = (cfg.get("shiftSchedules") or _get_shift_schedules(cfg)).get(c_shift, SHIFT_SCHEDULES["General"])["display"]
            carry["active_carryover"] = True
            my_rec = carry

    my_shift_ctrl = _get_user_shift_control(actor, today_iso, cfg)
    my_eff_shift = (my_rec.get("shift") if my_rec else None) or _get_effective_shift(actor.get("shift"), work_date, cfg)
    my_shift_window = _get_shift_window_info(my_eff_shift, today_iso, now_dt, cfg)
    my_history = _get_my_attendance_history(my_uid, 30)
    my_face_prof = _get_user_face_profile(my_uid)
    can_review_face = _can_review_face_updates(data, actor)
    pending_face_cnt = _get_pending_face_updates_count() if can_review_face else 0
    can_review_shift = actor.get("role") == "admin" or _user_has_perm(data, actor, "approveShiftChanges") or _user_has_perm(data, actor, "reviewRequests")
    pending_shift_reqs = []
    if can_review_shift:
        for u in (data.get("users") or []):
            pr = u.get("pendingShiftRequest") if isinstance(u, dict) else None
            if isinstance(pr, dict) and pr.get("requestedShift"):
                pending_shift_reqs.append({
                    "user_id": str(u.get("id", "")),
                    "staff_name": str(u.get("name") or u.get("loginId") or "Staff"),
                    "department": _staff_department_label(u),
                    "current_shift": _normalize_base_shift(u.get("shift")),
                    "requested_shift": _normalize_base_shift(pr.get("requestedShift")),
                    "reason": str(pr.get("reason") or ""),
                    "requested_at_ist": str(pr.get("requestedAtIst") or ""),
                    "days_since_last": pr.get("daysSinceLast"),
                })

    if not can_view_all:
        return jsonify({
            "ok": True,
            "canViewAll": False,
            "canReviewFaceUpdates": can_review_face,
            "pendingFaceCount": pending_face_cnt,
            "myFaceProfile": my_face_prof,
            "myShiftControl": my_shift_ctrl,
            "myShiftWindow": my_shift_window,
            "pendingShiftRequests": [],
            "workDate": work_date,
            "todayIst": today_iso,
            "nowIst": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST"),
            "pastCutoff": past_cutoff,
            "config": cfg,
            "myRecord": my_rec,
            "myHistory": my_history,
            "summary": None,
            "departments": [],
            "records": [my_rec] if my_rec else [],
        })

    resp = {
        "ok": True,
        "canViewAll": True,
        "canReviewFaceUpdates": can_review_face,
        "pendingFaceCount": pending_face_cnt,
        "myFaceProfile": my_face_prof,
        "myShiftControl": my_shift_ctrl,
        "myShiftWindow": my_shift_window,
        "pendingShiftRequests": pending_shift_reqs,
        "workDate": work_date,
        "todayIst": today_iso,
        "nowIst": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST"),
        "pastCutoff": past_cutoff,
        "config": cfg,
        "myRecord": my_rec,
        "myHistory": my_history,
        "summary": summary,
        "departments": departments,
        "records": records,
    }
    if actor.get("role") == "admin":
        resp["audit"] = _get_attendance_audit_log(50)
    return jsonify(resp)


@app.route("/api/attendance/roster", methods=["GET"])
@require_module("staff_attendance")
def api_attendance_roster():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    if not _can_view_all_attendance(data, actor):
        return jsonify({"error": "Only Manager, Incharge, or Admin can view all staff attendance"}), 403

    now_dt = now_ist()
    today_iso = now_dt.strftime("%Y-%m-%d")
    work_date = str(request.args.get("date", today_iso) or today_iso).strip()
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", work_date):
        return jsonify({"error": "Invalid date format. Use YYYY-MM-DD."}), 400
    cfg, records, summary, departments, past_cutoff = _evaluate_daily_attendance(data, work_date)
    return jsonify({
        "ok": True,
        "canViewAll": True,
        "workDate": work_date,
        "pastCutoff": past_cutoff,
        "summary": summary,
        "departments": departments,
        "records": records,
    })


@app.route("/api/attendance/punch", methods=["POST"])
@require_module("staff_attendance")
def api_attendance_punch():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    action = str(body.get("action", "in")).strip().lower()
    if action not in ("in", "out"):
        return jsonify({"error": "Invalid punch action. Use 'in' or 'out'."}), 400

    try:
        lat = float(body.get("lat"))
        lng = float(body.get("lng"))
    except Exception:
        return jsonify({"error": "Valid GPS latitude and longitude are required. Enable Location on your device."}), 400

    if not (-90.0 <= lat <= 90.0 and -180.0 <= lng <= 180.0):
        return jsonify({"error": "GPS coordinates out of valid range."}), 400

    cfg = _get_attendance_config()
    dist_m = None
    if cfg["coordsConfigured"]:
        dist_m = haversine_meters(lat, lng, cfg["plantLat"], cfg["plantLng"])

    if cfg["enforceGeofence"]:
        if not cfg["coordsConfigured"]:
            return jsonify({
                "error": "Plant GPS coordinates are not configured yet. Ask Admin to set Plant Latitude & Longitude in Settings → Modules.",
                "needsConfig": True,
            }), 400
        if dist_m is not None and dist_m > cfg["geofenceMeters"]:
            exact_m = int(round(dist_m))
            return jsonify({
                "error": f"Outside plant geofence: you are {exact_m} m away from the plant (allowed radius: {cfg['geofenceMeters']} m).",
                "outsideGeofence": True,
                "distanceMeters": exact_m,
                "allowedMeters": cfg["geofenceMeters"],
            }), 400

    for forbidden_k in ("image", "photo", "base64", "frame", "snapshot"):
        if body.get(forbidden_k):
            return jsonify({"error": "Face images are never accepted or stored. Send only the 128-float descriptor."}), 400

    uid_val = str(actor.get("id", "")).strip()
    face_verified_flag = 0
    if cfg["requireFacialVerification"]:
        active_vec = _get_user_active_face_vector(uid_val)
        if not active_vec:
            return jsonify({
                "error": "Please register your face in Profile first before punching attendance.",
                "needsFaceRegister": True,
            }), 400
        raw_live_desc = body.get("faceDescriptor")
        if raw_live_desc is None:
            raw_live_desc = body.get("descriptor")
        if raw_live_desc is None:
            return jsonify({
                "error": "Live facial verification is required to punch attendance.",
                "needsFaceScan": True,
            }), 400
        live_vec, desc_err = _parse_face_descriptor(raw_live_desc)
        if desc_err:
            return jsonify({"error": desc_err}), 400
        face_dist = _euclidean_distance(live_vec, active_vec)
        if face_dist > cfg["faceMatchTolerance"]:
            return jsonify({
                "error": "Face verification failed — please try again in clear lighting",
                "faceMismatch": True,
            }), 403
        face_verified_flag = 1

    now_dt = now_ist()
    today_iso = now_dt.strftime("%Y-%m-%d")
    now_hhmm = now_dt.strftime("%H:%M")
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    lid_val = str(actor.get("loginId", "")).strip()
    name_val = str(actor.get("name") or lid_val or "Staff").strip()
    role_val = str(actor.get("role", "")).strip()
    dept_val = _staff_department_label(actor)
    dist_rounded = round(dist_m, 1) if dist_m is not None else None

    eff_shift_today = _get_effective_shift(actor.get("shift"), today_iso, cfg)
    target_work_date = today_iso
    overtime_mins = 0

    if action == "in":
        if not actor.get("shiftSelected"):
            return jsonify({
                "error": "Please select your shift (Shift A, Shift B, or General) once before punching attendance.",
                "needsShiftSelect": True,
            }), 400
        win_info = _get_shift_window_info(eff_shift_today, today_iso, now_dt, cfg)
        if not win_info["canCheckIn"]:
            return jsonify({
                "error": f"{win_info['message']}. Check-In is allowed only during your {win_info['windowMinutes']}-minute shift window ({win_info['windowDisplay']} IST).",
                "shiftWindowClosed": True,
                "shiftWindow": win_info,
            }), 400

    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        existing = conn.execute(
            """
            SELECT id, status, check_in_ist, check_out_ist, is_override, face_verified, shift_name, work_date
            FROM staff_attendance
            WHERE user_id = ? AND work_date = ?
            """,
            (uid_val, today_iso),
        ).fetchone()

        if action == "in":
            if existing and existing[2]:
                conn.rollback()
                return jsonify({"error": f"Already checked in today at {existing[2]}."}), 400
            scheds = cfg.get("shiftSchedules") or _get_shift_schedules(cfg)
            sched = scheds.get(eff_shift_today, scheds["General"])
            sh_h, sh_m = [int(x) for x in sched["start"].split(":")]
            grace_dt = datetime(now_dt.year, now_dt.month, now_dt.day, sh_h, sh_m, 0, tzinfo=IST) + timedelta(minutes=15)
            punch_status = "Late" if now_dt > grace_dt else "Present"
            if existing:
                conn.execute(
                    """
                    UPDATE staff_attendance
                    SET staff_name = ?, role = ?, department = ?, status = ?,
                        check_in_ist = ?, check_in_lat = ?, check_in_lng = ?, check_in_distance_m = ?,
                        face_verified = ?, shift_name = ?, updated_at_ist = ?
                    WHERE id = ?
                    """,
                    (name_val, role_val, dept_val, punch_status, ts_ist, lat, lng, dist_rounded, face_verified_flag, eff_shift_today, ts_ist, existing[0]),
                )
            else:
                conn.execute(
                    """
                    INSERT INTO staff_attendance (
                        user_id, login_id, staff_name, role, department, work_date, status,
                        check_in_ist, check_in_lat, check_in_lng, check_in_distance_m,
                        face_verified, shift_name, overtime_minutes, updated_at_ist
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?)
                    """,
                    (uid_val, lid_val, name_val, role_val, dept_val, today_iso, punch_status,
                     ts_ist, lat, lng, dist_rounded, face_verified_flag, eff_shift_today, ts_ist),
                )
        else:
            if not existing or not existing[2]:
                yest_iso = (now_dt.date() - timedelta(days=1)).strftime("%Y-%m-%d")
                yest_row = conn.execute(
                    """
                    SELECT id, status, check_in_ist, check_out_ist, is_override, face_verified, shift_name, work_date
                    FROM staff_attendance
                    WHERE user_id = ? AND work_date = ? AND check_in_ist != '' AND check_out_ist = ''
                    """,
                    (uid_val, yest_iso),
                ).fetchone()
                if yest_row:
                    existing = yest_row
                    target_work_date = yest_iso
            if not existing or not existing[2]:
                conn.rollback()
                return jsonify({"error": "Please Check In first before Checking Out."}), 400
            if existing[3]:
                conn.rollback()
                return jsonify({"error": f"Already checked out today at {existing[3]}."}), 400
            final_fv = 1 if (face_verified_flag == 1 or bool(existing[5])) else 0
            rec_shift = (existing[6] or "").strip() or _get_effective_shift(actor.get("shift"), target_work_date, cfg)
            overtime_mins = _compute_overtime_minutes(target_work_date, rec_shift, now_dt, cfg)
            conn.execute(
                """
                UPDATE staff_attendance
                SET check_out_ist = ?, check_out_lat = ?, check_out_lng = ?, check_out_distance_m = ?,
                    face_verified = ?, shift_name = ?, overtime_minutes = ?, updated_at_ist = ?
                WHERE id = ?
                """,
                (ts_ist, lat, lng, dist_rounded, final_fv, rec_shift, overtime_mins, ts_ist, existing[0]),
            )

        updated_row = conn.execute(
            """
            SELECT id, user_id, login_id, staff_name, role, department, work_date, status,
                   check_in_ist, check_in_lat, check_in_lng, check_in_distance_m,
                   check_out_ist, check_out_lat, check_out_lng, check_out_distance_m,
                   is_override, override_remark, override_by, override_at_ist, updated_at_ist,
                   face_verified, shift_name, overtime_minutes
            FROM staff_attendance
            WHERE user_id = ? AND work_date = ?
            """,
            (uid_val, target_work_date),
        ).fetchone()
        conn.commit()

    rec = _row_to_attendance(updated_row)
    dist_txt = f"{int(round(dist_m))} m from plant" if dist_m is not None else "GPS logged"
    fv_txt = " · Face Verified" if face_verified_flag else ""
    data.setdefault("audit", []).insert(0, {
        "id": f"att_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{name_val} ({role_val})",
        "action": "GPS Check-In" if action == "in" else "GPS Check-Out",
        "shop": dept_val,
        "ref": today_iso,
        "detail": f"{rec['status']} · {dist_txt}{fv_txt}",
    })
    data["audit"] = data["audit"][:350]
    save_doc("ppc/state", data)

    can_view_all = _can_view_all_attendance(data, actor)
    on_duty, total_st = _get_attendance_quick_counts(data) if can_view_all else (0, 0)
    return jsonify({
        "ok": True,
        "action": action,
        "record": rec,
        "shiftName": rec.get("shift_name") or eff_shift_today,
        "overtimeMinutes": int(rec.get("overtime_minutes") or overtime_mins),
        "faceVerified": bool(face_verified_flag),
        "distanceMeters": int(round(dist_m)) if dist_m is not None else None,
        "onDutyToday": on_duty,
        "totalStaff": total_st,
    })

@app.route("/api/attendance/shift/select", methods=["POST"])
@require_module("staff_attendance")
def api_attendance_shift_select():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    body = request.get_json(silent=True) or {}
    req_shift = _normalize_base_shift(body.get("shift"))
    reason = str(body.get("reason") or "").strip()[:240]
    now_dt = now_ist()
    today_iso = now_dt.strftime("%Y-%m-%d")
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M %p IST")

    uid = str(actor.get("id", "")).strip()
    target_u = next((u for u in (data.get("users") or []) if str(u.get("id", "")) == uid), None)
    if not target_u:
        return jsonify({"error": "User record not found."}), 404

    cfg = _get_attendance_config()
    ctrl = _get_user_shift_control(target_u, today_iso, cfg)
    allow_days = ctrl["allowDays"]
    if ctrl["shiftSelected"] and req_shift == ctrl["currentShift"]:
        return jsonify({"error": f"You are already assigned to Shift {req_shift}."}), 400

    if not ctrl["shiftSelected"] or ctrl["canDirectChange"]:
        mode = "selected" if not ctrl["shiftSelected"] else "changed"
        target_u["shift"] = req_shift
        target_u["shiftSelected"] = True
        target_u["shiftChangedAtIso"] = today_iso
        target_u.pop("pendingShiftRequest", None)
        data.setdefault("audit", []).insert(0, {
            "id": f"shsel_{int(time.time()*1000)}",
            "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
            "by": f"{target_u.get('name') or target_u.get('loginId')} ({target_u.get('role')})",
            "action": "Shift Selected" if mode == "selected" else "Shift Changed",
            "shop": _staff_department_label(target_u),
            "ref": f"Shift {req_shift}",
            "detail": f"Shift set to {req_shift} ({allow_days}-day self-change interval starts {today_iso})",
        })
        data["audit"] = data["audit"][:350]
        save_doc("ppc/state", data)
        return jsonify({
            "ok": True,
            "mode": mode,
            "shift": req_shift,
            "myShiftControl": _get_user_shift_control(target_u, today_iso, cfg),
        })

    target_u["pendingShiftRequest"] = {
        "requestedShift": req_shift,
        "currentShift": ctrl["currentShift"],
        "reason": reason,
        "requestedAtIst": ts_ist,
        "daysSinceLast": ctrl["daysSinceChange"],
    }
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_shreq_{int(time.time()*1000)}",
        "type": "update",
        "title": "Shift Change Approval Needed",
        "detail": f"{target_u.get('name') or 'Staff'} requested Shift {ctrl['currentShift']} -> Shift {req_shift} (within {allow_days} days).",
        "roles": ["admin"],
        "by": str(target_u.get("name") or "Staff"),
        "byId": uid,
        "at": now_dt.strftime("%I:%M %p"),
        "date": today_iso,
        "readBy": [uid],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)
    return jsonify({
        "ok": True,
        "mode": "pending_approval",
        "shift": ctrl["currentShift"],
        "requestedShift": req_shift,
        "daysRemaining": ctrl["daysRemaining"],
        "myShiftControl": _get_user_shift_control(target_u, today_iso, cfg),
    })


@app.route("/api/attendance/shift/review", methods=["POST"])
@require_module("staff_attendance")
def api_attendance_shift_review():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not (actor.get("role") == "admin" or _user_has_perm(data, actor, "approveShiftChanges") or _user_has_perm(data, actor, "reviewRequests")):
        return jsonify({"error": "You do not have permission to approve or reject early shift changes."}), 403
    body = request.get_json(silent=True) or {}
    target_uid = str(body.get("userId") or "").strip()
    decision = str(body.get("decision") or "").strip().lower()
    remark = str(body.get("remark") or "").strip()[:240]
    if decision not in ("approve", "reject"):
        return jsonify({"error": "Decision must be 'approve' or 'reject'."}), 400

    target_u = next((u for u in (data.get("users") or []) if str(u.get("id", "")) == target_uid), None)
    if not target_u or not isinstance(target_u.get("pendingShiftRequest"), dict):
        return jsonify({"error": "No pending shift change request found for this user."}), 404

    pr = target_u["pendingShiftRequest"]
    req_shift = _normalize_base_shift(pr.get("requestedShift"))
    now_dt = now_ist()
    today_iso = now_dt.strftime("%Y-%m-%d")
    reviewer = str(actor.get("name") or "Admin")

    if decision == "approve":
        target_u["shift"] = req_shift
        target_u["shiftSelected"] = True
        target_u["shiftChangedAtIso"] = today_iso
        target_u.pop("pendingShiftRequest", None)
        title = "Shift Change Approved"
        detail = f"Your shift has been updated to Shift {req_shift} by {reviewer}." + (f" ({remark})" if remark else "")
    else:
        target_u.pop("pendingShiftRequest", None)
        title = "Shift Change Rejected"
        detail = f"Your request for Shift {req_shift} was not approved by {reviewer}." + (f" ({remark})" if remark else "")

    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_shrev_{int(time.time()*1000)}",
        "type": "verify" if decision == "approve" else "update",
        "title": title,
        "detail": detail,
        "roles": None,
        "targetUserId": target_uid,
        "by": reviewer,
        "byId": str(actor.get("id", "")),
        "at": now_dt.strftime("%I:%M %p"),
        "date": today_iso,
        "readBy": [],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)
    return jsonify({"ok": True, "decision": decision, "shift": target_u.get("shift")})




@app.route("/api/attendance/shifts/rotate", methods=["POST"])
@require_module("staff_attendance")
def api_attendance_rotate_shifts():
    """Admin/Manager control to manually rotate Shift A <-> Shift B or update 15-day rotation schedule."""
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _is_admin_or_manager_role(data, actor):
        return jsonify({"error": "Only Admin or Manager can rotate plant shifts."}), 403

    body = request.get_json(silent=True) or {}
    raw_cfg = get_module_config("staff_attendance")
    if body.get("rotateNow"):
        raw_cfg["shiftRotationCycleOffset"] = int(raw_cfg.get("shiftRotationCycleOffset", 0) or 0) + 1
    if body.get("shiftRotationStartDate") and re.fullmatch(r"\d{4}-\d{2}-\d{2}", str(body.get("shiftRotationStartDate")).strip()):
        raw_cfg["shiftRotationStartDate"] = str(body.get("shiftRotationStartDate")).strip()
    if body.get("shiftRotationDays") is not None:
        try:
            raw_cfg["shiftRotationDays"] = max(1, min(60, int(body.get("shiftRotationDays"))))
        except Exception:
            pass

    now_dt = now_ist()
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    actor_name = str(actor.get("name") or actor.get("loginId") or "Admin").strip()
    with get_conn() as conn:
        conn.execute(
            "UPDATE module_settings SET config_json = ?, updated_by = ?, updated_at_ist = ? WHERE module_key = 'staff_attendance'",
            (json.dumps(raw_cfg, separators=(",", ":")), actor_name, ts_ist),
        )
        conn.commit()

    data.setdefault("audit", []).insert(0, {
        "id": f"shrot_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor_name} ({actor.get('role', '')})",
        "action": "Shift Rotation Updated",
        "shop": "Attendance",
        "ref": f"{raw_cfg.get('shiftRotationDays', 15)}-Day Cycle",
        "detail": "Swapped Shift A <-> B" if body.get("rotateNow") else f"Start: {raw_cfg.get('shiftRotationStartDate', '')}",
    })
    data["audit"] = data["audit"][:350]
    save_doc("ppc/state", data)
    return jsonify({"ok": True, "config": _get_attendance_config()})


@app.route("/api/attendance/override", methods=["POST"])
@require_module("staff_attendance")
def api_attendance_override():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can manually override staff attendance."}), 403

    body = request.get_json(silent=True) or {}
    target_uid = str(body.get("user_id", "")).strip()
    work_date = str(body.get("work_date", now_ist().strftime("%Y-%m-%d"))).strip()
    new_status = str(body.get("status", "")).strip()
    remark = str(body.get("remark", "")).strip()[:300]
    check_in_in = str(body.get("check_in_ist", "")).strip()[:40]
    check_out_in = str(body.get("check_out_ist", "")).strip()[:40]

    if not target_uid:
        return jsonify({"error": "Select a staff member."}), 400
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", work_date):
        return jsonify({"error": "Invalid date format. Use YYYY-MM-DD."}), 400
    if new_status not in ATTENDANCE_STATUSES:
        return jsonify({"error": f"Status must be one of: {', '.join(ATTENDANCE_STATUSES)}."}), 400
    if len(remark) < 3:
        return jsonify({"error": "Mandatory remark (at least 3 characters) is required for Admin override."}), 400

    staff_list = _get_plant_staff_list(data)
    target = next((s for s in staff_list if s["user_id"] == target_uid), None)
    if not target:
        return jsonify({"error": "Active plant staff member not found."}), 404

    now_dt = now_ist()
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    admin_name = str(actor.get("name") or actor.get("loginId") or "Admin").strip()

    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        existing = conn.execute(
            """
            SELECT id, status, check_in_ist, check_out_ist
            FROM staff_attendance
            WHERE user_id = ? AND work_date = ?
            """,
            (target_uid, work_date),
        ).fetchone()
        old_status = existing[1] if existing else "No Punch"
        final_in = check_in_in if check_in_in else (existing[2] if existing else "")
        final_out = check_out_in if check_out_in else (existing[3] if existing else "")

        if existing:
            conn.execute(
                """
                UPDATE staff_attendance
                SET staff_name = ?, role = ?, department = ?, status = ?,
                    check_in_ist = ?, check_out_ist = ?,
                    is_override = 1, override_remark = ?, override_by = ?, override_at_ist = ?,
                    updated_at_ist = ?
                WHERE id = ?
                """,
                (
                    target["staff_name"], target["role"], target["department"], new_status,
                    final_in, final_out, remark, admin_name, ts_ist, ts_ist, existing[0],
                ),
            )
        else:
            conn.execute(
                """
                INSERT INTO staff_attendance (
                    user_id, login_id, staff_name, role, department, work_date, status,
                    check_in_ist, check_out_ist,
                    is_override, override_remark, override_by, override_at_ist, updated_at_ist
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, 1, ?, ?, ?, ?)
                """,
                (
                    target["user_id"], target["login_id"], target["staff_name"], target["role"],
                    target["department"], work_date, new_status, final_in, final_out,
                    remark, admin_name, ts_ist, ts_ist,
                ),
            )

        conn.execute(
            """
            INSERT INTO staff_attendance_audit (
                user_id, staff_name, work_date, old_status, new_status, remark, admin_name, timestamp_ist
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (target_uid, target["staff_name"], work_date, old_status, new_status, remark, admin_name, ts_ist),
        )
        conn.execute(
            "DELETE FROM staff_attendance_audit WHERE id NOT IN (SELECT id FROM staff_attendance_audit ORDER BY id DESC LIMIT 300)"
        )
        updated_row = conn.execute(
            """
            SELECT id, user_id, login_id, staff_name, role, department, work_date, status,
                   check_in_ist, check_in_lat, check_in_lng, check_in_distance_m,
                   check_out_ist, check_out_lat, check_out_lng, check_out_distance_m,
                   is_override, override_remark, override_by, override_at_ist, updated_at_ist,
                   face_verified, shift_name, overtime_minutes
            FROM staff_attendance
            WHERE user_id = ? AND work_date = ?
            """,
            (target_uid, work_date),
        ).fetchone()
        conn.commit()

    rec = _row_to_attendance(updated_row)
    data.setdefault("audit", []).insert(0, {
        "id": f"attov_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{admin_name} (admin)",
        "action": "Attendance Override",
        "shop": target["department"],
        "ref": f"{target['staff_name']} ({work_date})",
        "detail": f"{old_status} -> {new_status} | {remark}",
    })
    data["audit"] = data["audit"][:350]
    save_doc("ppc/state", data)

    on_duty, total_st = _get_attendance_quick_counts(data)
    return jsonify({
        "ok": True,
        "record": rec,
        "audit": _get_attendance_audit_log(50),
        "onDutyToday": on_duty,
        "totalStaff": total_st,
    })


@app.route("/api/attendance/export.csv", methods=["GET"])
@require_module("staff_attendance")
def api_attendance_export_csv():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    if not _can_view_all_attendance(data, actor):
        return jsonify({"error": "Only Manager, Incharge, or Admin can view all staff attendance"}), 403

    now_dt = now_ist()
    today_iso = now_dt.strftime("%Y-%m-%d")
    now_hhmm = now_dt.strftime("%H:%M")
    month_str = str(request.args.get("month", now_dt.strftime("%Y-%m")) or now_dt.strftime("%Y-%m")).strip()
    if not re.fullmatch(r"\d{4}-(0[1-9]|1[0-2])", month_str):
        return jsonify({"error": "Invalid month format. Use YYYY-MM."}), 400

    year = int(month_str[:4])
    month = int(month_str[5:7])
    days_in_month = calendar.monthrange(year, month)[1]
    cfg = _get_attendance_config()
    staff = _get_plant_staff_list(data)
    staff.sort(key=lambda x: (x["department"], x["staff_name"]))

    start_date = f"{month_str}-01"
    end_date = f"{month_str}-{days_in_month:02d}"

    with get_conn() as conn:
        rows = conn.execute(
            """
            SELECT user_id, work_date, status, is_override, check_in_ist, check_out_ist, override_remark, overtime_minutes
            FROM staff_attendance
            WHERE work_date >= ? AND work_date <= ?
            """,
            (start_date, end_date),
        ).fetchall()

    rec_map = {}
    for r in rows:
        rec_map[(r[0], r[1])] = {
            "status": r[2],
            "is_override": bool(r[3]),
            "check_in_ist": r[4] or "",
            "check_out_ist": r[5] or "",
            "override_remark": r[6] or "",
            "overtime_minutes": int(r[7] or 0),
        }

    buf = io.StringIO()
    writer = csv.writer(buf)
    day_cols = []
    date_list = []
    for d in range(1, days_in_month + 1):
        iso = f"{month_str}-{d:02d}"
        dt_obj = datetime(year, month, d)
        wd_lbl = dt_obj.strftime("%a")
        date_list.append((iso, dt_obj.weekday() == 6))
        day_cols.append(f"{d:02d}-{wd_lbl}")

    writer.writerow(
        ["Staff Name", "User ID", "Role", "Department"]
        + day_cols
        + ["Present", "Late", "Half-Day", "On Leave", "Absent", "Overrides", "Total OT (hrs)"]
    )

    for st_u in staff:
        cnt_p = cnt_l = cnt_hd = cnt_ol = cnt_ab = cnt_ov = cnt_ot = 0
        cells = []
        for iso, is_sun in date_list:
            rec = rec_map.get((st_u["user_id"], iso))
            if rec:
                sv = rec["status"]
                cnt_ot += int(rec.get("overtime_minutes") or 0)
                if rec["is_override"]:
                    cnt_ov += 1
                if sv == "Present":
                    cnt_p += 1
                elif sv == "Late":
                    cnt_l += 1
                elif sv == "Half-Day":
                    cnt_hd += 1
                elif sv == "On Leave":
                    cnt_ol += 1
                elif sv == "Absent":
                    cnt_ab += 1
                cells.append(f"{sv}*" if rec["is_override"] else sv)
            else:
                if is_sun:
                    cells.append("Sunday")
                elif iso > today_iso:
                    cells.append("-")
                elif iso < today_iso or now_hhmm >= cfg["cutoffTimeIst"]:
                    cnt_ab += 1
                    cells.append("Absent")
                else:
                    cells.append("Pending")
        writer.writerow(
            [_csv_safe(st_u["staff_name"]), _csv_safe(st_u["login_id"]), _csv_safe(st_u["role"]), _csv_safe(st_u["department"])]
            + [_csv_safe(c) for c in cells]
            + [cnt_p, cnt_l, cnt_hd, cnt_ol, cnt_ab, cnt_ov, round(cnt_ot / 60.0, 2)]
        )

    csv_text = "\ufeff" + buf.getvalue()
    return Response(
        csv_text,
        mimetype="text/csv; charset=utf-8",
        headers={"Content-Disposition": f"attachment; filename=triveni-staff-attendance-{month_str}.csv"},
    )


# ---------------- STAFF LEAVE APPLICATION & APPROVAL (PLANT STAFF ONLY) ----------------

def _is_admin_or_manager_role(data, user):
    """Strictly match Admin and Manager roles (including custom names like Plant Manager / Production Manager)."""
    if not isinstance(user, dict):
        return False
    r_key = str(user.get("role", "") or "").strip().lower()
    if r_key in ("admin", "manager", "plant_manager", "production_manager"):
        return True
    if "admin" in r_key or "manager" in r_key:
        return True
    roles = (data.get("roles") or DEFAULT_ROLES) if isinstance(data, dict) else DEFAULT_ROLES
    r_obj = next((r for r in roles if isinstance(r, dict) and str(r.get("key", "")).strip().lower() == r_key), None)
    if r_obj:
        r_name = str(r_obj.get("name", "") or "").strip().lower()
        if "admin" in r_name or "manager" in r_name:
            return True
    return False


def _get_admin_manager_role_keys(data):
    keys = {"admin", "manager"}
    roles = (data.get("roles") or DEFAULT_ROLES) if isinstance(data, dict) else DEFAULT_ROLES
    for r in roles:
        if not isinstance(r, dict):
            continue
        rk = str(r.get("key", "") or "").strip().lower()
        rn = str(r.get("name", "") or "").strip().lower()
        if rk and ("admin" in rk or "manager" in rk or "admin" in rn or "manager" in rn):
            keys.add(rk)
    return sorted(keys)


def _get_leave_approvers_list(data):
    """Return ONLY active, approved users with Admin or Manager role."""
    out = []
    for u in (data.get("users") or []):
        if not isinstance(u, dict) or u.get("blocked") or u.get("pending"):
            continue
        if not _is_admin_or_manager_role(data, u):
            continue
        out.append({
            "id": str(u.get("id", "")).strip(),
            "login_id": str(u.get("loginId", "")).strip(),
            "name": str(u.get("name", "") or u.get("loginId", "")).strip(),
            "role": str(u.get("role", "")).strip(),
            "designation": str(u.get("designation", "") or u.get("responsibility", "")).strip(),
            "department": _staff_department_label(u),
        })
    out.sort(key=lambda x: (0 if "manager" in x["role"].lower() else 1, x["name"].lower()))
    return out


def _can_review_leaves(data, actor):
    return _is_admin_or_manager_role(data, actor)


def _get_pending_leaves_count():
    with get_conn() as conn:
        row = conn.execute("SELECT COUNT(*) FROM staff_leaves WHERE status = 'Pending'").fetchone()
    return int(row[0]) if row else 0


def _leave_require_reason():
    cfg = get_module_config("staff_leave")
    return bool(cfg.get("requireReason", True))


def _row_to_leave(r):
    td = float(r[7] or 0)
    td_fmt = int(td) if abs(td - int(td)) < 1e-6 else round(td, 1)
    return {
        "id": r[0],
        "staff_id": r[1],
        "staff_name": r[2],
        "department": r[3] or "Plant Management",
        "leave_type": r[4],
        "from_date": r[5],
        "to_date": r[6],
        "total_days": td_fmt,
        "reason": r[8] or "",
        "status": r[9],
        "reviewed_by": r[10] or "",
        "review_remarks": r[11] or "",
        "created_at_ist": r[12] or "",
        "reviewed_at_ist": r[13] or "",
        "approver_id": (r[14] or "") if len(r) > 14 else "",
        "approver_name": (r[15] or "") if len(r) > 15 else "",
    }


def _send_approvers_telegram_leave_alert(data, title, detail, actor_name="", preferred_approver_id=""):
    """Send Telegram leave request alerts ONLY to private Telegram chats of Admin/Manager approvers."""
    if not is_module_enabled("telegram_module_alerts"):
        return False
    cfg = get_module_config("telegram_module_alerts")
    if cfg.get("notifyLeave", True) is False:
        return False
    token, _ = _get_telegram_config()
    if not token:
        return False
    approvers = [
        u for u in (data.get("users") or [])
        if isinstance(u, dict) and not u.get("blocked") and not u.get("pending") and _is_admin_or_manager_role(data, u)
    ]
    if preferred_approver_id:
        exact = [u for u in approvers if str(u.get("id", "")).strip() == str(preferred_approver_id).strip()]
        if exact:
            approvers = exact
    sent_any = False
    seen_chats = set()
    msg = _format_group_msg(title, detail, actor_name, "update")
    for u in approvers:
        chat_id = str(u.get("telegramChatId", "")).strip()
        lid = str(u.get("loginId", "")).strip().lower()
        if not _is_private_chat_id(chat_id) and lid:
            chat_id = get_tg_link(lid)
        if _is_private_chat_id(chat_id) and chat_id not in seen_chats:
            seen_chats.add(chat_id)
            _send_telegram_async(token, chat_id, msg)
            sent_any = True
    return sent_any


def _send_applicant_telegram_leave_alert(data, staff_id, title, detail, actor_name=""):
    """Send Telegram alert to applicant's private chat (if linked) when telegram_module_alerts is ON."""
    if not is_module_enabled("telegram_module_alerts"):
        return False
    cfg = get_module_config("telegram_module_alerts")
    if cfg.get("notifyLeave", True) is False:
        return False
    token, _ = _get_telegram_config()
    if not token:
        return False
    applicant = next(
        (u for u in (data.get("users") or []) if isinstance(u, dict) and str(u.get("id", "")) == str(staff_id)),
        None,
    )
    if not applicant:
        return False
    chat_id = str(applicant.get("telegramChatId", "")).strip()
    lid = str(applicant.get("loginId", "")).strip().lower()
    if not _is_private_chat_id(chat_id) and lid:
        chat_id = get_tg_link(lid)
    if not _is_private_chat_id(chat_id):
        return False
    msg = _format_group_msg(title, detail, actor_name, "update")
    _send_telegram_async(token, chat_id, msg)
    return True


def _sync_approved_leave_to_attendance(data, leave_rec, reviewer_name):
    """Safely mark approved leave dates as 'On Leave' in staff_attendance ONLY if staff_attendance is enabled."""
    if not is_module_enabled("staff_attendance"):
        return False, []

    try:
        d_from = datetime.strptime(leave_rec["from_date"], "%Y-%m-%d").date()
        d_to = datetime.strptime(leave_rec["to_date"], "%Y-%m-%d").date()
    except Exception:
        return False, []

    if d_to < d_from:
        return False, []

    staff_list = _get_plant_staff_list(data)
    st_u = next((s for s in staff_list if s["user_id"] == leave_rec["staff_id"]), None)
    login_id = st_u["login_id"] if st_u else ""
    role_val = st_u["role"] if st_u else ""
    dept_val = st_u["department"] if st_u else (leave_rec.get("department") or "Plant Management")
    staff_name = st_u["staff_name"] if st_u else leave_rec["staff_name"]

    ts_ist = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p IST")
    remark = f"Approved {leave_rec['leave_type']} Leave (#{leave_rec['id']})"
    if leave_rec.get("review_remarks"):
        remark = f"{remark} — {leave_rec['review_remarks']}"[:280]

    synced_dates = []
    cur_d = d_from
    try:
        with get_conn() as conn:
            conn.execute("BEGIN IMMEDIATE")
            while cur_d <= d_to and len(synced_dates) < 90:
                iso = cur_d.strftime("%Y-%m-%d")
                existing = conn.execute(
                    "SELECT id FROM staff_attendance WHERE user_id = ? AND work_date = ?",
                    (leave_rec["staff_id"], iso),
                ).fetchone()
                if existing:
                    conn.execute(
                        """
                        UPDATE staff_attendance
                        SET staff_name = ?, role = ?, department = ?, status = 'On Leave',
                            override_remark = ?, override_by = ?, override_at_ist = ?, updated_at_ist = ?
                        WHERE id = ?
                        """,
                        (staff_name, role_val, dept_val, remark, reviewer_name, ts_ist, ts_ist, existing[0]),
                    )
                else:
                    conn.execute(
                        """
                        INSERT INTO staff_attendance (
                            user_id, login_id, staff_name, role, department, work_date, status,
                            is_override, override_remark, override_by, override_at_ist, updated_at_ist
                        ) VALUES (?, ?, ?, ?, ?, ?, 'On Leave', 0, ?, ?, ?, ?)
                        """,
                        (leave_rec["staff_id"], login_id, staff_name, role_val, dept_val, iso,
                         remark, reviewer_name, ts_ist, ts_ist),
                    )
                synced_dates.append(iso)
                cur_d += timedelta(days=1)
            conn.commit()
    except Exception:
        return False, []
    return True, synced_dates


@app.route("/api/leaves", methods=["GET"])
@require_module("staff_leave")
def api_list_leaves():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    my_uid = str(actor.get("id", "")).strip()
    can_review = _can_review_leaves(data, actor)
    view_mode = str(request.args.get("view", "") or "").strip().lower()
    if view_mode in ("queue", "all") and not can_review:
        return jsonify({"error": "Only Manager or Admin can approve leaves"}), 403

    with get_conn() as conn:
        my_rows = conn.execute(
            """
            SELECT id, staff_id, staff_name, department, leave_type, from_date, to_date,
                   total_days, reason, status, reviewed_by, review_remarks, created_at_ist, reviewed_at_ist,
                   approver_id, approver_name
            FROM staff_leaves
            WHERE staff_id = ?
            ORDER BY id DESC LIMIT 120
            """,
            (my_uid,),
        ).fetchall()
        all_rows = []
        if can_review:
            all_rows = conn.execute(
                """
                SELECT id, staff_id, staff_name, department, leave_type, from_date, to_date,
                       total_days, reason, status, reviewed_by, review_remarks, created_at_ist, reviewed_at_ist,
                       approver_id, approver_name
                FROM staff_leaves
                ORDER BY CASE status WHEN 'Pending' THEN 0 ELSE 1 END, id DESC LIMIT 250
                """
            ).fetchall()

    my_leaves = [_row_to_leave(r) for r in my_rows]
    all_leaves = [_row_to_leave(r) for r in all_rows] if can_review else []
    pending_leaves = [lv for lv in all_leaves if lv["status"] == "Pending"] if can_review else []

    return jsonify({
        "ok": True,
        "canApprove": can_review,
        "requireReason": _leave_require_reason(),
        "attendanceEnabled": is_module_enabled("staff_attendance"),
        "pendingCount": len(pending_leaves) if can_review else 0,
        "approvers": _get_leave_approvers_list(data),
        "departments": list(STAFF_DEPARTMENTS),
        "myLeaves": my_leaves,
        "pendingLeaves": pending_leaves,
        "allLeaves": all_leaves,
    })


@app.route("/api/leaves/queue", methods=["GET"])
@require_module("staff_leave")
def api_leaves_queue():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    if not _can_review_leaves(data, actor):
        return jsonify({"error": "Only Manager or Admin can approve leaves"}), 403
    with get_conn() as conn:
        rows = conn.execute(
            """
            SELECT id, staff_id, staff_name, department, leave_type, from_date, to_date,
                   total_days, reason, status, reviewed_by, review_remarks, created_at_ist, reviewed_at_ist,
                   approver_id, approver_name
            FROM staff_leaves
            WHERE status = 'Pending'
            ORDER BY id DESC LIMIT 250
            """
        ).fetchall()
    pending_leaves = [_row_to_leave(r) for r in rows]
    return jsonify({"ok": True, "pendingCount": len(pending_leaves), "pendingLeaves": pending_leaves})


@app.route("/api/leaves", methods=["POST"])
@require_module("staff_leave")
def api_apply_leave():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    leave_type = str(body.get("leave_type", "Casual")).strip()
    from_date = str(body.get("from_date", "")).strip()
    to_date = str(body.get("to_date", "")).strip()
    reason = str(body.get("reason", "")).strip()[:500]
    approver_id = str(body.get("approver_id", "")).strip()[:80]
    approver_name = ""
    if approver_id:
        approvers = _get_leave_approvers_list(data)
        matched_app = next((a for a in approvers if a["id"] == approver_id), None)
        if not matched_app:
            return jsonify({"error": "Leave approver must be an active Admin or Manager."}), 400
        approver_name = matched_app["name"]

    if leave_type not in LEAVE_TYPES:
        return jsonify({"error": f"Leave type must be one of: {', '.join(LEAVE_TYPES)}."}), 400
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", from_date):
        return jsonify({"error": "Select a valid From Date (YYYY-MM-DD)."}), 400

    if leave_type == "Half-Day":
        to_date = from_date
        total_days = 0.5
    else:
        if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", to_date):
            return jsonify({"error": "Select a valid To Date (YYYY-MM-DD)."}), 400
        try:
            d1 = datetime.strptime(from_date, "%Y-%m-%d").date()
            d2 = datetime.strptime(to_date, "%Y-%m-%d").date()
        except Exception:
            return jsonify({"error": "Invalid calendar date selected."}), 400
        if d2 < d1:
            return jsonify({"error": "To Date cannot be earlier than From Date."}), 400
        span = (d2 - d1).days + 1
        if span > 60:
            return jsonify({"error": "Single leave application cannot exceed 60 days."}), 400
        total_days = float(span)

    if _leave_require_reason() and len(reason) < 3:
        return jsonify({"error": "Please enter a brief reason for your leave (min 3 characters)."}), 400

    staff_id = str(actor.get("id", "")).strip()
    staff_name = str(actor.get("name") or actor.get("loginId") or "Staff").strip()
    department = _staff_department_label(actor)
    now_dt = now_ist()
    created_at_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")

    with get_conn() as conn:
        overlap = conn.execute(
            """
            SELECT id, status, from_date, to_date
            FROM staff_leaves
            WHERE staff_id = ? AND status IN ('Pending', 'Approved')
              AND NOT (to_date < ? OR from_date > ?)
            LIMIT 1
            """,
            (staff_id, from_date, to_date),
        ).fetchone()
        if overlap:
            return jsonify({
                "error": f"You already have a {overlap[1]} leave (#{overlap[0]}: {overlap[2]} to {overlap[3]}) overlapping these dates."
            }), 400

        cur = conn.execute(
            """
            INSERT INTO staff_leaves (
                staff_id, staff_name, department, leave_type, from_date, to_date,
                total_days, reason, status, reviewed_by, review_remarks, created_at_ist, reviewed_at_ist,
                approver_id, approver_name
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'Pending', '', '', ?, '', ?, ?)
            """,
            (staff_id, staff_name, department, leave_type, from_date, to_date, total_days, reason, created_at_ist, approver_id, approver_name),
        )
        new_id = cur.lastrowid
        row = conn.execute(
            """
            SELECT id, staff_id, staff_name, department, leave_type, from_date, to_date,
                   total_days, reason, status, reviewed_by, review_remarks, created_at_ist, reviewed_at_ist,
                   approver_id, approver_name
            FROM staff_leaves WHERE id = ?
            """,
            (new_id,),
        ).fetchone()
        conn.commit()

    leave_rec = _row_to_leave(row)
    date_lbl = from_date if from_date == to_date else f"{from_date} to {to_date}"
    days_lbl = "0.5 day" if leave_rec["total_days"] == 0.5 else f"{leave_rec['total_days']} day{'s' if leave_rec['total_days'] != 1 else ''}"

    data.setdefault("audit", []).insert(0, {
        "id": f"lv_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{staff_name} ({actor.get('role', '')})",
        "action": "Leave Applied",
        "shop": department,
        "ref": f"#{new_id} · {leave_type}",
        "detail": f"{date_lbl} ({days_lbl})",
    })
    data["audit"] = data["audit"][:350]
    approver_roles = _get_admin_manager_role_keys(data)
    lv_notif = {
        "id": f"nf_lv_{int(time.time()*1000)}",
        "type": "leave_req",
        "title": f"Leave Request #{new_id} ({leave_type})",
        "detail": f"{staff_name} ({department}) · {date_lbl} ({days_lbl})" + (f" · Approver: {approver_name}" if approver_name else "") + f"\nReason: {reason or '—'}",
        "roles": approver_roles,
        "by": staff_name,
        "byId": staff_id,
        "at": now_dt.strftime("%I:%M %p"),
        "date": now_dt.strftime("%Y-%m-%d"),
        "readBy": [staff_id],
    }
    if approver_id:
        lv_notif["targetUserId"] = approver_id
    data.setdefault("notifications", []).insert(0, lv_notif)
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)

    tg_detail = (
        f"Leave #{new_id} | {leave_type} ({days_lbl})\n"
        f"Staff: {staff_name} ({department})\n"
        + (f"Approver: {approver_name}\n" if approver_name else "")
        + f"Dates: {date_lbl}\n"
        + f"Reason: {reason or '—'}"
    )
    tg_sent = _send_approvers_telegram_leave_alert(
        data,
        "New Staff Leave Request",
        tg_detail,
        actor_name=staff_name,
        preferred_approver_id=approver_id,
    )

    return jsonify({
        "ok": True,
        "leave": leave_rec,
        "pendingCount": _get_pending_leaves_count() if _can_review_leaves(data, actor) else 0,
        "telegramSent": tg_sent,
    }), 201


@app.route("/api/leaves/<int:leave_id>/review", methods=["POST"])
@require_module("staff_leave")
def api_review_leave(leave_id):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    if not _can_review_leaves(data, actor):
        return jsonify({"error": "Only Manager or Admin can approve leaves"}), 403

    body = request.get_json(silent=True) or {}
    raw_dec = str(body.get("status") or body.get("decision") or "").strip().lower()
    if raw_dec in ("approve", "approved"):
        new_status = "Approved"
    elif raw_dec in ("reject", "rejected"):
        new_status = "Rejected"
    else:
        return jsonify({"error": "Decision must be Approved or Rejected."}), 400

    remarks = str(body.get("review_remarks", "")).strip()[:400]
    if new_status == "Rejected" and len(remarks) < 3:
        return jsonify({"error": "Remarks (at least 3 characters) are required when rejecting a leave."}), 400

    now_dt = now_ist()
    reviewed_at_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    reviewer_name = str(actor.get("name") or actor.get("loginId") or "Manager").strip()

    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute(
            """
            SELECT id, staff_id, staff_name, department, leave_type, from_date, to_date,
                   total_days, reason, status, reviewed_by, review_remarks, created_at_ist, reviewed_at_ist
            FROM staff_leaves WHERE id = ?
            """,
            (leave_id,),
        ).fetchone()
        if not row:
            conn.rollback()
            return jsonify({"error": "Leave application not found."}), 404
        if row[9] != "Pending":
            conn.rollback()
            return jsonify({"error": f"Leave #{leave_id} is already {row[9]}."}), 400

        conn.execute(
            """
            UPDATE staff_leaves
            SET status = ?, reviewed_by = ?, review_remarks = ?, reviewed_at_ist = ?
            WHERE id = ?
            """,
            (new_status, reviewer_name, remarks, reviewed_at_ist, leave_id),
        )
        updated_row = conn.execute(
            """
            SELECT id, staff_id, staff_name, department, leave_type, from_date, to_date,
                   total_days, reason, status, reviewed_by, review_remarks, created_at_ist, reviewed_at_ist,
                   approver_id, approver_name
            FROM staff_leaves WHERE id = ?
            """,
            (leave_id,),
        ).fetchone()
        conn.commit()

    leave_rec = _row_to_leave(updated_row)

    att_synced = False
    synced_dates = []
    if new_status == "Approved":
        att_synced, synced_dates = _sync_approved_leave_to_attendance(data, leave_rec, reviewer_name)

    date_lbl = leave_rec["from_date"] if leave_rec["from_date"] == leave_rec["to_date"] else f"{leave_rec['from_date']} to {leave_rec['to_date']}"
    days_lbl = "0.5 day" if leave_rec["total_days"] == 0.5 else f"{leave_rec['total_days']} day{'s' if leave_rec['total_days'] != 1 else ''}"

    data.setdefault("audit", []).insert(0, {
        "id": f"lvr_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{reviewer_name} ({actor.get('role', '')})",
        "action": f"Leave {new_status}",
        "shop": leave_rec["department"],
        "ref": f"#{leave_id} · {leave_rec['staff_name']}",
        "detail": f"{leave_rec['leave_type']} ({date_lbl}){' · Attendance synced' if att_synced else ''}",
    })
    data["audit"] = data["audit"][:350]

    notif_detail = f"Your {leave_rec['leave_type']} leave ({date_lbl} · {days_lbl}) was {new_status} by {reviewer_name}."
    if remarks:
        notif_detail += f"\nRemarks: {remarks}"
    if att_synced:
        notif_detail += "\nAttendance automatically marked as On Leave."
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_lvr_{int(time.time()*1000)}",
        "type": "verify" if new_status == "Approved" else "update",
        "title": f"Leave #{leave_id} {new_status}",
        "detail": notif_detail,
        "roles": None,
        "targetUserId": leave_rec["staff_id"],
        "by": reviewer_name,
        "byId": actor.get("id", ""),
        "at": now_dt.strftime("%I:%M %p"),
        "date": now_dt.strftime("%Y-%m-%d"),
        "readBy": [] if leave_rec["staff_id"] != actor.get("id", "") else [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)

    tg_applicant_sent = _send_applicant_telegram_leave_alert(
        data,
        leave_rec["staff_id"],
        f"Leave #{leave_id} {new_status}",
        notif_detail,
        actor_name=reviewer_name,
    )

    return jsonify({
        "ok": True,
        "leave": leave_rec,
        "attendanceSynced": att_synced,
        "syncedDates": synced_dates,
        "telegramSent": tg_applicant_sent,
        "pendingCount": _get_pending_leaves_count(),
    })


# ---------------- SECTION 6A: WIP STAGE HANDOVER (PLANT STAFF ONLY) ----------------

def _get_pending_wip_count():
    with get_conn() as conn:
        row = conn.execute("SELECT COUNT(*) FROM wip_handovers WHERE status = 'Pending'").fetchone()
    return int(row[0]) if row else 0


def _row_to_wip_handover(r):
    return {
        "id": r[0],
        "from_stage": r[1],
        "to_stage": r[2],
        "model_or_batch": r[3],
        "sent_qty": int(r[4] or 0),
        "received_qty": int(r[5] or 0),
        "shop_strength": int(r[6]) if r[6] is not None else None,
        "remarks": r[7] or "",
        "status": r[8],
        "sent_by": r[9] or "",
        "sent_by_id": r[10] or "",
        "sent_at_ist": r[11] or "",
        "confirmed_by": r[12] or "",
        "confirmed_remarks": r[13] or "",
        "confirmed_at_ist": r[14] or "",
        "work_date": r[15] or "",
    }


@app.route("/api/wip-handovers", methods=["GET"])
@require_module("wip_stage_handover")
def api_list_wip_handovers():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    with get_conn() as conn:
        rows = conn.execute(
            """
            SELECT id, from_stage, to_stage, model_or_batch, sent_qty, received_qty,
                   shop_strength, remarks, status, sent_by, sent_by_id, sent_at_ist,
                   confirmed_by, confirmed_remarks, confirmed_at_ist, work_date
            FROM wip_handovers
            ORDER BY CASE status WHEN 'Pending' THEN 0 ELSE 1 END, id DESC
            LIMIT 250
            """
        ).fetchall()

    items = [_row_to_wip_handover(r) for r in rows]
    pending = [h for h in items if h["status"] == "Pending"]
    confirmed = [h for h in items if h["status"] != "Pending"]

    bottlenecks = {}
    for h in pending:
        k = f"{h['from_stage']} → {h['to_stage']}"
        b = bottlenecks.setdefault(k, {"route": k, "from_stage": h["from_stage"], "to_stage": h["to_stage"], "transfers": 0, "units": 0})
        b["transfers"] += 1
        b["units"] += h["sent_qty"]

    return jsonify({
        "ok": True,
        "stages": list(WIP_STAGES),
        "pendingCount": len(pending),
        "pendingUnits": sum(h["sent_qty"] for h in pending),
        "bottlenecks": sorted(bottlenecks.values(), key=lambda x: (-x["units"], -x["transfers"])),
        "pending": pending,
        "confirmed": confirmed,
        "handovers": items,
    })


@app.route("/api/wip-handovers", methods=["POST"])
@require_module("wip_stage_handover")
def api_create_wip_handover():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    from_stage = str(body.get("from_stage", "")).strip()
    to_stage = str(body.get("to_stage", "")).strip()
    model_or_batch = str(body.get("model_or_batch", "")).strip().upper()[:100]
    remarks = str(body.get("remarks", "")).strip()[:400]

    if from_stage not in WIP_STAGES or to_stage not in WIP_STAGES:
        return jsonify({"error": f"Stages must be selected from: {', '.join(WIP_STAGES)}."}), 400
    if from_stage == to_stage:
        return jsonify({"error": "From Stage and To Stage must be different."}), 400
    if not model_or_batch:
        return jsonify({"error": "Enter Model or Batch code for the WIP transfer."}), 400

    try:
        sent_qty = int(body.get("sent_qty", 0))
    except Exception:
        sent_qty = 0
    if sent_qty <= 0 or sent_qty > 50000:
        return jsonify({"error": "Quantity sent must be a positive whole number."}), 400

    raw_strength = body.get("shop_strength", None)
    shop_strength = None
    if raw_strength not in (None, ""):
        s_str = str(raw_strength).strip()
        if not re.fullmatch(r"\d+", s_str):
            return jsonify({"error": "Shop strength must be a number only (no worker names)."}), 400
        shop_strength = int(s_str)
        if shop_strength < 0 or shop_strength > 500:
            return jsonify({"error": "Shop strength must be between 0 and 500."}), 400

    now_dt = now_ist()
    sent_at_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    work_date = now_dt.strftime("%Y-%m-%d")
    sent_by = str(actor.get("name") or actor.get("loginId") or "Supervisor").strip()
    sent_by_id = str(actor.get("id", "")).strip()

    with get_conn() as conn:
        cur = conn.execute(
            """
            INSERT INTO wip_handovers (
                from_stage, to_stage, model_or_batch, sent_qty, received_qty,
                shop_strength, remarks, status, sent_by, sent_by_id, sent_at_ist,
                confirmed_by, confirmed_remarks, confirmed_at_ist, work_date
            ) VALUES (?, ?, ?, ?, 0, ?, ?, 'Pending', ?, ?, ?, '', '', '', ?)
            """,
            (from_stage, to_stage, model_or_batch, sent_qty, shop_strength, remarks, sent_by, sent_by_id, sent_at_ist, work_date),
        )
        new_id = cur.lastrowid
        row = conn.execute(
            """
            SELECT id, from_stage, to_stage, model_or_batch, sent_qty, received_qty,
                   shop_strength, remarks, status, sent_by, sent_by_id, sent_at_ist,
                   confirmed_by, confirmed_remarks, confirmed_at_ist, work_date
            FROM wip_handovers WHERE id = ?
            """,
            (new_id,),
        ).fetchone()
        conn.commit()

    rec = _row_to_wip_handover(row)
    data.setdefault("audit", []).insert(0, {
        "id": f"wip_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{sent_by} ({actor.get('role', '')})",
        "action": "WIP Handover Logged",
        "shop": f"{from_stage} -> {to_stage}",
        "ref": f"#{new_id} · {model_or_batch}",
        "detail": f"Sent {sent_qty} units" + (f" · Strength: {shop_strength}" if shop_strength is not None else ""),
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_wip_{int(time.time()*1000)}",
        "type": "update",
        "title": f"WIP Handover #{new_id}: {from_stage} → {to_stage}",
        "detail": f"{model_or_batch} · {sent_qty} units waiting for receipt confirmation.",
        "roles": None,
        "by": sent_by,
        "byId": sent_by_id,
        "at": now_dt.strftime("%I:%M %p"),
        "date": work_date,
        "readBy": [sent_by_id],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)

    return jsonify({"ok": True, "handover": rec, "pendingCount": _get_pending_wip_count()}), 201


@app.route("/api/wip-handovers/<int:hid>/confirm", methods=["POST"])
@require_module("wip_stage_handover")
def api_confirm_wip_handover(hid):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    try:
        received_qty = int(body.get("received_qty", -1))
    except Exception:
        received_qty = -1
    if received_qty < 0 or received_qty > 50000:
        return jsonify({"error": "Enter a valid non-negative received quantity."}), 400
    conf_remarks = str(body.get("confirmed_remarks", "")).strip()[:400]

    now_dt = now_ist()
    conf_at_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    conf_by = str(actor.get("name") or actor.get("loginId") or "Supervisor").strip()

    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute(
            "SELECT id, from_stage, to_stage, model_or_batch, sent_qty, status FROM wip_handovers WHERE id = ?",
            (hid,),
        ).fetchone()
        if not row:
            conn.rollback()
            return jsonify({"error": "WIP handover not found."}), 404
        if row[5] != "Pending":
            conn.rollback()
            return jsonify({"error": f"Handover #{hid} is already {row[5]}."}), 400

        sent_qty = int(row[4] or 0)
        new_status = "Confirmed" if received_qty == sent_qty else "Discrepancy"
        if new_status == "Discrepancy" and len(conf_remarks) < 2:
            conn.rollback()
            return jsonify({"error": f"Received qty ({received_qty}) differs from sent qty ({sent_qty}). Enter a brief discrepancy remark."}), 400

        conn.execute(
            """
            UPDATE wip_handovers
            SET received_qty = ?, status = ?, confirmed_by = ?, confirmed_remarks = ?, confirmed_at_ist = ?
            WHERE id = ?
            """,
            (received_qty, new_status, conf_by, conf_remarks, conf_at_ist, hid),
        )
        updated = conn.execute(
            """
            SELECT id, from_stage, to_stage, model_or_batch, sent_qty, received_qty,
                   shop_strength, remarks, status, sent_by, sent_by_id, sent_at_ist,
                   confirmed_by, confirmed_remarks, confirmed_at_ist, work_date
            FROM wip_handovers WHERE id = ?
            """,
            (hid,),
        ).fetchone()
        conn.commit()

    rec = _row_to_wip_handover(updated)
    data.setdefault("audit", []).insert(0, {
        "id": f"wipc_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{conf_by} ({actor.get('role', '')})",
        "action": f"WIP {new_status}",
        "shop": f"{rec['from_stage']} -> {rec['to_stage']}",
        "ref": f"#{hid} · {rec['model_or_batch']}",
        "detail": f"Sent {sent_qty} / Recv {received_qty}",
    })
    data["audit"] = data["audit"][:350]
    save_doc("ppc/state", data)

    return jsonify({"ok": True, "handover": rec, "pendingCount": _get_pending_wip_count()})


# ---------------- SECTION 6B: STAFF SHOP RESPONSIBILITY & BACKUP COVERAGE ----------------

def _can_manage_backup_coverage(data, actor):
    if not actor:
        return False
    return actor.get("role") in ("admin", "manager") or _user_has_perm(data, actor, "approveMembers")


def _evaluate_backup_coverage(data, work_date):
    att_enabled = is_module_enabled("staff_attendance")
    att_by_uid = {}
    if att_enabled:
        try:
            _, att_recs, _, _, _ = _evaluate_daily_attendance(data, work_date)
            att_by_uid = {r["user_id"]: r["status"] for r in att_recs}
        except Exception:
            att_by_uid = {}

    staff_list = _get_plant_staff_list(data)
    staff_by_uid = {s["user_id"]: s for s in staff_list}

    with get_conn() as conn:
        own_rows = conn.execute(
            """
            SELECT id, shop_name, line_name, shift_name, primary_staff_id, primary_staff_name,
                   updated_by, updated_at_ist
            FROM staff_shop_ownership
            ORDER BY shop_name ASC, line_name ASC, shift_name ASC
            """
        ).fetchall()
        bk_rows = conn.execute(
            """
            SELECT id, ownership_id, work_date, shop_name, line_name, shift_name,
                   primary_staff_id, primary_staff_name, backup_staff_id, backup_staff_name,
                   reason, assigned_by, assigned_at_ist
            FROM staff_backup_assignments
            WHERE work_date = ?
            ORDER BY id DESC
            """,
            (work_date,),
        ).fetchall()

    bk_by_oid = {}
    for b in bk_rows:
        bk_by_oid[b[1]] = {
            "id": b[0],
            "ownership_id": b[1],
            "work_date": b[2],
            "shop_name": b[3],
            "line_name": b[4],
            "shift_name": b[5],
            "primary_staff_id": b[6],
            "primary_staff_name": b[7],
            "backup_staff_id": b[8],
            "backup_staff_name": b[9],
            "reason": b[10] or "",
            "assigned_by": b[11] or "",
            "assigned_at_ist": b[12] or "",
        }

    items = []
    needs_backup_cnt = 0
    covered_cnt = 0
    for r in own_rows:
        oid = r[0]
        p_uid = r[4]
        st_u = staff_by_uid.get(p_uid)
        p_name = st_u["staff_name"] if st_u else r[5]
        p_role = st_u["role"] if st_u else ""
        if att_enabled:
            p_status = att_by_uid.get(p_uid, "Not Checked In")
        else:
            p_status = "Attendance OFF"

        bk = bk_by_oid.get(oid)
        is_away = att_enabled and p_status in ("Absent", "On Leave")
        needs_backup = bool(is_away and not bk)
        if needs_backup:
            needs_backup_cnt += 1
        if bk:
            covered_cnt += 1

        items.append({
            "id": oid,
            "shop_name": r[1],
            "line_name": r[2],
            "shift_name": r[3],
            "primary_staff_id": p_uid,
            "primary_staff_name": p_name,
            "primary_role": p_role,
            "primary_status": p_status,
            "is_away": is_away,
            "needs_backup": needs_backup,
            "backup": bk,
            "updated_by": r[6] or "",
            "updated_at_ist": r[7] or "",
        })

    items.sort(key=lambda x: (0 if x["needs_backup"] else (1 if x["backup"] else 2), x["shop_name"], x["line_name"]))
    return {
        "workDate": work_date,
        "attendanceEnabled": att_enabled,
        "needsBackupCount": needs_backup_cnt,
        "coveredCount": covered_cnt,
        "totalMapped": len(items),
        "ownerships": items,
        "staff": staff_list,
    }


def _get_needs_backup_count(data):
    try:
        res = _evaluate_backup_coverage(data, now_ist().strftime("%Y-%m-%d"))
        return int(res.get("needsBackupCount", 0))
    except Exception:
        return 0


@app.route("/api/backup-coverage", methods=["GET"])
@require_module("staff_backup_coverage")
def api_get_backup_coverage():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    today_iso = now_ist().strftime("%Y-%m-%d")
    work_date = str(request.args.get("date", today_iso) or today_iso).strip()
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", work_date):
        return jsonify({"error": "Invalid date format. Use YYYY-MM-DD."}), 400

    res = _evaluate_backup_coverage(data, work_date)
    res["ok"] = True
    res["canManage"] = _can_manage_backup_coverage(data, actor)
    res["shops"] = list(BACKUP_SHOPS)
    return jsonify(res)


@app.route("/api/backup-coverage/ownership", methods=["POST"])
@require_module("staff_backup_coverage")
def api_upsert_shop_ownership():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _can_manage_backup_coverage(data, actor):
        return jsonify({"error": "Only Manager or Admin can configure shop staff ownership."}), 403

    body = request.get_json(silent=True) or {}
    shop_name = str(body.get("shop_name", "")).strip()[:80]
    line_name = str(body.get("line_name", "General") or "General").strip()[:60]
    shift_name = str(body.get("shift_name", "AB") or "AB").strip()[:20]
    primary_uid = str(body.get("primary_staff_id", "")).strip()

    if not shop_name:
        return jsonify({"error": "Select or enter a Shop Name."}), 400
    if not primary_uid:
        return jsonify({"error": "Select a primary Supervisor / Incharge."}), 400

    staff_list = _get_plant_staff_list(data)
    st_u = next((s for s in staff_list if s["user_id"] == primary_uid), None)
    if not st_u:
        return jsonify({"error": "Active plant staff member not found."}), 404

    now_dt = now_ist()
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    actor_name = str(actor.get("name") or actor.get("loginId") or "Admin").strip()

    with get_conn() as conn:
        conn.execute(
            """
            INSERT INTO staff_shop_ownership (
                shop_name, line_name, shift_name, primary_staff_id, primary_staff_name, updated_by, updated_at_ist
            ) VALUES (?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(shop_name, line_name, shift_name) DO UPDATE SET
                primary_staff_id = excluded.primary_staff_id,
                primary_staff_name = excluded.primary_staff_name,
                updated_by = excluded.updated_by,
                updated_at_ist = excluded.updated_at_ist
            """,
            (shop_name, line_name, shift_name, st_u["user_id"], st_u["staff_name"], actor_name, ts_ist),
        )
        conn.commit()

    data.setdefault("audit", []).insert(0, {
        "id": f"own_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor_name} ({actor.get('role', '')})",
        "action": "Shop Ownership Mapped",
        "shop": shop_name,
        "ref": f"{line_name} · Shift {shift_name}",
        "detail": f"Primary: {st_u['staff_name']}",
    })
    data["audit"] = data["audit"][:350]
    save_doc("ppc/state", data)

    res = _evaluate_backup_coverage(data, now_dt.strftime("%Y-%m-%d"))
    res["ok"] = True
    return jsonify(res), 201


@app.route("/api/backup-coverage/ownership/<int:oid>", methods=["DELETE"])
@require_module("staff_backup_coverage")
def api_delete_shop_ownership(oid):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _can_manage_backup_coverage(data, actor):
        return jsonify({"error": "Only Manager or Admin can remove shop ownership mappings."}), 403

    with get_conn() as conn:
        cur = conn.execute("DELETE FROM staff_shop_ownership WHERE id = ?", (oid,))
        conn.commit()
    if cur.rowcount == 0:
        return jsonify({"error": "Ownership mapping not found."}), 404
    return jsonify({"ok": True})


@app.route("/api/backup-coverage/assign", methods=["POST"])
@require_module("staff_backup_coverage")
def api_assign_backup_staff():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _can_manage_backup_coverage(data, actor):
        return jsonify({"error": "Only Manager or Admin can assign backup staff."}), 403

    body = request.get_json(silent=True) or {}
    try:
        oid = int(body.get("ownership_id", 0))
    except Exception:
        oid = 0
    backup_uid = str(body.get("backup_staff_id", "")).strip()
    work_date = str(body.get("work_date", now_ist().strftime("%Y-%m-%d")) or now_ist().strftime("%Y-%m-%d")).strip()
    reason = str(body.get("reason", "")).strip()[:250]

    if oid <= 0 or not backup_uid:
        return jsonify({"error": "Select a shop ownership slot and a Backup Staff member."}), 400
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", work_date):
        return jsonify({"error": "Invalid date format. Use YYYY-MM-DD."}), 400

    staff_list = _get_plant_staff_list(data)
    bk_u = next((s for s in staff_list if s["user_id"] == backup_uid), None)
    if not bk_u:
        return jsonify({"error": "Selected backup staff member not found."}), 404

    with get_conn() as conn:
        own = conn.execute(
            "SELECT id, shop_name, line_name, shift_name, primary_staff_id, primary_staff_name FROM staff_shop_ownership WHERE id = ?",
            (oid,),
        ).fetchone()
        if not own:
            return jsonify({"error": "Shop ownership record not found."}), 404
        if own[4] == backup_uid:
            return jsonify({"error": "Backup staff cannot be the same as the primary staff member."}), 400

        now_dt = now_ist()
        ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
        actor_name = str(actor.get("name") or actor.get("loginId") or "Manager").strip()

        conn.execute(
            """
            INSERT INTO staff_backup_assignments (
                ownership_id, work_date, shop_name, line_name, shift_name,
                primary_staff_id, primary_staff_name, backup_staff_id, backup_staff_name,
                reason, assigned_by, assigned_at_ist
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(ownership_id, work_date) DO UPDATE SET
                backup_staff_id = excluded.backup_staff_id,
                backup_staff_name = excluded.backup_staff_name,
                reason = excluded.reason,
                assigned_by = excluded.assigned_by,
                assigned_at_ist = excluded.assigned_at_ist
            """,
            (oid, work_date, own[1], own[2], own[3], own[4], own[5], bk_u["user_id"], bk_u["staff_name"], reason, actor_name, ts_ist),
        )
        conn.commit()

    data.setdefault("audit", []).insert(0, {
        "id": f"bk_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor_name} ({actor.get('role', '')})",
        "action": "Backup Staff Assigned",
        "shop": own[1],
        "ref": f"{own[2]} · {work_date}",
        "detail": f"Backup: {bk_u['staff_name']} (covering {own[5]})",
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_bk_{int(time.time()*1000)}",
        "type": "update",
        "title": f"Backup Coverage Assigned ({own[1]})",
        "detail": f"You are assigned backup for {own[1]} ({own[2]}, Shift {own[3]}) on {work_date}, covering {own[5]}." + (f" Note: {reason}" if reason else ""),
        "roles": None,
        "targetUserId": bk_u["user_id"],
        "by": actor_name,
        "byId": actor.get("id", ""),
        "at": now_dt.strftime("%I:%M %p"),
        "date": now_dt.strftime("%Y-%m-%d"),
        "readBy": [] if bk_u["user_id"] != actor.get("id", "") else [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)

    res = _evaluate_backup_coverage(data, work_date)
    res["ok"] = True
    return jsonify(res)


# ---------------- SECTION 7A: QC & REWORK LOG (PLANT STAFF ONLY) ----------------

def _get_pending_qc_count():
    with get_conn() as conn:
        row = conn.execute("SELECT COUNT(*) FROM qc_rework_logs WHERE status != 'Cleared'").fetchone()
    return int(row[0]) if row else 0


def _row_to_qc(r):
    return {
        "id": r[0],
        "defect_type": r[1],
        "department": r[2],
        "model_or_batch": r[3],
        "qty": int(r[4] or 0),
        "remarks": r[5] or "",
        "photo_url": r[6] or "",
        "status": r[7],
        "logged_by": r[8] or "",
        "logged_at_ist": r[9] or "",
        "reworked_by": r[10] or "",
        "reworked_at_ist": r[11] or "",
        "rework_remarks": r[12] or "",
        "cleared_by": r[13] or "",
        "cleared_at_ist": r[14] or "",
        "clear_remarks": r[15] or "",
        "work_date": r[16] or "",
    }


@app.route("/uploads/qc/<path:filename>", methods=["GET"])
@require_module("qc_rework")
def serve_qc_upload(filename):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401
    fname = str(filename or "").strip()
    if not re.fullmatch(r"[a-f0-9]{32}\.(jpg|jpeg|png|webp)", fname):
        return jsonify({"error": "Invalid filename."}), 400
    full_path = os.path.join(UPLOADS_QC_DIR, fname)
    if not os.path.isfile(full_path):
        return jsonify({"error": "Photo not found."}), 404
    resp = send_from_directory(UPLOADS_QC_DIR, fname)
    if resp is not None and hasattr(resp, "headers"):
        resp.headers["Cache-Control"] = "private, max-age=3600"
    return resp


@app.route("/api/qc-rework", methods=["GET"])
@require_module("qc_rework")
def api_list_qc_rework():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    with get_conn() as conn:
        rows = conn.execute(
            """
            SELECT id, defect_type, department, model_or_batch, qty, remarks, photo_url, status,
                   logged_by, logged_at_ist, reworked_by, reworked_at_ist, rework_remarks,
                   cleared_by, cleared_at_ist, clear_remarks, work_date
            FROM qc_rework_logs
            ORDER BY CASE status WHEN 'Pending Rework' THEN 0 WHEN 'Reworked' THEN 1 ELSE 2 END, id DESC
            LIMIT 250
            """
        ).fetchall()

    items = [_row_to_qc(r) for r in rows]
    pending_rework = [x for x in items if x["status"] == "Pending Rework"]
    reworked = [x for x in items if x["status"] == "Reworked"]
    cleared = [x for x in items if x["status"] == "Cleared"]

    return jsonify({
        "ok": True,
        "defectTypes": list(QC_DEFECT_TYPES),
        "counts": {
            "pendingRework": len(pending_rework),
            "reworked": len(reworked),
            "cleared": len(cleared),
            "active": len(pending_rework) + len(reworked),
        },
        "activeLogs": pending_rework + reworked,
        "clearedLogs": cleared,
        "logs": items,
    })


@app.route("/api/qc-rework", methods=["POST"])
@require_module("qc_rework")
def api_create_qc_rework():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    defect_type = str(body.get("defect_type", "")).strip()
    department = str(body.get("department", "")).strip()[:80]
    model_or_batch = str(body.get("model_or_batch", "")).strip().upper()[:100]
    remarks = str(body.get("remarks", "")).strip()[:500]
    photo_in = str(body.get("photo", "")).strip()

    if defect_type not in QC_DEFECT_TYPES:
        return jsonify({"error": f"Defect type must be one of: {', '.join(QC_DEFECT_TYPES)}."}), 400
    if not department:
        return jsonify({"error": "Select the Department."}), 400
    if not model_or_batch:
        return jsonify({"error": "Enter Model or Batch."}), 400
    try:
        qty = int(body.get("qty", 1))
    except Exception:
        qty = 0
    if qty <= 0 or qty > 50000:
        return jsonify({"error": "Quantity must be at least 1."}), 400

    photo_url, photo_err = _save_module_photo(photo_in, UPLOADS_QC_DIR, "/uploads/qc")
    if photo_err:
        return jsonify({"error": photo_err}), 400

    now_dt = now_ist()
    logged_at_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    work_date = now_dt.strftime("%Y-%m-%d")
    logged_by = str(actor.get("name") or actor.get("loginId") or "Staff").strip()

    with get_conn() as conn:
        cur = conn.execute(
            """
            INSERT INTO qc_rework_logs (
                defect_type, department, model_or_batch, qty, remarks, photo_url, status,
                logged_by, logged_at_ist, work_date
            ) VALUES (?, ?, ?, ?, ?, ?, 'Pending Rework', ?, ?, ?)
            """,
            (defect_type, department, model_or_batch, qty, remarks, photo_url, logged_by, logged_at_ist, work_date),
        )
        new_id = cur.lastrowid
        row = conn.execute(
            """
            SELECT id, defect_type, department, model_or_batch, qty, remarks, photo_url, status,
                   logged_by, logged_at_ist, reworked_by, reworked_at_ist, rework_remarks,
                   cleared_by, cleared_at_ist, clear_remarks, work_date
            FROM qc_rework_logs WHERE id = ?
            """,
            (new_id,),
        ).fetchone()
        conn.commit()

    rec = _row_to_qc(row)
    data.setdefault("audit", []).insert(0, {
        "id": f"qc_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{logged_by} ({actor.get('role', '')})",
        "action": "QC Defect Logged",
        "shop": department,
        "ref": f"#{new_id} · {model_or_batch}",
        "detail": f"{defect_type} · Qty {qty}",
    })
    data["audit"] = data["audit"][:350]
    save_doc("ppc/state", data)

    return jsonify({"ok": True, "item": rec, "pendingQcCount": _get_pending_qc_count()}), 201


@app.route("/api/qc-rework/<int:qid>/advance", methods=["POST"])
@require_module("qc_rework")
def api_advance_qc_rework(qid):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    target_status = str(body.get("status", "")).strip()
    step_remarks = str(body.get("remarks", "")).strip()[:400]
    actor_name = str(actor.get("name") or actor.get("loginId") or "Staff").strip()
    now_dt = now_ist()
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")

    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute("SELECT id, status, department, model_or_batch, defect_type FROM qc_rework_logs WHERE id = ?", (qid,)).fetchone()
        if not row:
            conn.rollback()
            return jsonify({"error": "QC rework record not found."}), 404
        cur_status = row[1]

        if cur_status == "Pending Rework":
            next_status = "Reworked"
            if target_status and target_status != "Reworked":
                conn.rollback()
                return jsonify({"error": "Pending Rework must first be marked as Reworked."}), 400
            conn.execute(
                "UPDATE qc_rework_logs SET status = 'Reworked', reworked_by = ?, reworked_at_ist = ?, rework_remarks = ? WHERE id = ?",
                (actor_name, ts_ist, step_remarks, qid),
            )
        elif cur_status == "Reworked":
            next_status = "Cleared"
            if target_status and target_status != "Cleared":
                conn.rollback()
                return jsonify({"error": "Reworked item can only advance to Cleared."}), 400
            conn.execute(
                "UPDATE qc_rework_logs SET status = 'Cleared', cleared_by = ?, cleared_at_ist = ?, clear_remarks = ? WHERE id = ?",
                (actor_name, ts_ist, step_remarks, qid),
            )
        else:
            conn.rollback()
            return jsonify({"error": f"QC record #{qid} is already Cleared."}), 400

        updated = conn.execute(
            """
            SELECT id, defect_type, department, model_or_batch, qty, remarks, photo_url, status,
                   logged_by, logged_at_ist, reworked_by, reworked_at_ist, rework_remarks,
                   cleared_by, cleared_at_ist, clear_remarks, work_date
            FROM qc_rework_logs WHERE id = ?
            """,
            (qid,),
        ).fetchone()
        conn.commit()

    rec = _row_to_qc(updated)
    data.setdefault("audit", []).insert(0, {
        "id": f"qca_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor_name} ({actor.get('role', '')})",
        "action": f"QC {next_status}",
        "shop": rec["department"],
        "ref": f"#{qid} · {rec['model_or_batch']}",
        "detail": f"{rec['defect_type']} -> {next_status}",
    })
    data["audit"] = data["audit"][:350]
    save_doc("ppc/state", data)

    return jsonify({"ok": True, "item": rec, "pendingQcCount": _get_pending_qc_count()})


# ---------------- SECTION 7B: MACHINE DOWNTIME REGISTER (AUTO-LINKED + STANDALONE) ----------------

def _get_open_downtime_count():
    with get_conn() as conn:
        row = conn.execute("SELECT COUNT(*) FROM machine_downtime_logs WHERE status = 'Open'").fetchone()
    return int(row[0]) if row else 0


def _parse_ist_local_dt(val):
    """Parse 'YYYY-MM-DDTHH:MM' (or 'YYYY-MM-DD HH:MM') as IST datetime."""
    s = str(val or "").strip()
    if not s:
        return None
    for fmt in ("%Y-%m-%dT%H:%M", "%Y-%m-%d %H:%M", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S"):
        try:
            return datetime.strptime(s, fmt).replace(tzinfo=IST)
        except Exception:
            continue
    return None


def _row_to_downtime(r):
    now_ts = int(now_ist().timestamp())
    start_ts = int(r[5] or 0)
    fixed_ts = int(r[7] or 0)
    stored_mins = int(r[8] or 0)
    status = r[11]
    live_mins = stored_mins if status == "Fixed" else (max(1, int(round((now_ts - start_ts) / 60.0))) if start_ts > 0 else 0)
    return {
        "id": r[0],
        "complaint_id": r[1],
        "machine_id": r[2],
        "department": r[3],
        "start_time_ist": r[4],
        "start_ts": start_ts,
        "fixed_time_ist": r[6] or "",
        "fixed_ts": fixed_ts,
        "total_minutes": stored_mins if status == "Fixed" else live_mins,
        "is_live_timer": status == "Open",
        "root_cause": r[9] or "",
        "attended_by": r[10] or "",
        "status": status,
        "source": r[12] or "Manual",
        "logged_by": r[13] or "",
        "work_date": r[14] or "",
        "updated_at_ist": r[15] or "",
    }


def _sync_downtime_from_complaint_open(complaint, raised_by):
    """Auto-create an Open downtime log when a Machine Breakdown or Welding/Press Fault complaint opens (only if machine_downtime is ON)."""
    if not is_module_enabled("machine_downtime"):
        return None
    if not isinstance(complaint, dict) or complaint.get("category") not in DOWNTIME_LINKED_CATEGORIES:
        return None
    try:
        cid = int(complaint["id"])
        now_dt = now_ist()
        start_ist = complaint.get("created_at_ist") or now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
        start_ts = int(complaint.get("created_ts") or now_dt.timestamp())
        work_date = complaint.get("created_date") or now_dt.strftime("%Y-%m-%d")
        with get_conn() as conn:
            ex = conn.execute("SELECT id FROM machine_downtime_logs WHERE complaint_id = ?", (cid,)).fetchone()
            if ex:
                return int(ex[0])
            cur = conn.execute(
                """
                INSERT INTO machine_downtime_logs (
                    complaint_id, machine_id, department, start_time_ist, start_ts,
                    fixed_time_ist, fixed_ts, total_minutes, root_cause, attended_by,
                    status, source, logged_by, work_date, updated_at_ist
                ) VALUES (?, ?, ?, ?, ?, '', 0, 0, ?, ?, 'Open', 'Complaint', ?, ?, ?)
                """,
                (
                    cid,
                    str(complaint.get("machine_or_station", ""))[:100],
                    str(complaint.get("department", ""))[:80],
                    start_ist,
                    start_ts,
                    str(complaint.get("description", ""))[:400],
                    str(complaint.get("assigned_to", ""))[:80],
                    raised_by,
                    work_date,
                    start_ist,
                ),
            )
            dt_id = cur.lastrowid
            conn.commit()
        _send_module_telegram_alert(
            "Machine Downtime Started",
            f"Downtime #{dt_id} (from Complaint #{cid})\nMachine: {complaint.get('machine_or_station','')}\nDept: {complaint.get('department','')}\nIssue: {complaint.get('description','')}",
            actor_name=raised_by,
            category="update",
            alert_flag_key="notifyDowntime",
        )
        return int(dt_id)
    except Exception:
        return None


def _sync_downtime_from_complaint_close(complaint, closed_by, remarks):
    """Auto-close & compute Total Downtime Minutes when linked complaint closes (only if machine_downtime is ON)."""
    if not is_module_enabled("machine_downtime"):
        return None
    if not isinstance(complaint, dict):
        return None
    try:
        cid = int(complaint["id"])
        now_dt = now_ist()
        fixed_ist = complaint.get("closed_at_ist") or now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
        fixed_ts = int(now_dt.timestamp())
        with get_conn() as conn:
            row = conn.execute(
                "SELECT id, start_ts, attended_by, status FROM machine_downtime_logs WHERE complaint_id = ?",
                (cid,),
            ).fetchone()
            if not row or row[3] == "Fixed":
                return None
            start_ts = int(row[1] or fixed_ts)
            total_mins = max(1, int(round(max(0, fixed_ts - start_ts) / 60.0)))
            attended = row[2] or closed_by
            conn.execute(
                """
                UPDATE machine_downtime_logs
                SET fixed_time_ist = ?, fixed_ts = ?, total_minutes = ?,
                    root_cause = ?, attended_by = ?, status = 'Fixed', updated_at_ist = ?
                WHERE id = ?
                """,
                (fixed_ist, fixed_ts, total_mins, str(remarks or "")[:400], attended, fixed_ist, row[0]),
            )
            conn.commit()
        return total_mins
    except Exception:
        return None


@app.route("/api/machine-downtime", methods=["GET"])
@require_module("machine_downtime")
def api_list_machine_downtime():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    today_iso = now_ist().strftime("%Y-%m-%d")
    with get_conn() as conn:
        rows = conn.execute(
            """
            SELECT id, complaint_id, machine_id, department, start_time_ist, start_ts,
                   fixed_time_ist, fixed_ts, total_minutes, root_cause, attended_by,
                   status, source, logged_by, work_date, updated_at_ist
            FROM machine_downtime_logs
            ORDER BY CASE status WHEN 'Open' THEN 0 ELSE 1 END, id DESC
            LIMIT 250
            """
        ).fetchall()

    items = [_row_to_downtime(r) for r in rows]
    open_items = [x for x in items if x["status"] == "Open"]
    fixed_items = [x for x in items if x["status"] == "Fixed"]
    mins_today = sum(x["total_minutes"] for x in items if x["work_date"] == today_iso)
    mins_total = sum(x["total_minutes"] for x in items)

    return jsonify({
        "ok": True,
        "complaintsEnabled": is_module_enabled("plant_complaints"),
        "summary": {
            "openCount": len(open_items),
            "fixedCount": len(fixed_items),
            "totalMinutesToday": mins_today,
            "totalMinutesAll": mins_total,
        },
        "logs": items,
        "staff": _get_plant_staff_list(data),
    })


@app.route("/api/machine-downtime", methods=["POST"])
@require_module("machine_downtime")
def api_create_machine_downtime():
    """Standalone manual downtime entry — works completely even when plant_complaints is OFF."""
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    machine_id = str(body.get("machine_id", "")).strip()[:100]
    department = str(body.get("department", "")).strip()[:80]
    start_raw = str(body.get("start_time_local", "")).strip()
    fixed_raw = str(body.get("fixed_time_local", "")).strip()
    root_cause = str(body.get("root_cause", "")).strip()[:500]
    attended_by = str(body.get("attended_by", "")).strip()[:80]

    if not machine_id:
        return jsonify({"error": "Enter Machine ID / Station."}), 400
    if not department:
        return jsonify({"error": "Select Department."}), 400

    now_dt = now_ist()
    start_dt = _parse_ist_local_dt(start_raw) if start_raw else now_dt
    if not start_dt:
        return jsonify({"error": "Invalid Breakdown Start Time format."}), 400

    fixed_dt = None
    if fixed_raw:
        fixed_dt = _parse_ist_local_dt(fixed_raw)
        if not fixed_dt:
            return jsonify({"error": "Invalid Fixed Time format."}), 400
        if fixed_dt < start_dt:
            return jsonify({"error": "Fixed Time cannot be earlier than Breakdown Start Time."}), 400

    start_ist = start_dt.strftime("%d/%m/%Y, %I:%M %p IST")
    start_ts = int(start_dt.timestamp())
    work_date = start_dt.strftime("%Y-%m-%d")
    logged_by = str(actor.get("name") or actor.get("loginId") or "Staff").strip()
    upd_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")

    if fixed_dt:
        fixed_ist = fixed_dt.strftime("%d/%m/%Y, %I:%M %p IST")
        fixed_ts = int(fixed_dt.timestamp())
        total_mins = int(round((fixed_ts - start_ts) / 60.0))
        status = "Fixed"
    else:
        fixed_ist = ""
        fixed_ts = 0
        total_mins = 0
        status = "Open"

    with get_conn() as conn:
        cur = conn.execute(
            """
            INSERT INTO machine_downtime_logs (
                complaint_id, machine_id, department, start_time_ist, start_ts,
                fixed_time_ist, fixed_ts, total_minutes, root_cause, attended_by,
                status, source, logged_by, work_date, updated_at_ist
            ) VALUES (NULL, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'Manual', ?, ?, ?)
            """,
            (machine_id, department, start_ist, start_ts, fixed_ist, fixed_ts, total_mins,
             root_cause, attended_by or logged_by, status, logged_by, work_date, upd_ist),
        )
        new_id = cur.lastrowid
        row = conn.execute(
            """
            SELECT id, complaint_id, machine_id, department, start_time_ist, start_ts,
                   fixed_time_ist, fixed_ts, total_minutes, root_cause, attended_by,
                   status, source, logged_by, work_date, updated_at_ist
            FROM machine_downtime_logs WHERE id = ?
            """,
            (new_id,),
        ).fetchone()
        conn.commit()

    rec = _row_to_downtime(row)
    data.setdefault("audit", []).insert(0, {
        "id": f"dt_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{logged_by} ({actor.get('role', '')})",
        "action": "Downtime Logged",
        "shop": department,
        "ref": f"#{new_id} · {machine_id}",
        "detail": f"{status} · {rec['total_minutes']} min",
    })
    data["audit"] = data["audit"][:350]
    save_doc("ppc/state", data)

    _send_module_telegram_alert(
        f"Machine Downtime ({status})",
        f"Downtime #{new_id} | {machine_id} ({department})\nStart: {start_ist}\n" + (f"Fixed: {fixed_ist} ({total_mins} min)\n" if status == "Fixed" else "") + f"Root Cause: {root_cause or '—'}\nAttended By: {attended_by or logged_by}",
        actor_name=logged_by,
        category="update",
        alert_flag_key="notifyDowntime",
    )

    return jsonify({"ok": True, "item": rec, "openDowntimeCount": _get_open_downtime_count()}), 201


@app.route("/api/machine-downtime/<int:did>/fix", methods=["POST"])
@require_module("machine_downtime")
def api_fix_machine_downtime(did):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    fixed_raw = str(body.get("fixed_time_local", "")).strip()
    root_cause = str(body.get("root_cause", "")).strip()[:500]
    attended_by = str(body.get("attended_by", "")).strip()[:80]
    actor_name = str(actor.get("name") or actor.get("loginId") or "Staff").strip()

    if len(root_cause) < 2:
        return jsonify({"error": "Enter Root Cause / Fix details."}), 400

    now_dt = now_ist()
    fixed_dt = _parse_ist_local_dt(fixed_raw) if fixed_raw else now_dt
    if not fixed_dt:
        return jsonify({"error": "Invalid Fixed Time format."}), 400
    fixed_ts = int(fixed_dt.timestamp())
    fixed_ist = fixed_dt.strftime("%d/%m/%Y, %I:%M %p IST")
    upd_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")

    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute(
            "SELECT id, start_ts, status, machine_id, department, attended_by FROM machine_downtime_logs WHERE id = ?",
            (did,),
        ).fetchone()
        if not row:
            conn.rollback()
            return jsonify({"error": "Downtime record not found."}), 404
        if row[2] == "Fixed":
            conn.rollback()
            return jsonify({"error": f"Downtime #{did} is already Fixed."}), 400
        start_ts = int(row[1] or fixed_ts)
        if fixed_ts < start_ts:
            conn.rollback()
            return jsonify({"error": "Fixed Time cannot be earlier than Breakdown Start Time."}), 400

        total_mins = int(round((fixed_ts - start_ts) / 60.0))
        final_attended = attended_by or row[5] or actor_name
        conn.execute(
            """
            UPDATE machine_downtime_logs
            SET fixed_time_ist = ?, fixed_ts = ?, total_minutes = ?,
                root_cause = ?, attended_by = ?, status = 'Fixed', updated_at_ist = ?
            WHERE id = ?
            """,
            (fixed_ist, fixed_ts, total_mins, root_cause, final_attended, upd_ist, did),
        )
        updated = conn.execute(
            """
            SELECT id, complaint_id, machine_id, department, start_time_ist, start_ts,
                   fixed_time_ist, fixed_ts, total_minutes, root_cause, attended_by,
                   status, source, logged_by, work_date, updated_at_ist
            FROM machine_downtime_logs WHERE id = ?
            """,
            (did,),
        ).fetchone()
        conn.commit()

    rec = _row_to_downtime(updated)
    data.setdefault("audit", []).insert(0, {
        "id": f"dtf_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor_name} ({actor.get('role', '')})",
        "action": "Downtime Fixed",
        "shop": rec["department"],
        "ref": f"#{did} · {rec['machine_id']}",
        "detail": f"Total: {total_mins} min · {root_cause[:100]}",
    })
    data["audit"] = data["audit"][:350]
    save_doc("ppc/state", data)

    return jsonify({"ok": True, "item": rec, "openDowntimeCount": _get_open_downtime_count()})


# ---------------- SECTION 8A: STAFF SHIFT HANDOVER LOG (PLANT STAFF ONLY) ----------------

def _get_today_handovers_count():
    today_iso = now_ist().strftime("%Y-%m-%d")
    with get_conn() as conn:
        row = conn.execute("SELECT COUNT(*) FROM shift_handovers WHERE work_date = ?", (today_iso,)).fetchone()
    return int(row[0]) if row else 0


def _row_to_shift_handover(r):
    return {
        "id": r[0],
        "department": r[1],
        "shift_name": r[2],
        "pending_jobs": r[3] or "",
        "machine_issues": r[4] or "",
        "next_shift_priority": r[5] or "",
        "submitted_by": r[6] or "",
        "submitted_by_id": r[7] or "",
        "submitted_at_ist": r[8] or "",
        "work_date": r[9] or "",
    }


@app.route("/api/shift-handovers", methods=["GET"])
@require_module("shift_handover")
def api_list_shift_handovers():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    dept = str(request.args.get("department", "")).strip()
    date_f = str(request.args.get("date", "")).strip()

    where = []
    params = []
    if dept:
        where.append("department = ?")
        params.append(dept)
    if date_f and re.fullmatch(r"\d{4}-\d{2}-\d{2}", date_f):
        where.append("work_date = ?")
        params.append(date_f)

    sql = (
        "SELECT id, department, shift_name, pending_jobs, machine_issues, next_shift_priority, "
        "submitted_by, submitted_by_id, submitted_at_ist, work_date FROM shift_handovers"
    )
    if where:
        sql += " WHERE " + " AND ".join(where)
    sql += " ORDER BY id DESC LIMIT 200"

    with get_conn() as conn:
        rows = conn.execute(sql, tuple(params)).fetchall()

    items = [_row_to_shift_handover(r) for r in rows]
    return jsonify({
        "ok": True,
        "shifts": list(HANDOVER_SHIFTS),
        "todayCount": _get_today_handovers_count(),
        "handovers": items,
    })


@app.route("/api/shift-handovers", methods=["POST"])
@require_module("shift_handover")
def api_create_shift_handover():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    body = request.get_json(silent=True) or {}
    department = str(body.get("department", "")).strip()[:80]
    shift_name = str(body.get("shift_name", "Shift A") or "Shift A").strip()[:30]
    pending_jobs = str(body.get("pending_jobs", "")).strip()[:1000]
    machine_issues = str(body.get("machine_issues", "")).strip()[:1000]
    next_priority = str(body.get("next_shift_priority", "")).strip()[:1000]

    if not department:
        return jsonify({"error": "Select the Department."}), 400
    if shift_name not in HANDOVER_SHIFTS:
        shift_name = "Shift A"
    if len(pending_jobs) < 2:
        return jsonify({"error": "Enter Pending Jobs (or 'None' if clear)."}), 400
    if len(next_priority) < 2:
        return jsonify({"error": "Enter Priority for Next Shift."}), 400

    now_dt = now_ist()
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    work_date = now_dt.strftime("%Y-%m-%d")
    sub_by = str(actor.get("name") or actor.get("loginId") or "Supervisor").strip()
    sub_uid = str(actor.get("id", "")).strip()

    with get_conn() as conn:
        cur = conn.execute(
            """
            INSERT INTO shift_handovers (
                department, shift_name, pending_jobs, machine_issues, next_shift_priority,
                submitted_by, submitted_by_id, submitted_at_ist, work_date
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (department, shift_name, pending_jobs, machine_issues, next_priority, sub_by, sub_uid, ts_ist, work_date),
        )
        new_id = cur.lastrowid
        row = conn.execute(
            """
            SELECT id, department, shift_name, pending_jobs, machine_issues, next_shift_priority,
                   submitted_by, submitted_by_id, submitted_at_ist, work_date
            FROM shift_handovers WHERE id = ?
            """,
            (new_id,),
        ).fetchone()
        conn.commit()

    rec = _row_to_shift_handover(row)
    data.setdefault("audit", []).insert(0, {
        "id": f"sh_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{sub_by} ({actor.get('role', '')})",
        "action": "Shift Handover Submitted",
        "shop": department,
        "ref": f"#{new_id} · {shift_name}",
        "detail": next_priority[:120],
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_sh_{int(time.time()*1000)}",
        "type": "update",
        "title": f"Shift Handover — {department} ({shift_name})",
        "detail": f"Priority: {next_priority[:140]}\nPending: {pending_jobs[:120]}",
        "roles": None,
        "by": sub_by,
        "byId": sub_uid,
        "at": now_dt.strftime("%I:%M %p"),
        "date": work_date,
        "readBy": [sub_uid],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)

    return jsonify({"ok": True, "handover": rec, "todayCount": _get_today_handovers_count()}), 201


# ---------------- SECTION 8B: PLANT NOTICE BOARD (PIN + PER-STAFF SEEN/READ TRACKING) ----------------

def _can_manage_notices(data, actor):
    if not actor:
        return False
    return actor.get("role") in ("admin", "manager") or _user_has_perm(data, actor, "approveMembers")


def _get_unread_notices_count(user_id):
    uid_v = str(user_id or "").strip()
    if not uid_v:
        return 0
    with get_conn() as conn:
        row = conn.execute(
            """
            SELECT COUNT(*) FROM plant_notices n
            WHERE NOT EXISTS (
                SELECT 1 FROM plant_notice_reads r
                WHERE r.notice_id = n.id AND r.user_id = ?
            )
            """,
            (uid_v,),
        ).fetchone()
    return int(row[0]) if row else 0


@app.route("/api/notices", methods=["GET"])
@require_module("plant_notice_board")
def api_list_notices():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    my_uid = str(actor.get("id", "")).strip()
    can_manage = _can_manage_notices(data, actor)
    staff_list = _get_plant_staff_list(data)
    total_staff = len(staff_list)

    with get_conn() as conn:
        n_rows = conn.execute(
            """
            SELECT id, title, category, body, is_pinned, posted_by, posted_by_id, posted_at_ist, work_date, department
            FROM plant_notices
            ORDER BY is_pinned DESC, id DESC
            LIMIT 120
            """
        ).fetchall()
        r_rows = conn.execute(
            """
            SELECT notice_id, user_id, staff_name, department, read_at_ist
            FROM plant_notice_reads
            ORDER BY id DESC
            """
        ).fetchall()

    reads_by_nid = {}
    for rr in r_rows:
        reads_by_nid.setdefault(rr[0], []).append({
            "user_id": rr[1],
            "staff_name": rr[2],
            "department": rr[3],
            "read_at_ist": rr[4],
        })

    items = []
    unread_cnt = 0
    for nr in n_rows:
        nid = nr[0]
        readers = reads_by_nid.get(nid, [])
        reader_ids = {x["user_id"] for x in readers}
        i_read = my_uid in reader_ids
        if not i_read:
            unread_cnt += 1
        item = {
            "id": nid,
            "title": nr[1],
            "category": nr[2],
            "body": nr[3],
            "is_pinned": bool(nr[4]),
            "posted_by": nr[5],
            "posted_by_id": nr[6],
            "posted_at_ist": nr[7],
            "work_date": nr[8],
            "department": (nr[9] or "All Plant") if len(nr) > 9 else "All Plant",
            "is_read": i_read,
            "seen_count": len(reader_ids),
            "total_staff": total_staff,
        }
        if can_manage:
            item["readers"] = readers
            item["unread_staff"] = [
                {"user_id": s["user_id"], "staff_name": s["staff_name"], "department": s["department"]}
                for s in staff_list if s["user_id"] not in reader_ids
            ]
        items.append(item)

    return jsonify({
        "ok": True,
        "canPost": can_manage,
        "categories": list(NOTICE_CATEGORIES),
        "unreadCount": unread_cnt,
        "totalStaff": total_staff,
        "notices": items,
    })


@app.route("/api/notices", methods=["POST"])
@require_module("plant_notice_board")
def api_create_notice():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _can_manage_notices(data, actor):
        return jsonify({"error": "Only Admin or Manager can post plant notices."}), 403

    body = request.get_json(silent=True) or {}
    title = str(body.get("title", "")).strip()[:140]
    category = str(body.get("category", "Factory Circular")).strip()
    notice_dept = str(body.get("department", "All Plant") or "All Plant").strip()[:80]
    message = str(body.get("body", "")).strip()[:2000]
    is_pinned = 1 if bool(body.get("is_pinned", False)) else 0

    if len(title) < 3:
        return jsonify({"error": "Enter a Notice Title (min 3 characters)."}), 400
    if category not in NOTICE_CATEGORIES:
        category = "Factory Circular"
    if len(message) < 3:
        return jsonify({"error": "Enter the Notice message details."}), 400

    now_dt = now_ist()
    ts_ist = now_dt.strftime("%d/%m/%Y, %I:%M:%S %p IST")
    work_date = now_dt.strftime("%Y-%m-%d")
    actor_name = str(actor.get("name") or actor.get("loginId") or "Admin").strip()
    actor_uid = str(actor.get("id", "")).strip()
    actor_dept = _staff_department_label(actor)

    with get_conn() as conn:
        cur = conn.execute(
            """
            INSERT INTO plant_notices (
                title, category, body, is_pinned, posted_by, posted_by_id, posted_at_ist, work_date, department
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (title, category, message, is_pinned, actor_name, actor_uid, ts_ist, work_date, notice_dept),
        )
        new_id = cur.lastrowid
        # Auto-mark poster as having read their own notice
        conn.execute(
            """
            INSERT OR IGNORE INTO plant_notice_reads (notice_id, user_id, staff_name, department, read_at_ist)
            VALUES (?, ?, ?, ?, ?)
            """,
            (new_id, actor_uid, actor_name, actor_dept, ts_ist),
        )
        conn.commit()

    data.setdefault("audit", []).insert(0, {
        "id": f"nt_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor_name} ({actor.get('role', '')})",
        "action": "Plant Notice Posted",
        "shop": category,
        "ref": f"#{new_id} · {title[:50]}",
        "detail": "Pinned" if is_pinned else "Standard",
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_nt_{int(time.time()*1000)}",
        "type": "update",
        "title": f"{'📌 ' if is_pinned else '📢 '}{category}: {title}",
        "detail": message[:160],
        "roles": None,
        "by": actor_name,
        "byId": actor_uid,
        "at": now_dt.strftime("%I:%M %p"),
        "date": work_date,
        "readBy": [actor_uid],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)

    _send_module_telegram_alert(
        f"{category}: {title}",
        message[:600],
        actor_name=actor_name,
        category="update",
    )

    return jsonify({"ok": True, "id": new_id, "unreadCount": _get_unread_notices_count(actor_uid)}), 201


@app.route("/api/notices/<int:nid>/read", methods=["POST"])
@require_module("plant_notice_board")
def api_mark_notice_read(nid):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required."}), 401

    uid_v = str(actor.get("id", "")).strip()
    staff_name = str(actor.get("name") or actor.get("loginId") or "Staff").strip()
    dept = _staff_department_label(actor)
    ts_ist = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p IST")

    with get_conn() as conn:
        exists = conn.execute("SELECT id FROM plant_notices WHERE id = ?", (nid,)).fetchone()
        if not exists:
            return jsonify({"error": "Notice not found."}), 404
        conn.execute(
            """
            INSERT OR IGNORE INTO plant_notice_reads (notice_id, user_id, staff_name, department, read_at_ist)
            VALUES (?, ?, ?, ?, ?)
            """,
            (nid, uid_v, staff_name, dept, ts_ist),
        )
        seen_cnt = conn.execute(
            "SELECT COUNT(DISTINCT user_id) FROM plant_notice_reads WHERE notice_id = ?", (nid,)
        ).fetchone()[0]
        conn.commit()

    return jsonify({
        "ok": True,
        "notice_id": nid,
        "seen_count": int(seen_cnt or 0),
        "unreadCount": _get_unread_notices_count(uid_v),
    })


@app.route("/api/notices/<int:nid>/pin", methods=["POST"])
@require_module("plant_notice_board")
def api_toggle_notice_pin(nid):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _can_manage_notices(data, actor):
        return jsonify({"error": "Only Admin or Manager can pin or unpin notices."}), 403

    with get_conn() as conn:
        row = conn.execute("SELECT is_pinned FROM plant_notices WHERE id = ?", (nid,)).fetchone()
        if not row:
            return jsonify({"error": "Notice not found."}), 404
        new_pin = 0 if int(row[0]) == 1 else 1
        conn.execute("UPDATE plant_notices SET is_pinned = ? WHERE id = ?", (new_pin, nid))
        conn.commit()
    return jsonify({"ok": True, "is_pinned": bool(new_pin)})


@app.route("/api/notices/<int:nid>", methods=["DELETE"])
@require_module("plant_notice_board")
def api_delete_notice(nid):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _can_manage_notices(data, actor):
        return jsonify({"error": "Only Admin or Manager can delete notices."}), 403

    with get_conn() as conn:
        cur = conn.execute("DELETE FROM plant_notices WHERE id = ?", (nid,))
        conn.execute("DELETE FROM plant_notice_reads WHERE notice_id = ?", (nid,))
        conn.commit()
    if cur.rowcount == 0:
        return jsonify({"error": "Notice not found."}), 404
    return jsonify({"ok": True})


@app.route("/api/backup", methods=["GET"])
def api_backup():
    data, current_v, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can download full database backup."}), 403
    today = now_ist().strftime("%Y-%m-%d")
    return Response(
        json.dumps(_sanitize_state(data, actor=actor), indent=2),
        mimetype="application/json",
        headers={"Content-Disposition": f"attachment; filename=triveni-ppc-backup-{today}-v{current_v}.json"},
    )


for _boot_try in range(3):
    try:
        init_db()
        break
    except sqlite3.OperationalError as _boot_err:
        if _boot_try == 2:
            print(f"[Boot] init_db warning after retries: {_boot_err}", flush=True)
        else:
            time.sleep(0.6)
_maybe_auto_announce_update(on_startup=True)

if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    app.run(host="0.0.0.0", port=port)
