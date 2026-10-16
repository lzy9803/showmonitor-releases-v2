#!/usr/bin/env python3
"""
Show Monitor - live online/offline monitoring for show-network devices.

Runs on the show laptop, checks every device by ping or TCP port, and serves a
dashboard in the browser (also viewable from phones on the same network).

Pure Python standard library - no pip installs needed. Python 3.8+.

    python show_monitor.py                  # start, open browser
    python show_monitor.py --port 9000      # different port
    python show_monitor.py --local-only     # only this laptop can open the dashboard
    python show_monitor.py --allow-remote-edit   # let phones/other PCs edit devices too
"""

import argparse
import base64
import csv
import ctypes
import hashlib
import io
import ipaddress
import json
import math
import os
import platform
import re
import socket
import struct
import subprocess
import sys
import threading
import time
import uuid
import webbrowser
import ssl
import urllib.error
import urllib.request
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta
from html import escape as html_escape
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qsl

APP_NAME = "Show Monitor"
APP_VERSION = "2.0.3"

IS_WINDOWS = platform.system() == "Windows"
IS_MAC = platform.system() == "Darwin"
FROZEN = getattr(sys, "frozen", False)  # True when built as .exe with PyInstaller

# Where user data lives (next to the script / exe) and where bundled files live
BASE_DIR = os.path.dirname(sys.executable if FROZEN else os.path.abspath(__file__))
RES_DIR = getattr(sys, "_MEIPASS", BASE_DIR)
CONFIG_PATH = os.path.join(BASE_DIR, "devices.json")
LOG_DIR = os.path.join(BASE_DIR, "logs")
DASHBOARD_FILE = "dashboard.html"  # optional override; the dashboard is built into this file

# The dashboard page, built in (gzip + base64) so the program works as a single file.
DASHBOARD_B64 = (
    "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"
    "gfAXIKC7f/o/3ZNIf7dlCAA="
)

# Where new versions come from: GitHub "owner/repo" and / or web addresses (a folder holding latest.json + show_monitor.py),
# comma-separated, tried in order. Filled in by make_release.py from release.json. Empty (the working copy) = never updates itself.
UPDATE_REPO = "lzy9803/showmonitor-releases-v2"
UPDATE_API = os.environ.get("SHOWMON_UPDATE_API", "https://api.github.com")
BACKUP_DIR = os.path.join(BASE_DIR, "backup")
PORT_BUSY_EXIT = 3        # exit code for "port already in use" (an update is not rolled back for that)
UPDATE_STATUS = {"at": None, "text": ""}
# The Show Monitor Agents, signed, built in by make_release.py so agents can update themselves from here.
AGENT_BUNDLE = (
    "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"
    "ncvla7VVkCbzp9kcUDeH//q/TmiLkPCXAAA="
)
SIGNING_KEY_PATH = os.path.join(os.path.expanduser("~"), ".showmonitor", "agent_signing_key.json")

HISTORY_LEN = 60          # checks kept per device for the sparkline / loss %
MAX_SCAN_HOSTS = 1024     # biggest range the network scan accepts (a /22)
MAX_BULK = 500            # most devices accepted in one "Add multiple"
MAX_EVENTS = 2000         # events kept in memory
DEFAULT_SETTINGS = {
    "interval": 2.0,       # seconds between check rounds
    "timeout_ms": 1000,    # per-check timeout
    "fail_threshold": 3,   # consecutive failures before a device is marked OFFLINE
    "warn_latency_ms": 50, # latency above this shows as "slow"
    "watch_new": True,     # auto-detect: scan + identify the network in the background
    "watch_minutes": 5,    # how often
    "problems_first": False,  # keep your order (False) or float problems to the top (True)
    "hot_c": 85,           # PC stats: warn when a CPU / GPU is this hot (deg C)
    "busy_pct": 95,        # PC stats: warn when the CPU stays this busy for 30 s
}
POWER_METHODS = ("none", "pjlink", "wol", "command", "http")
POWER_GRACE = {"pjlink": 90, "wol": 240, "command": 90, "http": 90, "none": 60}  # seconds to start up
POWER_OFF_GRACE = float(os.environ.get("SHOWMON_POWER_OFF_GRACE") or 90)  # s after our own switch off: a projector
                                                                           # still saying "On" isn't "switched on elsewhere"
GROUP_COLORS = ["#4C8DFF", "#A78BFA", "#2DD4BF", "#FB923C", "#FACC15", "#38BDF8",
                "#A3E635", "#818CF8", "#22D3EE", "#FDBA74", "#94A3B8"]
CHECK_TYPES = ("ping", "tcp", "pjlink", "command", "http")
SIGNAL_CHECKS = ("pjlink", "command", "http")
SIGNAL_MIN_GAP = 1.5       # min seconds between sessions to the same device (protects control ports at fast intervals)
SIGNAL_THRESHOLD = 2       # consecutive "no signal" reads before alarming (input switching blips)


# --------------------------------------------------------------------------- #
#  Checks
# --------------------------------------------------------------------------- #

_TIME_RE = re.compile(r"([=<])\s*([\d.,]+)\s*ms", re.IGNORECASE)


_TTL_RE = re.compile(r"ttl[=:]\s*(\d+)", re.IGNORECASE)


def ping_once(host, timeout_ms, want_ttl=False):
    """Ping a host once. Returns latency in ms, or None if no reply.
    With want_ttl=True returns (latency, ttl) - TTL hints at the OS (128 Windows, 64 phones/Mac/Linux)."""
    if IS_WINDOWS:
        cmd = ["ping", "-n", "1", "-w", str(int(timeout_ms)), host]
    elif IS_MAC:
        cmd = ["ping", "-c", "1", "-W", str(int(timeout_ms)), host]
    else:
        cmd = ["ping", "-c", "1", "-W", str(max(1, int(round(timeout_ms / 1000.0)))), host]

    kwargs = {}
    if IS_WINDOWS:
        kwargs["creationflags"] = 0x08000000  # CREATE_NO_WINDOW - no console flashing

    started = time.perf_counter()
    try:
        proc = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            timeout=timeout_ms / 1000.0 + 3,
            **kwargs
        )
    except (subprocess.TimeoutExpired, OSError):
        return (None, None) if want_ttl else None
    elapsed = (time.perf_counter() - started) * 1000.0
    out = proc.stdout or ""

    # Windows returns exit code 0 even for "Destination host unreachable",
    # so the reliable success marker is "TTL=" (present in every language).
    if IS_WINDOWS:
        ok = "TTL=" in out.upper()
    else:
        ok = proc.returncode == 0
    if not ok:
        return (None, None) if want_ttl else None

    value = elapsed
    match = _TIME_RE.search(out)  # "time=12ms", "time<1ms", "时间<1ms", "time=0.42 ms"
    if match:
        try:
            value = float(match.group(2).replace(",", "."))
            if match.group(1) == "<":
                value = min(value, 1.0) * 0.5
        except ValueError:
            value = elapsed
    if want_ttl:
        ttl_m = _TTL_RE.search(out)
        return value, (int(ttl_m.group(1)) if ttl_m else None)
    return value


class _TcpInfoV0(ctypes.Structure):          # Windows TCP_INFO_v0 (mstcpip.h), for SIO_TCP_INFO
    _fields_ = [("State", ctypes.c_int), ("Mss", ctypes.c_ulong), ("ConnectionTimeMs", ctypes.c_ulonglong),
                ("TimestampsEnabled", ctypes.c_ubyte), ("RttUs", ctypes.c_ulong), ("MinRttUs", ctypes.c_ulong),
                ("BytesInFlight", ctypes.c_ulong), ("Cwnd", ctypes.c_ulong), ("SndWnd", ctypes.c_ulong), ("RcvWnd", ctypes.c_ulong),
                ("RcvBuf", ctypes.c_ulong), ("BytesOut", ctypes.c_ulonglong), ("BytesIn", ctypes.c_ulonglong),
                ("BytesReordered", ctypes.c_ulong), ("BytesRetrans", ctypes.c_ulong), ("FastRetrans", ctypes.c_ulong),
                ("DupAcksIn", ctypes.c_ulong), ("TimeoutEpisodes", ctypes.c_ulong), ("SynRetrans", ctypes.c_ubyte)]


_WS2 = []


def kernel_rtt_ms(sock):
    """The connection's round trip as the operating system measured it (SYN -> SYN-ACK), in ms, or None.
    A Python timer around connect() also counts the wait for this program's next turn: on the busy Osaka Pi (camera
    pictures, audio meters) that added 12-20 ms to every projector that really answered in < 1 ms (16 Oct 2026)."""
    try:
        if IS_WINDOWS:
            if not _WS2:
                ws2 = ctypes.WinDLL("ws2_32")
                ws2.WSAIoctl.argtypes = [ctypes.c_size_t, ctypes.c_ulong, ctypes.c_void_p, ctypes.c_ulong, ctypes.c_void_p,
                                         ctypes.c_ulong, ctypes.POINTER(ctypes.c_ulong), ctypes.c_void_p, ctypes.c_void_p]
                _WS2.append(ws2)
            version, info, got = ctypes.c_ulong(0), _TcpInfoV0(), ctypes.c_ulong(0)
            if _WS2[0].WSAIoctl(sock.fileno(), 0xD8000027, ctypes.byref(version), ctypes.sizeof(version),     # SIO_TCP_INFO
                                ctypes.byref(info), ctypes.sizeof(info), ctypes.byref(got), None, None) == 0:
                return info.RttUs / 1000.0
        elif hasattr(socket, "TCP_INFO"):     # Linux: struct tcp_info, tcpi_rtt (microseconds) at byte 68
            raw = sock.getsockopt(socket.IPPROTO_TCP, socket.TCP_INFO, 104)
            if len(raw) >= 72:
                return struct.unpack_from("I", raw, 68)[0] / 1000.0
    except (OSError, ValueError, AttributeError, struct.error):
        pass
    return None


def connect_ms(sock, elapsed_ms):
    """Connect time to report: the system's own round trip when it has one (never more than the timer saw), else the timer."""
    rtt = kernel_rtt_ms(sock)
    return elapsed_ms if rtt is None else min(rtt, elapsed_ms)


def tcp_once(host, port, timeout_ms):
    """Open a TCP connection. Returns connect time in ms, or None on failure."""
    started = time.perf_counter()
    try:
        with socket.create_connection((host, int(port)), timeout=timeout_ms / 1000.0) as sock:
            return connect_ms(sock, (time.perf_counter() - started) * 1000.0)
    except (OSError, ValueError):
        return None


# --------------------------------------------------------------------------- #
#  Signal checks: PJLink (projectors/displays), control commands, web APIs
# --------------------------------------------------------------------------- #

PJLINK_PORT = 4352
PJLINK_INPUT_TYPES = {"1": "RGB", "2": "Video", "3": "Digital", "4": "Storage", "5": "Network", "6": "Internal"}
PJLINK_POWER = {"0": "Standby", "1": "On", "2": "Cooling down", "3": "Warming up"}
PJLINK_ERRORS = ["Fan", "Lamp", "Temperature", "Cover open", "Filter", "Other"]


class PJLinkAuthError(Exception):
    pass


class _LineSock(object):
    """Read CR- or LF-terminated lines from a socket."""

    def __init__(self, sock):
        self.sock, self.buf = sock, b""

    def readline(self):
        while True:
            cut = [i for i in (self.buf.find(b"\r"), self.buf.find(b"\n")) if i >= 0]
            if cut:
                idx = min(cut)
                line, self.buf = self.buf[:idx], self.buf[idx + 1:]
                line = line.decode("utf-8", "replace").strip()
                if line:
                    return line
                continue
            chunk = self.sock.recv(1024)
            if not chunk:
                line, self.buf = self.buf.decode("utf-8", "replace").strip(), b""
                if line:
                    return line
                raise ConnectionError("connection closed")
            self.buf += chunk
            if len(self.buf) > 8192:
                raise ConnectionError("reply too long")


def pjlink_check(host, port, password, timeout_ms, cache):
    """One PJLink session (class 1 + 2). Reachable -> latency; signal from IRES (class 2)."""
    timeout = timeout_ms / 1000.0
    started = time.perf_counter()
    try:
        sock = socket.create_connection((host, int(port or PJLINK_PORT)), timeout=timeout)
    except (OSError, ValueError):
        return {"latency": None}
    latency = connect_ms(sock, (time.perf_counter() - started) * 1000.0)
    raw, info = [], {}
    sock.settimeout(max(timeout, 2.5))  # projectors can be slow to answer
    ls = _LineSock(sock)
    state = {"prefix": ""}

    def ask(cmd):
        sock.sendall((state["prefix"] + cmd + "\r").encode("ascii", "replace"))
        state["prefix"] = ""
        reply = ls.readline()
        raw.append("%s  ->  %s" % (cmd, reply))
        if reply.upper().startswith("PJLINK ERRA"):
            raise PJLinkAuthError()
        if "=" in reply:
            value = reply.split("=", 1)[1].strip()
            return None if value.upper().startswith("ERR") else value
        return None

    try:
        greet = ls.readline()
        raw.append("greeting  ->  " + greet)
        parts = greet.split()
        if not parts or parts[0].upper() != "PJLINK":
            return {"latency": latency, "signal_ok": None, "signal_text": "Not PJLink",
                    "info": {"error": "This port answered, but it isn't PJLink."}, "raw": raw}
        if parts[1:2] == ["ERRA"]:
            raise PJLinkAuthError()
        if parts[1:2] == ["1"]:
            if not password:
                return {"latency": latency, "signal_ok": None, "signal_text": "Password needed",
                        "info": {"error": "PJLink password needed - add it in the device settings."}, "raw": raw}
            state["prefix"] = hashlib.md5(((parts[2] if len(parts) > 2 else "") + password).encode("utf-8")).hexdigest()
        if "class" not in cache:
            cache["class"] = ask("%1CLSS ?") or "1"
            cache["name"] = ask("%1NAME ?") or ""
            cache["maker"] = ask("%1INF1 ?") or ""
            cache["model"] = ask("%1INF2 ?") or ""
        cls2 = cache["class"].strip().startswith("2")
        info.update({"class": cache["class"], "maker": cache.get("maker", ""), "model": cache.get("model", ""),
                     "pj_name": cache.get("name", "")})
        power = ask("%1POWR ?")
        info["power"] = PJLINK_POWER.get(power or "", "Unknown")
        resolution = None
        if power == "1":
            code = ask("%2INPT ?" if cls2 else "%1INPT ?")
            if code:
                info["input"] = code
                info["input_type"] = PJLINK_INPUT_TYPES.get(code[:1], "Input")
                names = cache.setdefault("input_names", {})
                if cls2 and code not in names:
                    names[code] = ask("%2INNM ?" + code) or ""
                info["input_name"] = names.get(code, "")
                info["input_label"] = info["input_name"] or "%s %s" % (info["input_type"], code[1:])
            if cls2:
                resolution = ask("%2IRES ?")
                info["resolution"] = resolution or ""
            mute = ask("%1AVMT ?") or ""
            info["video_muted"] = mute in ("11", "31")
            info["audio_muted"] = mute in ("21", "31")
        errs = ask("%1ERST ?") or ""
        info["errors"] = []
        for i, ch in enumerate(errs[:6]):
            if ch in "12":
                info["errors"].append("%s %s" % (PJLINK_ERRORS[i], "warning" if ch == "1" else "error"))
        if time.time() - cache.get("lamp_at", 0) > 60:
            lamp = ask("%1LAMP ?") or ""
            cache["lamp_at"] = time.time()
            try:
                cache["lamp_hours"] = int(lamp.split()[0])
            except (ValueError, IndexError):
                cache["lamp_hours"] = None
        info["lamp_hours"] = cache.get("lamp_hours")
        if time.time() - cache.get("inputs_at", 0) > 600:
            listing = ask("%2INST ?" if cls2 else "%1INST ?") or ""
            cache["inputs"] = [c for c in listing.upper().split() if re.fullmatch(r"[1-9][1-9A-Z]", c)][:24]
            cache["inputs_at"] = time.time()
            if cls2:
                names = cache.setdefault("input_names", {})
                for c in cache["inputs"]:
                    if c not in names:
                        names[c] = ask("%2INNM ?" + c) or ""
        names = cache.get("input_names", {})
        info["inputs"] = [{"code": c, "label": names.get(c) or "%s %s" % (PJLINK_INPUT_TYPES.get(c[:1], "Input"), c[1:])}
                          for c in cache.get("inputs", [])]
        if power != "1":
            sig_ok, sig_text = None, info["power"]
        elif cls2 and resolution is not None:
            if resolution == "-":
                sig_ok, sig_text = False, "No signal"
            elif resolution == "*":
                sig_ok, sig_text = True, "Signal (unknown format)"
            else:
                sig_ok, sig_text = True, resolution
        elif cls2:
            sig_ok, sig_text = None, "Signal unknown"
        else:
            sig_ok, sig_text = None, "Input only (PJLink class 1 can't report signal)"
        return {"latency": latency, "signal_ok": sig_ok, "signal_text": sig_text, "info": info, "raw": raw}
    except PJLinkAuthError:
        cache.pop("class", None)
        return {"latency": latency, "signal_ok": None, "signal_text": "Wrong password",
                "info": {"error": "PJLink password was rejected."}, "raw": raw}
    except (OSError, ConnectionError, ValueError, IndexError):
        return {"latency": latency, "signal_ok": None, "signal_text": "No PJLink reply",
                "info": {"error": "Connected, but the projector didn't answer PJLink commands."}, "raw": raw}
    finally:
        try:
            sock.close()
        except OSError:
            pass


_ESC_RE = re.compile(r"\\(x[0-9a-fA-F]{2}|r|n|t|\\)")


def decode_escapes(text):
    """'GET STATUS\\r\\n' style escapes -> real characters (\\r \\n \\t \\xHH \\\\)."""
    def sub(m):
        t = m.group(1)
        return {"r": "\r", "n": "\n", "t": "\t", "\\": "\\"}.get(t) or chr(int(t[1:], 16))
    return _ESC_RE.sub(sub, text or "")


def match_reply(expect, text):
    """(ok, shown_text). 'expect' is plain text or a regular expression; a (group) is shown."""
    if not expect:
        lines = text.strip().splitlines()
        return True, (lines[0][:120] if lines else "")
    try:
        m = re.search(expect, text, re.I | re.M)
    except re.error:
        found = expect.lower() in text.lower()
        return found, (expect if found else "")
    if not m:
        return False, ""
    shown = m.group(1) if m.groups() and m.group(1) is not None else m.group(0)
    return True, shown.strip()[:120]


def command_check(host, port, command, expect, timeout_ms):
    """Send a control command over TCP and check the reply."""
    started = time.perf_counter()
    try:
        sock = socket.create_connection((host, int(port)), timeout=timeout_ms / 1000.0)
    except (OSError, ValueError, TypeError):
        return {"latency": None}
    latency = connect_ms(sock, (time.perf_counter() - started) * 1000.0)
    data = b""
    try:
        payload = decode_escapes(command)
        if payload:
            sock.sendall(payload.encode("latin-1", "replace"))
        sock.settimeout(0.25)
        deadline = time.time() + max(1.5, timeout_ms / 1000.0)
        while time.time() < deadline and len(data) < 65536:
            try:
                chunk = sock.recv(4096)
            except socket.timeout:
                if data and not expect:
                    break
                continue
            if not chunk:
                break
            data += chunk
            if expect and match_reply(expect, data.decode("utf-8", "replace"))[0]:
                break
    except OSError:
        pass
    finally:
        try:
            sock.close()
        except OSError:
            pass
    text = data.decode("utf-8", "replace")
    ok, shown = match_reply(expect, text)
    if not ok:
        shown = "Reply didn't match" if data else "No reply"
    return {"latency": latency, "signal_ok": ok, "signal_text": shown,
            "info": {"reply": text.strip()[:300]}, "raw": [text[:2000] or "(no reply)"]}


_HTTP_OPENER = urllib.request.build_opener(
    urllib.request.ProxyHandler({}),                       # show networks: never use a proxy
    urllib.request.HTTPSHandler(context=ssl._create_unverified_context()))  # device certs are self-signed


def http_check(host, port, path, expect, timeout_ms):
    """Fetch a URL from the device's web API and check the reply."""
    path = (path or "/").strip()
    if path.lower().startswith(("http://", "https://")):
        url = path
    else:
        url = "http://%s%s%s" % (host, (":%d" % int(port)) if port else "", path if path.startswith("/") else "/" + path)
    started = time.perf_counter()
    try:
        resp = _HTTP_OPENER.open(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}),
                                 timeout=max(1.5, timeout_ms / 1000.0))
        code, body = resp.getcode(), resp.read(262144)
    except urllib.error.HTTPError as exc:
        code = exc.code
        try:
            body = exc.read(65536)
        except Exception:
            body = b""
    except (urllib.error.URLError, OSError, ValueError):
        return {"latency": None}
    latency = (time.perf_counter() - started) * 1000.0
    text = body.decode("utf-8", "replace")
    if expect:
        ok, shown = match_reply(expect, text)
        if not ok:
            shown = "HTTP %d, reply didn't match" % code
    else:
        ok, shown = 200 <= code < 400, "HTTP %d" % code
    return {"latency": latency, "signal_ok": ok, "signal_text": shown,
            "info": {"reply": text.strip()[:300], "http": code}, "raw": ["%s -> HTTP %d" % (url, code), text[:2000]]}


def pjlink_command(host, port, password, command, timeout_ms=3000):
    """Send one PJLink command (e.g. '%1POWR 1'). Returns (ok, message)."""
    try:
        sock = socket.create_connection((host, int(port or PJLINK_PORT)), timeout=timeout_ms / 1000.0)
    except (OSError, ValueError):
        return False, "No answer on the PJLink port"
    try:
        sock.settimeout(max(3.0, timeout_ms / 1000.0))
        ls = _LineSock(sock)
        greet = ls.readline()
        parts = greet.split()
        if not parts or parts[0].upper() != "PJLINK":
            return False, "That port isn't PJLink"
        prefix = ""
        if parts[1:2] == ["1"]:
            if not password:
                return False, "PJLink password needed"
            prefix = hashlib.md5(((parts[2] if len(parts) > 2 else "") + password).encode("utf-8")).hexdigest()
        sock.sendall((prefix + command + "\r").encode("ascii", "replace"))
        reply = ls.readline()
        if reply.upper().startswith("PJLINK ERRA"):
            return False, "PJLink password was rejected"
        value = reply.split("=", 1)[1].strip().upper() if "=" in reply else reply
        meanings = {"OK": "OK", "ERR1": "command not supported", "ERR2": "bad parameter",
                    "ERR3": "projector busy (warming up / cooling down) - try again in a moment", "ERR4": "projector reports a failure"}
        return value == "OK", meanings.get(value, reply)
    except (OSError, ConnectionError, IndexError) as exc:
        return False, "PJLink error: %s" % exc
    finally:
        try:
            sock.close()
        except OSError:
            pass


def wake_on_lan(mac):
    """Send a Wake-on-LAN magic packet out of every network card (broadcast)."""
    digits = re.sub(r"[^0-9A-Fa-f]", "", mac or "")
    if len(digits) != 12:
        return False, "Wake-on-LAN needs the device's MAC address (set it in the device settings)"
    packet = b"\xff" * 6 + bytes.fromhex(digits) * 16
    sent = 0
    targets = []
    for n in local_networks():
        if n.get("kind") == "virtual":
            continue
        try:
            targets.append((n["ip"], str(ipaddress.IPv4Network(n["cidr"]).broadcast_address)))
        except ValueError:
            pass
    targets.append(("", "255.255.255.255"))
    for src, bcast in targets:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            s.bind((src, 0))
            for port in (9, 7):
                for dest in {bcast, "255.255.255.255"}:
                    s.sendto(packet, (dest, port))
                    sent += 1
            s.close()
        except OSError:
            continue
    if not sent:
        return False, "Couldn't send the Wake-on-LAN packet"
    return True, "Wake-on-LAN sent to %s (needs Wake-on-LAN enabled in its BIOS / network card)" % ":".join(
        digits[i:i + 2] for i in range(0, 12, 2)).upper()


SHUTDOWN_HELP = {
    53: "can't reach that PC's file sharing (Windows error 53). On that PC: set the network to Private and turn on "
        "File and printer sharing (or allow 'File and Printer Sharing' + 'Remote Shutdown' in its firewall).",
    67: "the PC's network name wasn't found (error 67). Check the IP and that File and printer sharing is on.",
    5: "access denied (error 5). Enter an admin username + password of THAT PC in its power settings. For a local "
       "(non-domain) account, also run the LocalAccountTokenFilterPolicy command from the README on that PC once.",
    1326: "wrong username or password for that PC (error 1326).",
    1219: "Windows already has a connection to that PC with a different login (error 1219). Run 'net use * /delete' "
          "on this laptop, then try again.",
    1115: "that PC is already shutting down.",
    1190: "a shutdown is already scheduled on that PC.",
    1722: "the PC's remote-control service (RPC) isn't reachable (error 1722). Allow 'Remote Shutdown' in its firewall.",
}


def _win_error(text):
    m = re.search(r"\((\d+)\)\s*\.?\s*$", text or "") or re.search(r"(?:error|错误)\s*(\d+)", text or "", re.I)
    return int(m.group(1)) if m else None


def linux_shutdown(host, username="", password=""):
    """Show Monitor on a Raspberry Pi / Linux: shut a Windows PC down with Samba's 'net rpc shutdown'."""
    import shutil
    exe = shutil.which("net")
    if not exe:
        return False, "Remote shutdown from Linux needs Samba tools: sudo apt install samba-common-bin"
    if not username:
        return False, "From a Raspberry Pi / Linux, remote shutdown needs the Windows admin user and password of that PC (device settings)"
    if tcp_once(host, 445, 1500) is None:
        return False, ("port 445 on %s is closed, so Windows remote shutdown can't get in. %s"
                       % (host, SHUTDOWN_HELP[53].split("). ", 1)[-1]))
    user, domain = username, None
    if "\\" in username:
        domain, user = username.split("\\", 1)
    cmd = [exe, "rpc", "shutdown", "-I", host, "-U", user, "-f", "-t", "0", "-C", "Show Monitor"]
    if domain:
        cmd += ["-W", domain]
    env = dict(os.environ, PASSWD=password or "")   # password via the environment, not the process list
    try:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace",
                              timeout=25, env=env, stdin=subprocess.DEVNULL)
    except (OSError, subprocess.TimeoutExpired) as exc:
        return False, "Shutdown failed: %s" % exc
    out = (proc.stdout or "").strip()
    if proc.returncode == 0 and "fail" not in out.lower():
        return True, "Shutdown sent"
    if "LOGON_FAILURE" in out:
        return False, "login to %s failed: wrong Windows username or password" % host
    if "ACCESS_DENIED" in out:
        return False, SHUTDOWN_HELP.get(5) or "access denied - needs an admin account of that PC"
    return False, (out.splitlines()[-1] if out else "Shutdown refused")[:200] + " - needs an admin account of that PC and remote shutdown allowed"


def windows_shutdown(host, username="", password=""):
    """Remote shutdown of a Windows PC. Checks the way in first (port 445), optionally logs in with an
    admin account of that PC, and explains failures in plain words."""
    if not IS_WINDOWS:
        return linux_shutdown(host, username, password)
    if tcp_once(host, 445, 1500) is None:
        return False, ("port 445 on %s is closed, so Windows remote shutdown can't get in. %s"
                       % (host, SHUTDOWN_HELP[53].split("). ", 1)[-1]))
    unc = "\\\\" + host
    flags = {"stdout": subprocess.PIPE, "stderr": subprocess.STDOUT, "text": True, "errors": "replace",
             "timeout": 20, "creationflags": 0x08000000}
    logged_in = False
    try:
        if username:
            user = username if ("\\" in username or "@" in username) else "%s\\%s" % (host, username)
            proc = subprocess.run(["net", "use", unc + "\\IPC$", password or "", "/user:" + user, "/persistent:no"], **flags)
            if proc.returncode != 0:
                code = _win_error(proc.stdout)
                return False, "login to %s failed: %s" % (host, SHUTDOWN_HELP.get(code) or (proc.stdout or "").strip()[:200])
            logged_in = True
        proc = subprocess.run(["shutdown", "/s", "/f", "/t", "0", "/m", unc], **flags)
        out = (proc.stdout or "").strip()
        if proc.returncode == 0:
            return True, "Shutdown sent"
        code = _win_error(out)
        return False, SHUTDOWN_HELP.get(code) or ((out or "Shutdown refused")[:200] +
                                                 " - needs an admin account of that PC and remote shutdown allowed")
    except (OSError, subprocess.TimeoutExpired) as exc:
        return False, "Shutdown failed: %s" % exc
    finally:
        if logged_in:
            try:
                subprocess.run(["net", "use", unc + "\\IPC$", "/delete", "/y"], **flags)
            except (OSError, subprocess.TimeoutExpired):
                pass


def tcp_send(host, port, command, timeout_ms=3000):
    if not port:
        return False, "Set the port for the power commands"
    try:
        sock = socket.create_connection((host, int(port)), timeout=timeout_ms / 1000.0)
    except (OSError, ValueError):
        return False, "No answer on port %s" % port
    reply = b""
    try:
        sock.sendall(decode_escapes(command).encode("latin-1", "replace"))
        sock.settimeout(0.6)
        try:
            reply = sock.recv(2048)
        except socket.timeout:
            pass
    except OSError as exc:
        return False, "Send failed: %s" % exc
    finally:
        try:
            sock.close()
        except OSError:
            pass
    text = reply.decode("utf-8", "replace").strip()
    return True, ("sent, device replied: " + text[:80]) if text else "sent"


def http_request(host, port, target, timeout_ms=4000):
    method, url = "GET", (target or "").strip()
    if url.upper().startswith(("POST ", "PUT ")):
        method, url = url.split(" ", 1)
        method, url = method.upper(), url.strip()
    if not url.lower().startswith(("http://", "https://")):
        url = "http://%s%s%s" % (host, (":%d" % int(port)) if port else "", url if url.startswith("/") else "/" + url)
    try:
        req = urllib.request.Request(url, method=method, data=b"" if method != "GET" else None,
                                     headers={"User-Agent": "ShowMonitor"})
        code = _HTTP_OPENER.open(req, timeout=timeout_ms / 1000.0).getcode()
    except urllib.error.HTTPError as exc:
        return False, "HTTP %d from %s" % (exc.code, url)
    except (urllib.error.URLError, OSError, ValueError) as exc:
        return False, "No answer from %s (%s)" % (url, exc)
    return 200 <= code < 400, "HTTP %d" % code


def run_power_action(dev, on):
    method = dev.get("power_method") or "none"
    host = dev["host"]
    word = "on" if on else "off"
    if method == "pjlink":
        port = dev.get("port") if dev.get("check") == "pjlink" and dev.get("port") else PJLINK_PORT
        ok, msg = pjlink_command(host, port, dev.get("password", ""), "%1POWR " + ("1" if on else "0"))
        return ok, ("power on sent (PJLink) - warming up" if on else "standby sent (PJLink)") if ok else msg
    if method == "wol":
        return wake_on_lan(dev.get("mac", "")) if on else windows_shutdown(host, dev.get("shutdown_user", ""),
                                                                           dev.get("shutdown_password", ""))
    if method == "command":
        cmd = dev.get("power_on" if on else "power_off") or ""
        if not cmd:
            return False, "No power-%s command set" % word
        return tcp_send(host, dev.get("power_port") or dev.get("port"), cmd)
    if method == "http":
        target = dev.get("power_on" if on else "power_off") or ""
        if not target:
            return False, "No power-%s URL set" % word
        return http_request(host, dev.get("power_port") or (dev.get("port") if dev.get("check") == "http" else None), target)
    return True, "marked as switched %s" % word



# --------------------------------------------------------------------------- #
#  Cameras (PTZ view): one connection per camera, shared by every viewer
# --------------------------------------------------------------------------- #

CAM_MODES = ("none", "snapshot", "mjpeg", "ffmpeg", "ndi")
_SOI, _EOI = b"\xff\xd8", b"\xff\xd9"


def find_ffmpeg():
    import shutil
    for cand in (os.path.join(BASE_DIR, "ffmpeg.exe"), os.path.join(BASE_DIR, "ffmpeg", "bin", "ffmpeg.exe"),
                 os.path.join(BASE_DIR, "ffmpeg")):
        if os.path.isfile(cand):
            return cand
    return shutil.which("ffmpeg") or ""


def public_device(dev):
    """A device without its saved passwords (for sending to a browser)."""
    out = dict(dev)
    for key in ("password", "shutdown_password", "cam_password", "snmp_community", "matrix_password"):
        out["has_" + key] = bool(out.pop(key, ""))
    return out


_FFMPEG_CACHE = {"at": 0.0, "ok": False}


def ffmpeg_available():
    if time.time() - _FFMPEG_CACHE["at"] > 30:
        _FFMPEG_CACHE["ok"], _FFMPEG_CACHE["at"] = bool(find_ffmpeg()), time.time()
    return _FFMPEG_CACHE["ok"]


def camera_url(dev):
    """The camera URL with {ip} filled in; a bare path like /snapshot.jpg means http://<device IP>/snapshot.jpg."""
    url = (dev.get("cam_url") or "").strip().replace("{ip}", dev.get("host", "")).replace("{host}", dev.get("host", ""))
    if not url:
        return ""
    if "://" in url:
        return url
    return "http://%s%s" % (dev["host"], url if url.startswith("/") else "/" + url)


def redact(text, password=""):
    """Never show camera logins in errors (ffmpeg likes to print the whole rtsp://user:pass@ URL)."""
    text = re.sub(r"(://)[^/@\s]+@", r"\1***@", text or "")
    if password and len(password) >= 3:
        text = text.replace(password, "***")
    return text


def _cam_opener(url, user, password):
    handlers = [urllib.request.ProxyHandler({}), urllib.request.HTTPSHandler(context=ssl._create_unverified_context())]
    if user:
        mgr = urllib.request.HTTPPasswordMgrWithDefaultRealm()
        mgr.add_password(None, url, user, password or "")
        handlers += [urllib.request.HTTPBasicAuthHandler(mgr), urllib.request.HTTPDigestAuthHandler(mgr)]
    return urllib.request.build_opener(*handlers)


def _jpeg_end(buf, start):
    """Index just past the JPEG that starts at buf[start], or -1 if it isn't all here yet.
    Header blocks are skipped by their length, so a thumbnail inside the EXIF block can't cut the picture short."""
    i, n = start + 2, len(buf)
    while True:
        if i + 4 > n:
            return -1
        if buf[i] != 0xFF:
            break                      # unusual file: fall back to a plain end-marker search
        marker = buf[i + 1]
        if marker == 0xFF:
            i += 1
            continue
        if marker == 0xD9:
            return i + 2
        if 0xD0 <= marker <= 0xD7 or marker == 0x01:
            i += 2
            continue
        i += 2 + ((buf[i + 2] << 8) | buf[i + 3])
        if marker == 0xDA:             # start of the picture data; the end marker can't hide in there
            break
    end = buf.find(_EOI, min(i, n))
    return -1 if end < 0 else end + 2


def jpeg_frames(read, stop):
    """Pull whole JPEG pictures out of a byte stream (MJPEG multipart, or ffmpeg's raw mjpeg output)."""
    buf = b""
    while not stop():
        chunk = read(65536)
        if not chunk:
            break
        buf += chunk
        while True:
            start = buf.find(_SOI)
            if start < 0:
                buf = buf[-1:]
                break
            if start:
                buf = buf[start:]
            end = _jpeg_end(buf, 0)
            if end < 0:
                if len(buf) > 16 * 1024 * 1024:
                    buf = b""
                break
            yield buf[:end]
            buf = buf[end:]


def jpeg_size(jpg):
    """(width, height) from a JPEG header, or None."""
    i, n = 2, len(jpg)
    while i + 9 < n and jpg[i] == 0xFF:
        marker = jpg[i + 1]
        if marker in (0xC0, 0xC1, 0xC2, 0xC3, 0xC5, 0xC6, 0xC7, 0xC9, 0xCA, 0xCB, 0xCD, 0xCE, 0xCF):
            return (jpg[i + 7] << 8) | jpg[i + 8], (jpg[i + 5] << 8) | jpg[i + 6]
        if marker == 0xFF:
            i += 1
            continue
        i += 2 + ((jpg[i + 2] << 8) | jpg[i + 3])
    return None


def ffmpeg_hint(text, stalled=None, password=""):
    text = redact(text, password)          # ffmpeg can print the login: hide it
    low = text.lower()
    if "401" in low or "unauthorized" in low:
        msg = "camera rejected the login - check the camera username/password"
    elif "404" in low or "not found" in low:
        msg = "camera says that stream doesn't exist - check the path in the URL"
    elif "refused" in low:
        msg = "camera refused the connection - check the port (RTSP is usually 554) and that RTSP is on in the camera"
    elif "timed out" in low or "timeout" in low or (stalled and stalled[0]):
        msg = "camera didn't send any video for 15 s - check the IP, port and stream path"
    elif stalled:
        msg = "the video froze for 10 s - restarting"
    elif "invalid data" in low or "unknown format" in low:
        msg = "that URL isn't a video stream ffmpeg understands"
    elif "no route" in low or "unreachable" in low:
        msg = "can't reach the camera (no route) - is the laptop on the camera's network?"
    else:
        msg = "no picture from the stream - check the URL"
    detail = text.strip()[-140:]
    return msg + (" (ffmpeg: %s)" % detail if detail else "")



# --------------------------------------------------------------------------- #
#  NDI: uses the free NDI runtime (comes with NDI Tools). Frames are taken from
#  NDI's low-bandwidth preview stream and turned into JPEG by ffmpeg.
# --------------------------------------------------------------------------- #

class _NdiSource(ctypes.Structure):
    _fields_ = [("p_ndi_name", ctypes.c_char_p), ("p_url_address", ctypes.c_char_p)]


class _NdiFindCreate(ctypes.Structure):
    _fields_ = [("show_local_sources", ctypes.c_bool), ("p_groups", ctypes.c_char_p), ("p_extra_ips", ctypes.c_char_p)]


class _NdiRecvCreate(ctypes.Structure):
    _fields_ = [("source_to_connect_to", _NdiSource), ("color_format", ctypes.c_int), ("bandwidth", ctypes.c_int),
                ("allow_video_fields", ctypes.c_bool), ("p_ndi_recv_name", ctypes.c_char_p)]


class _NdiVideoFrame(ctypes.Structure):
    _fields_ = [("xres", ctypes.c_int), ("yres", ctypes.c_int), ("FourCC", ctypes.c_uint32),
                ("frame_rate_N", ctypes.c_int), ("frame_rate_D", ctypes.c_int), ("picture_aspect_ratio", ctypes.c_float),
                ("frame_format_type", ctypes.c_int), ("timecode", ctypes.c_int64), ("p_data", ctypes.c_void_p),
                ("line_stride_in_bytes", ctypes.c_int), ("p_metadata", ctypes.c_char_p), ("timestamp", ctypes.c_int64)]


def _fourcc(code):
    return code[0] | (code[1] << 8) | (code[2] << 16) | (code[3] << 24)


NDI_PIX = {_fourcc(b"BGRA"): ("bgra", 4), _fourcc(b"BGRX"): ("bgr0", 4), _fourcc(b"RGBA"): ("rgba", 4),
           _fourcc(b"RGBX"): ("rgb0", 4), _fourcc(b"UYVY"): ("uyvy422", 2)}
NDI_HELP = "install NDI Tools (free, from ndi.video) on this laptop, then restart Show Monitor"


class Ndi(object):
    lock = threading.Lock()
    lib, error, version, tried_at = None, "", "", 0.0
    finder, finder_ips, want_ips = None, "", set()

    @classmethod
    def _candidates(cls):
        out = []
        if IS_WINDOWS:
            dll = "Processing.NDI.Lib.x64.dll" if sys.maxsize > 2 ** 32 else "Processing.NDI.Lib.x86.dll"
            out.append(os.path.join(BASE_DIR, dll))
            for var in ("NDI_RUNTIME_DIR_V6", "NDI_RUNTIME_DIR_V5", "NDI_RUNTIME_DIR_V4"):
                if os.environ.get(var):
                    out.append(os.path.join(os.environ[var], dll))
            pf = os.environ.get("ProgramFiles", r"C:\Program Files")
            for sub in (r"NDI\NDI 6 Runtime\v6", r"NDI\NDI 6 Tools\Runtime", r"NDI\NDI 5 Runtime\v5", r"NDI\NDI 5 Tools\Runtime",
                        r"NDI\NDI 6 SDK\Bin\x64", r"NDI\NDI 5 SDK\Bin\x64"):
                out.append(os.path.join(pf, sub, dll))
            out.append(dll)
        elif sys.platform == "darwin":
            out += [os.path.join(BASE_DIR, "libndi.dylib"), "/usr/local/lib/libndi.dylib",
                    "/Library/NDI SDK for Apple/lib/macOS/libndi.dylib", "libndi.dylib"]
            for var in ("NDI_RUNTIME_DIR_V6", "NDI_RUNTIME_DIR_V5"):
                if os.environ.get(var):
                    out.insert(1, os.path.join(os.environ[var], "libndi.dylib"))
        else:
            for var in ("NDI_RUNTIME_DIR_V6", "NDI_RUNTIME_DIR_V5"):
                if os.environ.get(var):
                    out += [os.path.join(os.environ[var], n) for n in ("libndi.so.6", "libndi.so.5", "libndi.so")]
            out += [os.path.join(BASE_DIR, "libndi.so.6"), os.path.join(BASE_DIR, "libndi.so"), "libndi.so.6", "libndi.so.5", "libndi.so"]
        return out

    @classmethod
    def load(cls):
        """The NDI library, or None (cls.error says why). Retries every 30 s, so installing NDI Tools later works."""
        with cls.lock:
            if cls.lib is not None or time.time() - cls.tried_at < 30:
                return cls.lib
            cls.tried_at = time.time()
            lib, last = None, ""
            for cand in cls._candidates():
                if os.path.isabs(cand) and not os.path.isfile(cand):
                    continue
                try:
                    lib = ctypes.CDLL(cand)
                    break
                except OSError as exc:
                    last = str(exc)
            if lib is None:
                cls.error = ("NDI runtime found but it won't load (%s) - reinstall NDI Tools" % last[:120]) if last and any(
                    os.path.isfile(c) for c in cls._candidates() if os.path.isabs(c)) else "NDI runtime not found - " + NDI_HELP
                return None
            try:
                c, vp = ctypes, ctypes.c_void_p
                lib.NDIlib_initialize.restype = c.c_bool
                lib.NDIlib_version.restype = c.c_char_p
                lib.NDIlib_find_create_v2.argtypes = [c.POINTER(_NdiFindCreate)]
                lib.NDIlib_find_create_v2.restype = vp
                lib.NDIlib_find_wait_for_sources.argtypes = [vp, c.c_uint32]
                lib.NDIlib_find_wait_for_sources.restype = c.c_bool
                lib.NDIlib_find_get_current_sources.argtypes = [vp, c.POINTER(c.c_uint32)]
                lib.NDIlib_find_get_current_sources.restype = c.POINTER(_NdiSource)
                lib.NDIlib_find_destroy.argtypes = [vp]
                lib.NDIlib_recv_create_v3.argtypes = [c.POINTER(_NdiRecvCreate)]
                lib.NDIlib_recv_create_v3.restype = vp
                lib.NDIlib_recv_destroy.argtypes = [vp]
                lib.NDIlib_recv_capture_v2.argtypes = [vp, c.POINTER(_NdiVideoFrame), vp, vp, c.c_uint32]
                lib.NDIlib_recv_capture_v2.restype = c.c_int
                lib.NDIlib_recv_free_video_v2.argtypes = [vp, c.POINTER(_NdiVideoFrame)]
                if not lib.NDIlib_initialize():
                    cls.error = "this CPU can't run NDI"
                    return None
                cls.version = (lib.NDIlib_version() or b"").decode("utf-8", "replace")
            except (AttributeError, OSError) as exc:
                cls.error = "NDI runtime is too old or damaged (%s) - %s" % (exc, NDI_HELP)
                return None
            cls.lib, cls.error = lib, ""
            return lib

    @classmethod
    def sources(cls, extra_ips="", wait_ms=0):
        """[{"name": "PC (vMix - Output 1)", "url": "192.168.1.20:5961", "ip": "192.168.1.20"}, ...]"""
        lib = cls.load()
        if lib is None:
            return None
        with cls.lock:
            # NDI normally finds sources by itself (mDNS). The IPs of NDI devices are also asked directly,
            # which finds them even when the network blocks mDNS or they're on another subnet.
            for ip in (extra_ips or "").split(","):
                ip = ip.strip()
                if ip and re.match(r"^[\w.:-]+$", ip):
                    cls.want_ips.add(ip)
            extra_ips = ",".join(sorted(cls.want_ips))
            if cls.finder is None or extra_ips != cls.finder_ips:
                if cls.finder:
                    lib.NDIlib_find_destroy(cls.finder)
                cfg = _NdiFindCreate(True, None, extra_ips.encode() if extra_ips else None)
                cls.finder, cls.finder_ips = lib.NDIlib_find_create_v2(ctypes.byref(cfg)), extra_ips
                wait_ms = max(wait_ms, 2500)    # a new finder needs a moment to hear the network
            finder = cls.finder
        if not finder:
            cls.error = "couldn't start NDI discovery"
            return None
        if wait_ms:
            end = time.time() + wait_ms / 1000.0
            while time.time() < end:
                lib.NDIlib_find_wait_for_sources(finder, 300)
        with cls.lock:
            count = ctypes.c_uint32(0)
            arr = lib.NDIlib_find_get_current_sources(finder, ctypes.byref(count))
            out = []
            for i in range(count.value):
                name = (arr[i].p_ndi_name or b"").decode("utf-8", "replace")
                url = (arr[i].p_url_address or b"").decode("utf-8", "replace")
                if name and name not in [o["name"] for o in out]:   # same source can be heard twice (two networks)
                    out.append({"name": name, "url": url, "ip": url.rsplit(":", 1)[0] if url else ""})
        return sorted(out, key=lambda x: x["name"].lower())

    @classmethod
    def resolve(cls, name, host, extra_ips=""):
        """Pick the NDI source: by name (exact, then partial), or - with no name - the one at the device's IP."""
        for attempt in range(3):
            found = cls.sources(extra_ips, wait_ms=0 if attempt == 0 else 1500)
            if found is None:
                raise ValueError(cls.error)
            want = (name or "").strip().lower()
            if want:
                hits = [s for s in found if s["name"].lower() == want] or [s for s in found if want in s["name"].lower()]
            else:
                hits = [s for s in found if s["ip"] == host]
            if hits:
                return hits[0]
        names = ", ".join(s["name"] for s in found[:6]) or "none"
        if want:
            raise ValueError("NDI source \"%s\" not found on the network (found: %s)" % (name, names))
        raise ValueError("no NDI source at %s (found: %s) - pick one with Find NDI sources" % (host, names))


class CameraFeed(object):
    KEYS = ("host", "cam_mode", "cam_url", "cam_user", "cam_password", "cam_fps")

    def __init__(self, dev):
        self.dev = dict(dev)
        self.cond = threading.Condition()
        self.frame, self.frame_at, self.new_at, self.seq = None, 0.0, 0.0, 0
        self.times = deque(maxlen=80)
        self.error, self.fps, self.fails = "", 0.0, 0
        self.last_view = 0.0
        self.thread, self.proc, self.resp = None, None, None
        self.closed, self.label = False, ""

    def key(self):
        return tuple(self.dev.get(k) for k in self.KEYS)

    def touch(self):
        self.last_view = time.time()
        with self.cond:
            if not self.closed and (self.thread is None or not self.thread.is_alive()):
                self.thread = threading.Thread(target=self._run, name="camera", daemon=True)
                self.thread.start()

    def idle(self):
        return self.closed or time.time() - self.last_view > 12

    def stop_upstream(self):
        for thing in (self.proc, self.resp):
            try:
                if thing is self.proc and thing:
                    thing.kill()
                elif thing:
                    thing.close()
            except Exception:
                pass

    def close(self):
        self.closed = True
        self.stop_upstream()
        with self.cond:
            self.cond.notify_all()

    def _set(self, jpg):
        with self.cond:
            now = time.time()
            if jpg == self.frame:          # same picture again (ffmpeg repeats frames for slow cameras)
                self.frame_at = now
                return
            self.times.append(now)
            while len(self.times) > 2 and now - self.times[0] > 3:
                self.times.popleft()
            span = self.times[-1] - self.times[0]
            self.fps = round((len(self.times) - 1) / span, 1) if span > 0.5 else 0.0
            self.frame, self.frame_at, self.new_at, self.error, self.fails = jpg, now, now, "", 0
            self.seq += 1
            self.cond.notify_all()

    def _nap(self, seconds):
        end = time.time() + seconds
        while time.time() < end and not self.idle():
            time.sleep(0.1)

    def _run(self):
        dev = self.dev
        mode, url = dev.get("cam_mode"), camera_url(dev)
        user, pw = dev.get("cam_user", ""), dev.get("cam_password", "")
        fps = max(1, min(25, int(dev.get("cam_fps") or 5)))
        headers = {"User-Agent": "ShowMonitor"}
        while not self.idle():
            try:
                if not url and mode != "ndi":
                    raise ValueError("no camera URL set")
                if mode == "snapshot":
                    started = time.time()
                    data = _cam_opener(url, user, pw).open(urllib.request.Request(url, headers=headers), timeout=5).read(16 * 1024 * 1024)
                    pos = data.find(_SOI)
                    if pos < 0:
                        raise ValueError("the camera didn't send a JPEG picture - check the snapshot URL")
                    self._set(data[pos:])
                    time.sleep(max(0.0, 1.0 / fps - (time.time() - started)))
                elif mode == "mjpeg":
                    self.resp = _cam_opener(url, user, pw).open(urllib.request.Request(url, headers=headers), timeout=8)
                    read = getattr(self.resp, "read1", self.resp.read)
                    due = 0.0
                    for jpg in jpeg_frames(read, self.idle):
                        now = time.time()
                        if now >= due:                     # keep to the frame rate set for this camera
                            due = max(due + 1.0 / fps, now - 1.0 / fps)
                            self._set(jpg)
                    self.resp.close()
                    if not self.idle():
                        raise ValueError("the camera stopped the MJPEG stream")
                elif mode == "ffmpeg":
                    exe = find_ffmpeg()
                    if not exe:
                        raise ValueError("ffmpeg not found - put ffmpeg.exe next to show_monitor.py (see README)")
                    src = _url_login(url, user, pw)
                    cmd = [exe, "-hide_banner", "-loglevel", "error", "-nostdin", "-fflags", "nobuffer", "-flags", "low_delay"]
                    if src.lower().startswith("rtsp"):
                        cmd += ["-rtsp_transport", "tcp"]
                    # wall-clock timestamps: live sources (esp. MJPEG over HTTP) often carry none, which breaks -r pacing
                    cmd += ["-i", src, "-an", "-vf", "setpts=(RTCTIME-RTCSTART)/(TB*1000000),scale='min(1280,iw)':-2",
                            "-r", str(fps), "-q:v", "6", "-flush_packets", "1", "-f", "mjpeg", "pipe:1"]
                    kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
                    self.proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)
                    errors = deque(maxlen=20)

                    def drain(pipe=self.proc.stderr):
                        for line in iter(pipe.readline, b""):
                            errors.append(line.decode("utf-8", "replace").strip())
                    threading.Thread(target=drain, daemon=True).start()
                    started, stalled = time.time(), []

                    def watchdog(proc=self.proc):   # ffmpeg can wait forever on a dead camera: give it 15 s
                        while proc.poll() is None:
                            time.sleep(1)
                            first = self.frame_at < started
                            if self.idle() or time.time() - (started if first else self.frame_at) > (15 if first else 10):
                                stalled.append(first)
                                proc.kill()
                                return
                    threading.Thread(target=watchdog, daemon=True).start()
                    for jpg in jpeg_frames(self.proc.stdout.read1, self.idle):
                        self._set(jpg)
                    self.stop_upstream()
                    if not self.idle():
                        raise ValueError(ffmpeg_hint(" ".join(errors), stalled, pw))
                elif mode == "ndi":
                    self._run_ndi(fps)
                else:
                    raise ValueError("camera view isn't set up")
            except urllib.error.HTTPError as exc:
                self._fail("camera answered HTTP %d%s" % (exc.code, " - check the camera username/password" if exc.code in (401, 403) else
                                                          " - check the URL" if exc.code == 404 else ""))
            except urllib.error.URLError as exc:
                reason = getattr(exc, "reason", exc)
                if isinstance(reason, socket.timeout) or "timed out" in str(reason):
                    self._fail("camera didn't answer (timed out) - is it on and is the IP right?")
                elif "refused" in str(reason).lower():
                    self._fail("camera refused the connection - wrong port, or its web server is off")
                else:
                    self._fail("can't reach the camera: %s" % reason)
            except socket.timeout:
                self._fail("camera didn't answer (timed out) - is it on and is the IP right?")
            except Exception as exc:
                self._fail(str(exc))
        self.stop_upstream()

    def _run_ndi(self, fps):
        exe = find_ffmpeg()
        if not exe:
            raise ValueError("ffmpeg not found - NDI pictures need ffmpeg.exe next to show_monitor.py (see README)")
        lib = Ndi.load()
        if lib is None:
            raise ValueError(Ndi.error)
        src = Ndi.resolve(self.dev.get("cam_url", "").replace("{ip}", self.dev.get("host", "")), self.dev.get("host", ""),
                          self.dev.get("host", ""))
        cfg = _NdiRecvCreate(_NdiSource(src["name"].encode("utf-8"), src["url"].encode() if src["url"] else None),
                             0, 0, False, b"Show Monitor")   # BGRX/BGRA, lowest bandwidth (preview stream), no fields
        self.label = "NDI: %s (%s)" % (src["name"], src["ip"] or "?")
        recv = lib.NDIlib_recv_create_v3(ctypes.byref(cfg))
        if not recv:
            raise ValueError("couldn't open the NDI source \"%s\"" % src["name"])
        enc, enc_key, started, last_video, next_due = None, None, time.time(), 0.0, 0.0
        kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
        try:
            while not self.idle():
                frame = _NdiVideoFrame()
                kind = lib.NDIlib_recv_capture_v2(recv, ctypes.byref(frame), None, None, 500)
                if kind == 1:   # video
                    try:
                        last_video = time.time()
                        if last_video < next_due:
                            continue
                        next_due = max(next_due + 1.0 / fps, last_video - 1.0 / fps)
                        pix = NDI_PIX.get(frame.FourCC)
                        w, h, stride = frame.xres, frame.yres, frame.line_stride_in_bytes
                        if not pix or w <= 0 or h <= 0 or not frame.p_data:
                            continue
                        row = w * pix[1]
                        raw = ctypes.string_at(frame.p_data, stride * h)
                    finally:
                        lib.NDIlib_recv_free_video_v2(recv, ctypes.byref(frame))
                    if stride != row:
                        raw = b"".join(raw[i * stride:i * stride + row] for i in range(h))
                    if enc is None or enc.poll() is not None or enc_key != (w, h, pix[0]):
                        if enc:
                            self._kill(enc)
                        enc_key = (w, h, pix[0])
                        enc = subprocess.Popen([exe, "-hide_banner", "-loglevel", "error", "-nostdin", "-f", "rawvideo",
                                                "-pix_fmt", pix[0], "-s", "%dx%d" % (w, h), "-i", "pipe:0", "-an",
                                                "-vf", "scale='min(1280,iw)':-2", "-q:v", "6", "-flush_packets", "1",
                                                "-f", "mjpeg", "pipe:1"],
                                               stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, **kwargs)
                        self.proc = enc
                        threading.Thread(target=self._read_jpegs, args=(enc,), daemon=True).start()
                    try:
                        enc.stdin.write(raw)
                        enc.stdin.flush()
                    except (BrokenPipeError, OSError):
                        enc = None
                elif kind == 4:
                    raise ValueError("lost the NDI connection to \"%s\"" % src["name"])
                if time.time() - (last_video or started) > (15 if not last_video else 10):
                    raise ValueError("no video from NDI source \"%s\" for %d s" % (src["name"], 15 if not last_video else 10))
        finally:
            if enc:
                self._kill(enc)
            lib.NDIlib_recv_destroy(recv)

    def _read_jpegs(self, proc):
        for jpg in jpeg_frames(proc.stdout.read1, lambda: False):
            self._set(jpg)

    @staticmethod
    def _kill(proc):
        try:
            proc.kill()
        except Exception:
            pass

    def _fail(self, msg):
        with self.cond:
            self.error = redact(msg)[:240]    # user:pass@ in URLs is hidden; ffmpeg output is cleaned in ffmpeg_hint
            self.fails += 1
            self.cond.notify_all()
        self._nap(min(10, 2 * self.fails))


# --------------------------------------------------------------------------- #
#  Live video: the camera's own H.264, copied (not decoded / re-encoded) into small MP4 fragments for the
#  browser's Media Source Extensions. Full resolution and frame rate, ~0.3 s behind, ~1-2 % of one core.
#  One ffmpeg per camera and quality, shared by every screen watching.
# --------------------------------------------------------------------------- #

LIVE_IDLE_STOP = 12                     # s after the last viewer left
LIVE_MAX_BYTES = 24 * 1024 * 1024       # keyframe-group cache cap (a camera with very long keyframe gaps)


def _mp4_boxes(buf):
    """Complete top-level boxes at the start of buf: [(type, bytes)], rest."""
    out, pos = [], 0
    while len(buf) - pos >= 8:
        size = struct.unpack(">I", buf[pos:pos + 4])[0]
        kind = buf[pos + 4:pos + 8].decode("latin-1")
        if size == 1:
            if len(buf) - pos < 16:
                break
            size = struct.unpack(">Q", buf[pos + 8:pos + 16])[0]
        if size < 8 or len(buf) - pos < size:
            break
        out.append((kind, buf[pos:pos + size]))
        pos += size
    return out, buf[pos:]


def _mp4_child(box, kind, start=8):
    """First child box of `kind` inside box bytes."""
    pos = start
    while pos + 8 <= len(box):
        size = struct.unpack(">I", box[pos:pos + 4])[0]
        if box[pos + 4:pos + 8].decode("latin-1") == kind:
            return box[pos:pos + size]
        if size < 8:
            break
        pos += size
    return None


def _moof_is_key(moof):
    """Does this fragment start with a keyframe (sync sample)?"""
    traf = _mp4_child(moof, "traf")
    if not traf:
        return False
    tfhd, trun = _mp4_child(traf, "tfhd"), _mp4_child(traf, "trun")
    default = first = None
    if tfhd:
        flags = struct.unpack(">I", tfhd[8:12])[0] & 0xFFFFFF
        pos = 16                                   # after version/flags + track_ID
        for bit, n in ((0x1, 8), (0x2, 4), (0x8, 4), (0x10, 4)):
            if flags & bit:
                pos += n
        if flags & 0x20:
            default = struct.unpack(">I", tfhd[pos:pos + 4])[0]
    if trun:
        flags = struct.unpack(">I", trun[8:12])[0] & 0xFFFFFF
        pos = 16                                   # after version/flags + sample_count
        if flags & 0x1:
            pos += 4
        if flags & 0x4:
            first = struct.unpack(">I", trun[pos:pos + 4])[0]
        elif flags & 0x400:
            pos += (4 if flags & 0x100 else 0) + (4 if flags & 0x200 else 0)
            first = struct.unpack(">I", trun[pos:pos + 4])[0]
    sample_flags = first if first is not None else default
    if sample_flags is None:
        return False
    return not (sample_flags >> 16) & 1            # sample_is_non_sync_sample == 0


def _mp4_codec(moov):
    """'avc1.64002a' style codec string (H.264), 'hvc1' (H.265) or '' (something else)."""
    i = moov.find(b"avcC")
    if i >= 0 and len(moov) > i + 8:
        return "avc1.%02x%02x%02x" % (moov[i + 5], moov[i + 6], moov[i + 7])
    if moov.find(b"hvcC") >= 0:
        return "hvc1"
    return ""


def _mp4_size(moov):
    """'1920x1080' from the video track header."""
    i = moov.find(b"tkhd")
    if i < 4:
        return ""
    size = struct.unpack(">I", moov[i - 4:i])[0]
    box = moov[i - 4:i - 4 + size]
    if len(box) < 84:
        return ""
    w, h = struct.unpack(">II", box[-8:])
    return "%dx%d" % (w >> 16, h >> 16) if w and h else ""


def _url_login(url, user, password):
    """Put the camera login into the URL for ffmpeg (only ever on this computer)."""
    if user and "://" in url and "@" not in url.split("://", 1)[1].split("/", 1)[0]:
        from urllib.parse import quote
        scheme, rest = url.split("://", 1)
        url = "%s://%s:%s@%s" % (scheme, quote(user, safe=""), quote(password or "", safe=""), rest)
    return url


def live_source(dev, quality):
    """The stream for live HD (Camera URL) or SD (Sub stream URL, when there is one)."""
    if quality == "sd" and dev.get("cam_url_sd"):
        return camera_url(dict(dev, cam_url=dev["cam_url_sd"]))
    return camera_url(dev)


class LiveFeed(object):
    def __init__(self, dev, quality):
        self.dev, self.quality = dict(dev), quality
        self.cond = threading.Condition()
        self.init, self.codec, self.size = None, "", ""
        self.frags, self.frag_bytes = [], 0      # [(seq, bytes)] from the last keyframe on
        self.seq, self.bytes, self.error = 0, 0, ""
        self.closed, self.unsupported, self.viewers = False, False, 0
        self.started = self.last_view = self.last_data = time.time()
        self.proc, self.src = None, None
        threading.Thread(target=self._run, name="live", daemon=True).start()

    def _run(self):
        exe = find_ffmpeg()
        if not exe:
            return self._end("ffmpeg not found - put ffmpeg.exe next to show_monitor.py (see README)")
        url = live_source(self.dev, self.quality)
        if not url:
            return self._end("no camera URL set")
        src, pw = _url_login(url, self.dev.get("cam_user", ""), self.dev.get("cam_password", "")), self.dev.get("cam_password", "")
        cmd = [exe, "-hide_banner", "-loglevel", "error", "-nostdin", "-fflags", "nobuffer", "-flags", "low_delay",
               "-probesize", "500000", "-analyzeduration", "1000000"]
        if src.lower().startswith("rtsp"):
            cmd += ["-rtsp_transport", "tcp"]
        cmd += ["-i", src, "-map", "0:v:0", "-an", "-c:v", "copy", "-f", "mp4",
                "-movflags", "frag_keyframe+empty_moov+default_base_moof", "-frag_duration", "100000", "pipe:1"]
        kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
        try:
            proc = self.proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, **kwargs)
        except OSError as exc:
            return self._end("couldn't start ffmpeg (%s)" % exc)
        errors, stalled = deque(maxlen=20), []

        def drain(pipe=proc.stderr):
            for line in iter(pipe.readline, b""):
                errors.append(line.decode("utf-8", "replace").strip())
        drainer = threading.Thread(target=drain, daemon=True)
        drainer.start()

        def watchdog():     # a dead camera can leave ffmpeg waiting forever: 15 s for the start, then 10 s of silence
            while proc.poll() is None and not self.closed:
                time.sleep(0.5)
                first = self.init is None
                if time.time() - (self.started if first else self.last_data) > (15 if first else 10):
                    stalled.append(first)
                    self._kill()
                    return
        threading.Thread(target=watchdog, daemon=True).start()
        buf, pending = b"", []
        read = getattr(proc.stdout, "read1", proc.stdout.read)
        try:
            while not self.closed:
                chunk = read(65536)
                if not chunk:
                    break
                buf += chunk
                boxes, buf = _mp4_boxes(buf)
                for kind, data in boxes:
                    if kind in ("ftyp", "moov"):
                        pending.append(data)
                        if kind == "moov":
                            codec = _mp4_codec(data)
                            with self.cond:
                                self.init, self.codec, self.size = b"".join(pending), codec, _mp4_size(data)
                                self.last_data = time.time()
                                if not codec.startswith("avc1"):
                                    self.unsupported = True
                                    self.error = ("the camera sends H.265 video: live view needs H.264 (set the camera to H.264, "
                                                  "or use Pictures)" if codec == "hvc1" else
                                                  "that stream isn't H.264 video: live view needs H.264 (use Pictures)")
                                self.cond.notify_all()
                            pending = []
                            if self.unsupported:
                                return self._end("")
                    elif kind == "moof":
                        pending = [data]
                    elif kind == "mdat" and pending and self.init is not None:
                        frag, key = pending[0] + data, _moof_is_key(pending[0])
                        pending = []
                        with self.cond:
                            self.seq += 1
                            self.bytes += len(frag)
                            self.last_data = time.time()
                            if key:
                                self.frags, self.frag_bytes = [], 0
                            self.frags.append((self.seq, frag))
                            self.frag_bytes += len(frag)
                            while self.frag_bytes > LIVE_MAX_BYTES and len(self.frags) > 1:
                                self.frag_bytes -= len(self.frags.pop(0)[1])
                            self.cond.notify_all()
        except (OSError, ValueError):
            pass
        self._kill()
        drainer.join(2)
        if self.closed:
            return self._end("")
        hint = ffmpeg_hint(" ".join(errors), stalled, pw) if errors or stalled else "no picture from the stream"
        self._end(hint.replace("no picture from the stream", "the camera stream stopped" if self.init is not None else "no video from the stream"))

    def _kill(self):
        try:
            if self.proc and self.proc.poll() is None:
                self.proc.kill()
        except OSError:
            pass

    def _end(self, msg):
        with self.cond:
            if msg and not self.error:
                self.error = redact(msg, self.dev.get("cam_password", ""))[:240]
            self.closed = True
            self.cond.notify_all()

    def stop(self):
        self.closed = True
        self._kill()
        with self.cond:
            self.cond.notify_all()


class LiveHub(object):
    KEYS = ("host", "cam_mode", "cam_url", "cam_url_sd", "cam_user", "cam_password")

    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.feeds = {}
        self.refused = {}       # (id, quality) -> (settings, message, until): streams that aren't H.264
        threading.Thread(target=self._janitor, name="live-janitor", daemon=True).start()

    def feed(self, dev_id, quality):
        """(feed, None) or (None, (HTTP status, message))."""
        with self.monitor.lock:
            dev = self.monitor._find(dev_id)
            dev = dict(dev) if dev else None
        if not dev or dev.get("cam_mode") != "ffmpeg":
            return None, (404, "Live video needs a camera set to \"RTSP / video stream\" in its settings.")
        if quality == "sd" and not dev.get("cam_url_sd"):
            quality = "hd"
        key, settings = (dev_id, quality), tuple(dev.get(k) for k in self.KEYS)
        with self.lock:
            bad = self.refused.get(key)
            if bad and bad[0] == settings and time.time() < bad[2]:
                return None, (415, bad[1])
            f = self.feeds.get(key)
            if f is None or f.closed or f.src != settings:
                if f:
                    f.stop()
                f = self.feeds[key] = LiveFeed(dev, quality)
                f.src = settings
            f.last_view = time.time()
        return f, None

    def refuse(self, dev_id, quality, f):
        with self.lock:
            self.refused[(dev_id, quality)] = (f.src, f.error, time.time() + 300)

    def watching(self, dev_id):
        with self.lock:
            return sum(f.viewers for k, f in self.feeds.items() if k[0] == dev_id and not f.closed)

    def _janitor(self):
        while True:
            time.sleep(2)
            try:
                with self.lock:
                    for key, f in list(self.feeds.items()):
                        if f.closed or (f.viewers <= 0 and time.time() - f.last_view > LIVE_IDLE_STOP):
                            f.stop()
                            del self.feeds[key]
            except Exception:
                pass


def live_probe(dev, quality, timeout=16):
    """Test camera: can this stream be played live (H.264), and how big is it?"""
    f = LiveFeed(dev, quality)
    try:
        with f.cond:
            f.cond.wait_for(lambda: (f.init is not None and f.seq > 0) or f.closed, timeout)
        if f.unsupported or f.init is None:
            return {"q": quality, "ok": False, "error": f.error or "no video after %d s" % timeout, "codec": f.codec}
        return {"q": quality, "ok": True, "codec": f.codec, "size": f.size}
    finally:
        f.stop()


class CameraHub(object):
    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.feeds = {}
        threading.Thread(target=self._janitor, name="camera-janitor", daemon=True).start()

    def feed(self, dev_id, quality="hd"):
        with self.monitor.lock:
            dev = self.monitor._find(dev_id)
            dev = dict(dev) if dev else None
        if not dev or (dev.get("cam_mode") or "none") == "none":
            return None
        if dev.get("cam_mode") == "ffmpeg" and dev.get("cam_url_sd"):
            # with a sub stream, every picture comes from it (cards, wall, multiview, big-view Pictures, /stream):
            # decoding the main stream is the heavy part (Osaka's Pi 4 hit 55 % CPU / 83 C on a 4K main stream).
            # The main stream is then only used for Live HD, which is copied, not decoded.
            dev = dict(dev, cam_url=dev["cam_url_sd"])
        with self.lock:
            f = self.feeds.get(dev_id)
            if f is None or f.closed or f.key() != tuple(dev.get(k) for k in CameraFeed.KEYS):
                if f:
                    f.close()
                f = CameraFeed(dev)
                self.feeds[dev_id] = f
        f.touch()
        return f

    def status(self, dev_id):
        f = self.feeds.get(dev_id)
        if not f or f.closed:
            return {"live": False, "error": "", "fps": 0, "size": ""}
        size = jpeg_size(f.frame) if f.frame else None
        return {"live": bool(f.frame_at and time.time() - f.frame_at < 6), "error": f.error,
                "fps": f.fps if f.frame_at and time.time() - f.frame_at < 6 else 0,
                "size": "%dx%d" % size if size else "", "viewing": not f.idle(), "source": f.label}

    def _janitor(self):
        while True:
            time.sleep(5)
            with self.lock:
                for dev_id, f in list(self.feeds.items()):
                    if f.idle() and time.time() - f.last_view > 60:
                        f.close()
                        del self.feeds[dev_id]
                    elif f.idle():
                        f.stop_upstream()


def camera_grab(dev, timeout=None):
    """'Test camera' in the device form: grab one picture with these (unsaved) settings."""
    timeout = timeout or (18 if dev.get("cam_mode") in ("ffmpeg", "ndi") else 10)
    feed = CameraFeed(dev)
    started = time.time()
    feed.touch()
    try:
        with feed.cond:
            while feed.frame is None and not feed.error and time.time() - started < timeout:
                feed.cond.wait(0.5)
                feed.last_view = time.time()
        if feed.frame is None:
            return False, feed.error or "no picture after %d s - check the URL" % timeout, None
        return True, feed.label, feed.frame
    finally:
        feed.close()


# --------------------------------------------------------------------------- #
#  PTZ control: VISCA (over IP / TCP / UDP), PTZOptics-style HTTP, Panasonic AW, ONVIF
# --------------------------------------------------------------------------- #

PTZ_PROTOCOLS = ("none", "visca_ip", "visca_tcp", "visca_udp", "http_cgi", "panasonic", "onvif")
PTZ_DEFAULT_PORT = {"visca_ip": 52381, "visca_tcp": 5678, "visca_udp": 1259, "http_cgi": 80, "panasonic": 80, "onvif": 80}
PTZ_LEASE = 1.5          # a move stops by itself when the screen holding the joystick goes quiet this long
PTZ_MAX_PRESET = 254
VISCA_ERRORS = {0x01: "message length error", 0x02: "the camera didn't understand the command",
                0x03: "camera busy (command buffer full)", 0x04: "command cancelled", 0x05: "no free command socket",
                0x41: "the camera can't do that right now (powered down, or in its menu?)"}


class PtzError(Exception):
    pass


def ptz_port(dev):
    return int(dev.get("ptz_port") or PTZ_DEFAULT_PORT.get(dev.get("ptz_proto"), 80))


def _visca_split(data):
    msgs, cur = [], bytearray()
    for b in data:
        cur.append(b)
        if b == 0xFF:
            msgs.append(bytes(cur))
            cur = bytearray()
    return msgs


class ViscaPtz(object):
    """VISCA camera, address 1. Sends raw VISCA bytes over one of three IP transports."""

    def __init__(self, dev):
        self.host, self.port, self.proto = dev["host"], ptz_port(dev), dev["ptz_proto"]
        self.sock, self.seq, self.focus_manual = None, 0, None
        self.lock = threading.Lock()

    def close(self):
        with self.lock:
            self._drop()

    def _drop(self):
        if self.sock is not None:
            try:
                self.sock.close()
            except OSError:
                pass
        self.sock = None

    def _connect(self):
        if self.sock is not None:
            return
        try:
            if self.proto == "visca_tcp":
                self.sock = socket.create_connection((self.host, self.port), timeout=2.0)
            else:
                self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                self.sock.connect((self.host, self.port))
        except socket.timeout:
            self._drop()
            raise PtzError("camera didn't answer on port %d - is it on, and is the IP right?" % self.port)
        except OSError:
            self._drop()
            raise PtzError("camera refused the connection on port %d - check the PTZ protocol and port" % self.port)
        self.sock.settimeout(1.0)
        if self.proto == "visca_ip":       # Sony VISCA over IP: reset, then number the commands from 0
            self.seq = 0
            self._send_ip(0x0200, b"\x01")
            self.seq = 0
            try:
                self._recv_ip(want_control=True)
            except (socket.timeout, PtzError):
                pass        # some cameras don't answer the reset; the first real command shows if it's there

    def _send_ip(self, kind, payload):
        self.sock.send(struct.pack(">HHI", kind, len(payload), self.seq) + payload)
        self.seq = (self.seq + 1) & 0xFFFFFFFF

    def _recv_ip(self, want_control=False):
        """One VISCA over IP reply -> its VISCA messages (or [] for a control reply)."""
        data = self.sock.recv(2048)
        if len(data) < 8:
            return []
        kind = struct.unpack(">H", data[:2])[0]
        body = data[8:]
        if kind == 0x0201:
            if body[:2] == b"\x0f\x01":
                raise PtzError("sequence")
            return []
        return [] if want_control else _visca_split(body)

    def _recv(self):
        if self.proto == "visca_ip":
            return self._recv_ip()
        data = self.sock.recv(2048)
        if not data:
            raise OSError("closed")
        return _visca_split(data)

    def exchange(self, payload, inquiry=False):
        """Send one VISCA command; wait for the ACK (or the answer to an inquiry)."""
        with self.lock:
            for attempt in (1, 2):
                try:
                    self._connect()
                    if self.proto == "visca_ip":
                        self._send_ip(0x0110 if inquiry else 0x0100, payload)
                    else:
                        self.sock.send(payload)
                    deadline = time.time() + 1.5
                    while time.time() < deadline:
                        for msg in self._recv():
                            if len(msg) >= 3 and msg[1] & 0xF0 == 0x60:
                                raise PtzError("camera said: %s" % VISCA_ERRORS.get(msg[2], "error %02X" % msg[2]))
                            if inquiry and len(msg) > 3 and msg[1] & 0xF0 == 0x50:
                                return msg
                            if not inquiry and len(msg) >= 3 and msg[1] & 0xF0 in (0x40, 0x50):
                                return msg
                    raise socket.timeout()
                except PtzError as exc:
                    if str(exc) == "sequence":
                        self._drop()
                        if attempt == 1:
                            continue
                        raise PtzError("the camera keeps rejecting the VISCA sequence numbers - try VISCA over TCP or UDP without header")
                    raise
                except socket.timeout:
                    self._drop()
                    raise PtzError("no reply from the camera on %s port %d - check the PTZ protocol and port"
                                   % ("TCP" if self.proto == "visca_tcp" else "UDP", self.port))
                except OSError:
                    self._drop()
                    if attempt == 2:
                        raise PtzError("lost the connection to the camera on port %d" % self.port if self.proto == "visca_tcp" else
                                       "nothing answers on UDP port %d - check the PTZ protocol and port" % self.port)
        raise PtzError("no reply from the camera")

    def move(self, pan, tilt):
        ps = max(1, min(24, int(round(abs(pan) * 24))))
        ts = max(1, min(20, int(round(abs(tilt) * 20))))
        x = 1 if pan < 0 else 2 if pan > 0 else 3
        y = 1 if tilt > 0 else 2 if tilt < 0 else 3
        self.exchange(bytes([0x81, 0x01, 0x06, 0x01, ps, ts, x, y, 0xFF]))

    def zoom(self, z):
        p = max(0, min(7, int(round(abs(z) * 7))))
        self.exchange(bytes([0x81, 0x01, 0x04, 0x07, (0x20 | p) if z > 0 else (0x30 | p) if z < 0 else 0x00, 0xFF]))

    def focus(self, f):
        if f and self.focus_manual is not True:
            self.exchange(bytes([0x81, 0x01, 0x04, 0x38, 0x03, 0xFF]))
            self.focus_manual = True
        self.exchange(bytes([0x81, 0x01, 0x04, 0x08, 0x02 if f > 0 else 0x03 if f < 0 else 0x00, 0xFF]))

    def focus_auto(self):
        self.exchange(bytes([0x81, 0x01, 0x04, 0x38, 0x02, 0xFF]))
        self.focus_manual = False

    def preset(self, n, store=False):
        self.exchange(bytes([0x81, 0x01, 0x04, 0x3F, 0x01 if store else 0x02, n, 0xFF]))

    def home(self):
        self.exchange(bytes([0x81, 0x01, 0x06, 0x04, 0xFF]))

    def test(self):
        msg = self.exchange(bytes([0x81, 0x09, 0x00, 0x02, 0xFF]), inquiry=True)
        if len(msg) >= 7:
            vendor, model = (msg[2] << 8) | msg[3], (msg[4] << 8) | msg[5]
            name = {0x0001: "Sony", 0x0020: "Sony"}.get(vendor, "vendor %04X" % vendor)
            return "VISCA camera answered (%s, model %04X)" % (name, model)
        return "VISCA camera answered"


class HttpCgiPtz(object):
    """PTZOptics-style /cgi-bin/ptzctrl.cgi (PTZOptics, HuddleCam and many OEM PTZ cameras)."""

    def __init__(self, dev):
        self.host, self.port = dev["host"], ptz_port(dev)
        self.user, self.password = dev.get("cam_user", ""), dev.get("cam_password", "")

    def close(self):
        pass

    def get(self, query):
        url = "http://%s%s/cgi-bin/ptzctrl.cgi?%s" % (self.host, "" if self.port == 80 else ":%d" % self.port, query)
        try:
            with _cam_opener(url, self.user, self.password).open(
                    urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=2.5) as r:
                r.read(512)
        except urllib.error.HTTPError as exc:
            raise PtzError("camera answered HTTP %d%s" % (exc.code, " - check the camera username/password"
                                                          if exc.code in (401, 403) else " - this camera may not use this HTTP control"))
        except (urllib.error.URLError, OSError) as exc:
            raise PtzError("camera didn't answer on port %d (%s)" % (self.port, getattr(exc, "reason", exc)))

    def move(self, pan, tilt):
        if not pan and not tilt:
            return self.get("ptzcmd&ptzstop&0&0")
        word = ("up" if tilt > 0 else "down" if tilt < 0 else "") + ("left" if pan < 0 else "right" if pan > 0 else "")
        word = {"upleft": "leftup", "upright": "rightup", "downleft": "leftdown", "downright": "rightdown"}.get(word, word)
        self.get("ptzcmd&%s&%d&%d" % (word, max(1, min(24, int(round(abs(pan) * 24)))),
                                      max(1, min(20, int(round(abs(tilt) * 20))))))

    def zoom(self, z):
        self.get("ptzcmd&zoomstop&0" if not z else "ptzcmd&%s&%d" % ("zoomin" if z > 0 else "zoomout",
                                                                     max(1, min(7, int(round(abs(z) * 7))))))

    def focus(self, f):
        self.get("ptzcmd&focusstop&0" if not f else "ptzcmd&%s&5" % ("focusout" if f > 0 else "focusin"))

    def focus_auto(self):
        raise PtzError("auto focus isn't available over this HTTP control - use the camera's remote or VISCA")

    def preset(self, n, store=False):
        self.get("ptzcmd&%s&%d" % ("posset" if store else "poscall", n))

    def home(self):
        self.get("ptzcmd&home&10&10")

    def test(self):
        self.get("ptzcmd&ptzstop&0&0")
        return "camera accepted an HTTP PTZ command (stop)"


class PanasonicPtz(object):
    """Panasonic AW-series PTZ: /cgi-bin/aw_ptz?cmd=#...&res=1"""

    def __init__(self, dev):
        self.host, self.port = dev["host"], ptz_port(dev)
        self.user, self.password = dev.get("cam_user", ""), dev.get("cam_password", "")
        self.last = 0.0
        self.lock = threading.Lock()

    def close(self):
        pass

    def get(self, cmd, cgi="aw_ptz"):
        from urllib.parse import quote
        url = "http://%s%s/cgi-bin/%s?cmd=%s&res=1" % (self.host, "" if self.port == 80 else ":%d" % self.port, cgi, quote(cmd))
        with self.lock:
            wait = 0.13 - (time.time() - self.last)     # these cameras want 130 ms between commands
            if wait > 0:
                time.sleep(wait)
            try:
                with _cam_opener(url, self.user, self.password).open(
                        urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=2.5) as r:
                    reply = r.read(256).decode("latin-1", "replace").strip()
            except urllib.error.HTTPError as exc:
                raise PtzError("camera answered HTTP %d%s" % (exc.code, " - check the camera username/password" if exc.code in (401, 403) else ""))
            except (urllib.error.URLError, OSError) as exc:
                raise PtzError("camera didn't answer on port %d (%s)" % (self.port, getattr(exc, "reason", exc)))
            finally:
                self.last = time.time()
        if re.match(r"^(?:E[123]|eR\d)", reply):
            raise PtzError("camera said %s: %s" % (reply, {"E1": "command not supported", "E2": "busy", "E3": "value out of range"}
                                                   .get(reply[:2], "error (in standby?)")))
        return reply

    def move(self, pan, tilt):
        p = 50 + int(round(pan * 49))
        t = 50 + int(round(tilt * 49))
        self.get("#PTS%02d%02d" % (p, t))

    def zoom(self, z):
        self.get("#Z%02d" % (50 + int(round(z * 49))))

    def focus(self, f):
        self.get("#F%02d" % (50 + 25 * f))

    def focus_auto(self):
        self.get("OAF:1", "aw_cam")

    def preset(self, n, store=False):
        if not 1 <= n <= 100:
            raise PtzError("Panasonic presets are numbered 1-100")
        self.get("#%s%02d" % ("M" if store else "R", n - 1))

    def home(self):
        self.get("#APC80008000")

    def test(self):
        reply = self.get("QID", "aw_cam")
        return "Panasonic camera answered: %s" % (reply.replace("OID:", "") or "OK")


class OnvifPtz(object):
    """ONVIF PTZ service (SOAP with a WS-Security digest login)."""
    ENV = ('<?xml version="1.0" encoding="UTF-8"?><s:Envelope xmlns:s="http://www.w3.org/2003/05/soap-envelope" '
           'xmlns:tds="http://www.onvif.org/ver10/device/wsdl" xmlns:trt="http://www.onvif.org/ver10/media/wsdl" '
           'xmlns:tptz="http://www.onvif.org/ver20/ptz/wsdl" xmlns:tt="http://www.onvif.org/ver10/schema">'
           '<s:Header>%s</s:Header><s:Body>%s</s:Body></s:Envelope>')

    def __init__(self, dev):
        self.host, self.port = dev["host"], ptz_port(dev)
        self.user, self.password = dev.get("cam_user", ""), dev.get("cam_password", "")
        self.base = "http://%s%s" % (self.host, "" if self.port == 80 else ":%d" % self.port)
        self.ptz_url = self.media_url = self.profile = None
        self.offset, self.info = 0.0, ""
        self.vel = [0.0, 0.0, 0.0]
        self.lock = threading.Lock()

    def close(self):
        pass

    def _security(self):
        if not self.user:
            return ""
        from xml.sax.saxutils import escape
        nonce = os.urandom(16)
        created = time.strftime("%Y-%m-%dT%H:%M:%S.000Z", time.gmtime(time.time() + self.offset))
        digest = base64.b64encode(hashlib.sha1(nonce + created.encode() + self.password.encode("utf-8")).digest()).decode()
        return ('<Security s:mustUnderstand="1" xmlns="http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-wssecurity-secext-1.0.xsd">'
                '<UsernameToken><Username>%s</Username><Password Type="http://docs.oasis-open.org/wss/2004/01/'
                'oasis-200401-wss-username-token-profile-1.0#PasswordDigest">%s</Password><Nonce EncodingType="http://docs.oasis-open.org/'
                'wss/2004/01/oasis-200401-wss-soap-message-security-1.0#Base64Binary">%s</Nonce><Created xmlns="http://docs.oasis-open.org/'
                'wss/2004/01/oasis-200401-wss-wssecurity-utility-1.0.xsd">%s</Created></UsernameToken></Security>'
                % (escape(self.user), digest, base64.b64encode(nonce).decode(), created))

    def soap(self, url, body, auth=True):
        import xml.etree.ElementTree as ET
        data = (self.ENV % (self._security() if auth else "", body)).encode("utf-8")
        req = urllib.request.Request(url, data=data, headers={"Content-Type": "application/soap+xml; charset=utf-8",
                                                               "User-Agent": "ShowMonitor"})
        try:
            with _cam_opener(url, self.user, self.password).open(req, timeout=3) as r:
                text = r.read(256 * 1024)
        except urllib.error.HTTPError as exc:
            text = exc.read(64 * 1024) if exc.code in (400, 500) else b""
            reason = " ".join(t.strip() for t in re.findall(r"<[^>]*Text[^>]*>([^<]+)<", text.decode("utf-8", "replace"))[:2] if t.strip())
            if exc.code in (401, 403) or re.search(r"(?i)not ?authori|sender not auth", reason):
                raise PtzError("camera rejected the ONVIF login - check the camera username/password (and that ONVIF users are set up in the camera)")
            raise PtzError("camera said: %s" % (reason or "HTTP %d" % exc.code))
        except (urllib.error.URLError, OSError) as exc:
            raise PtzError("no ONVIF answer on port %d (%s) - is ONVIF switched on in the camera?" % (self.port, getattr(exc, "reason", exc)))
        try:
            return ET.fromstring(text)
        except ET.ParseError:
            raise PtzError("the camera's ONVIF reply didn't make sense")

    @staticmethod
    def _local(tag):
        return tag.rsplit("}", 1)[-1]

    def _find(self, root, name):
        for el in root.iter():
            if self._local(el.tag) == name:
                return el
        return None

    def _fix_url(self, url):
        """Cameras often report an XAddr with another IP (NAT / VPN): keep its path, use the address we reach it on."""
        p = urlparse(url or "")
        return self.base + (p.path or "/onvif/device_service") if p.path else None

    def setup(self):
        if self.profile:
            return
        dev_url = self.base + "/onvif/device_service"
        try:
            root = self.soap(dev_url, "<tds:GetSystemDateAndTime/>", auth=False)
            utc = self._find(root, "UTCDateTime")
            if utc is not None:
                v = {self._local(e.tag): int(e.text) for e in utc.iter() if e.text and e.text.strip().isdigit()}
                cam = datetime(v["Year"], v["Month"], v["Day"], v["Hour"], v["Minute"], v["Second"])
                self.offset = (cam - datetime(*time.gmtime()[:6])).total_seconds()
        except (PtzError, KeyError, ValueError):
            pass
        root = self.soap(dev_url, "<tds:GetCapabilities><tds:Category>All</tds:Category></tds:GetCapabilities>")
        for el in root.iter():
            name = self._local(el.tag)
            if name in ("PTZ", "Media"):
                x = next((c for c in el if self._local(c.tag) == "XAddr"), None)
                if x is not None and x.text:
                    if name == "PTZ":
                        self.ptz_url = self._fix_url(x.text.strip())
                    else:
                        self.media_url = self._fix_url(x.text.strip())
        if not self.ptz_url:
            raise PtzError("this camera doesn't offer ONVIF PTZ control")
        root = self.soap(self.media_url or dev_url, "<trt:GetProfiles/>")
        profiles = [el for el in root.iter() if self._local(el.tag) == "Profiles"]
        best = next((p for p in profiles if any(self._local(c.tag) == "PTZConfiguration" for c in p)), profiles[0] if profiles else None)
        if best is None or not best.get("token"):
            raise PtzError("the camera has no ONVIF media profile to control")
        self.profile = best.get("token")

    def call(self, body):
        from xml.sax.saxutils import escape
        with self.lock:
            self.setup()
            self.soap(self.ptz_url, body % {"p": escape(self.profile)})

    def _send_vel(self):
        pan, tilt, zoom = self.vel
        if not pan and not tilt and not zoom:
            self.call("<tptz:Stop><tptz:ProfileToken>%(p)s</tptz:ProfileToken><tptz:PanTilt>true</tptz:PanTilt>"
                      "<tptz:Zoom>true</tptz:Zoom></tptz:Stop>")
        else:
            self.call('<tptz:ContinuousMove><tptz:ProfileToken>%%(p)s</tptz:ProfileToken><tptz:Velocity>'
                      '<tt:PanTilt x="%.2f" y="%.2f"/><tt:Zoom x="%.2f"/></tptz:Velocity></tptz:ContinuousMove>' % (pan, tilt, zoom))

    def move(self, pan, tilt):
        self.vel[0], self.vel[1] = pan, tilt
        self._send_vel()

    def zoom(self, z):
        self.vel[2] = z
        self._send_vel()

    def focus(self, f):
        if f:
            raise PtzError("focus isn't controlled over ONVIF here - leave the camera on auto focus")

    def focus_auto(self):
        raise PtzError("focus isn't controlled over ONVIF here - leave the camera on auto focus")

    def preset(self, n, store=False):
        self.call("<tptz:%s><tptz:ProfileToken>%%(p)s</tptz:ProfileToken><tptz:PresetToken>%d</tptz:PresetToken></tptz:%s>"
                  % ("SetPreset" if store else "GotoPreset", n, "SetPreset" if store else "GotoPreset"))

    def home(self):
        self.call("<tptz:GotoHomePosition><tptz:ProfileToken>%(p)s</tptz:ProfileToken></tptz:GotoHomePosition>")

    def test(self):
        with self.lock:
            self.setup()      # first: it reads the camera's clock, which the login depends on
            root = self.soap(self.base + "/onvif/device_service", "<tds:GetDeviceInformation/>")
            info = " ".join(filter(None, [(self._find(root, k).text or "").strip() if self._find(root, k) is not None else ""
                                          for k in ("Manufacturer", "Model")]))
        return "ONVIF camera answered%s, PTZ profile %s" % ((": " + info) if info else "", self.profile)


PTZ_DRIVERS = {"visca_ip": ViscaPtz, "visca_tcp": ViscaPtz, "visca_udp": ViscaPtz, "http_cgi": HttpCgiPtz,
               "panasonic": PanasonicPtz, "onvif": OnvifPtz}


def _q(value, step=0.05):
    """Joystick values -1..1 rounded to 5 % steps, so tiny wiggles don't flood the camera with commands."""
    try:
        v = max(-1.0, min(1.0, float(value or 0)))
    except (TypeError, ValueError):
        v = 0.0
    v = round(v / step) * step
    return 0.0 if abs(v) < 0.08 else round(v, 2)


class PtzControl(object):
    """One camera: remembers what it's doing so only changes are sent, and stops moves whose lease ran out."""
    KEYS = ("host", "ptz_proto", "ptz_port", "cam_user", "cam_password")

    def __init__(self, dev):
        self.dev = dict(dev)
        self.driver = PTZ_DRIVERS[dev["ptz_proto"]](dev)
        self.lock = threading.Lock()
        self.pan = self.tilt = self.zoom = 0.0
        self.focus = 0
        self.lease = 0.0
        self.last_stop_try = 0.0

    def key(self):
        return tuple(self.dev.get(k) for k in self.KEYS)

    def moving(self):
        return bool(self.pan or self.tilt or self.zoom or self.focus)

    def drive(self, pan, tilt, zoom, focus):
        with self.lock:
            self.lease = time.time() + PTZ_LEASE
            if (pan, tilt) != (self.pan, self.tilt):
                self.driver.move(pan, tilt)
                self.pan, self.tilt = pan, tilt
            if zoom != self.zoom:
                self.driver.zoom(zoom)
                self.zoom = zoom
            if focus != self.focus:
                self.driver.focus(focus)
                self.focus = focus

    def stop(self):
        """Stop everything - always sent, even if we think the camera is already still."""
        with self.lock:
            self.last_stop_try = time.time()
            errors = []
            for name, fn in (("pan/tilt", lambda: self.driver.move(0, 0)), ("zoom", lambda: self.driver.zoom(0)),
                             ("focus", lambda: self.driver.focus(0))):
                if name == "focus" and not self.focus:
                    continue
                try:
                    fn()
                    if name == "pan/tilt":
                        self.pan = self.tilt = 0.0
                    elif name == "zoom":
                        self.zoom = 0.0
                    else:
                        self.focus = 0
                except PtzError as exc:
                    errors.append(str(exc))
            if errors:
                raise PtzError(errors[0])


class PtzHub(object):
    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.ctl = {}
        threading.Thread(target=self._watchdog, name="ptz-watchdog", daemon=True).start()

    def get(self, dev_id):
        with self.monitor.lock:
            dev = self.monitor._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            dev = dict(dev)
        if (dev.get("ptz_proto") or "none") == "none":
            raise ValidationError("PTZ control isn't set up for this camera (edit the device, Camera view section).")
        with self.lock:
            c = self.ctl.get(dev_id)
            if c is None or c.key() != tuple(dev.get(k) for k in PtzControl.KEYS):
                if c:
                    c.driver.close()
                c = self.ctl[dev_id] = PtzControl(dev)
            c.dev = dev
        return c

    def command(self, dev_id, data):
        """-> (ok, message). Actions: drive {pan, tilt, zoom, focus}, stop, preset {num, store}, home, focus_auto."""
        c = self.get(dev_id)
        action = str(data.get("action") or "")
        try:
            if action == "drive":
                f = data.get("focus") or 0
                c.drive(_q(data.get("pan")), _q(data.get("tilt")), _q(data.get("zoom")),
                        (1 if f > 0 else -1 if f < 0 else 0) if isinstance(f, (int, float)) else 0)
                return True, ""
            if action == "stop":
                c.stop()
                return True, "stopped"
            if action == "preset":
                try:
                    n = int(data.get("num"))
                except (TypeError, ValueError):
                    raise ValidationError("Unknown preset.")
                if not 0 <= n <= PTZ_MAX_PRESET:
                    raise ValidationError("Preset numbers go from 0 to %d." % PTZ_MAX_PRESET)
                store = bool(data.get("store"))
                label = next((p["label"] for p in c.dev.get("ptz_presets") or [] if p["num"] == n), "")
                name = "preset %d%s" % (n, (" (%s)" % label) if label else "")
                failed = None
                with c.lock:
                    if c.moving():
                        try:
                            c.driver.move(0, 0)
                            c.driver.zoom(0)
                            c.pan = c.tilt = c.zoom = 0.0
                        except PtzError:
                            pass
                    try:
                        c.driver.preset(n, store)
                    except PtzError as exc:
                        failed = exc
                if failed is not None:          # log it after letting go of the camera's lock (monitor lock never under another lock)
                    if store:
                        with self.monitor.lock:
                            self.monitor.add_event("INFO", c.dev, "PTZ: couldn't store %s - %s" % (name, failed))
                    raise failed
                if store:
                    with self.monitor.lock:
                        self.monitor.add_event("INFO", c.dev, "PTZ: current position stored as %s" % name)
                    return True, "Stored as %s" % name
                return True, "Going to %s" % name
            if action == "home":
                with c.lock:
                    c.driver.home()
                return True, "Going home"
            if action == "focus_auto":
                with c.lock:
                    c.driver.focus_auto()
                    c.focus = 0
                return True, "Auto focus on"
            raise ValidationError("Unknown PTZ action.")
        except PtzError as exc:
            return False, str(exc)
        except (ValidationError, KeyError):
            raise
        except Exception as exc:       # odd reply from the camera: report it, never break the request
            return False, "unexpected answer from the camera (%s)" % exc

    def forget(self, dev_id):
        with self.lock:
            c = self.ctl.pop(dev_id, None)
        if c:
            c.driver.close()

    def _watchdog(self):
        while True:
            time.sleep(0.2)
            with self.lock:
                ctls = list(self.ctl.values())
            now = time.time()
            for c in ctls:
                if c.moving() and now > c.lease and now - c.last_stop_try > 1.0:
                    try:
                        c.stop()       # the screen holding the joystick went quiet (closed, Wi-Fi dropped...)
                    except Exception:
                        pass           # tried again in a second; this thread must never die


def ptz_test(dev):
    """'Test PTZ' in the device form: ask the camera who it is (doesn't move it)."""
    if (dev.get("ptz_proto") or "none") == "none":
        raise ValidationError("Pick how to control the camera first.")
    drv = PTZ_DRIVERS[dev["ptz_proto"]](dev)
    started = time.time()
    try:
        return {"ok": True, "message": drv.test(), "ms": int((time.time() - started) * 1000)}
    except PtzError as exc:
        return {"ok": False, "message": str(exc)}
    except Exception as exc:       # odd reply from the camera: report it, never break the request
        return {"ok": False, "message": "unexpected answer from the camera (%s)" % exc}
    finally:
        drv.close()


# --------------------------------------------------------------------------- #
#  Audio levels: meters read from the mixer (Behringer X32 / Midas M32 over OSC)
# --------------------------------------------------------------------------- #

AUDIO_SOURCES = ("none", "x32")
X32_PORT = 10023
DAY_NAMES = ("mon", "tue", "wed", "thu", "fri", "sat", "sun")
# where each point lives in the X32 meter blocks: /meters/0 = 32 ch, 8 aux in, 8 FX returns, 16 buses, 6 matrices;
# /meters/2 = 16 buses, 6 matrices, main L, main R, mono
X32_POINTS = {"ch": (32, "m0", 0, "/ch/%02d/config/name", "Ch %d"),
              "aux": (8, "m0", 32, "/auxin/%02d/config/name", "Aux in %d"),
              "fx": (8, "m0", 40, "/fxrtn/%02d/config/name", "FX return %d"),
              "bus": (16, "m0", 48, "/bus/%02d/config/name", "Bus %d"),
              "mtx": (6, "m0", 64, "/mtx/%02d/config/name", "Matrix %d")}
X32_MAIN = {"main": ("Main L/R", "/main/st/config/name"), "mainl": ("Main L", "/main/st/config/name"),
            "mainr": ("Main R", "/main/st/config/name"), "mono": ("Mono", "/main/m/config/name")}


def audio_point_keys():
    keys = []
    for kind, (count, _b, _o, _p, _d) in X32_POINTS.items():
        keys += ["%s%d" % (kind, i) for i in range(1, count + 1)]
    return keys + list(X32_MAIN)


def parse_audio_points(raw):
    """'ch1 Main Audio L' per line (or a list of {key, label}) -> [{key, label}]."""
    if isinstance(raw, str):
        items = []
        for line in re.split(r"[\n;|]", raw):
            if not line.strip():
                continue
            m = re.match(r"^\s*(ch|aux|fx|bus|mtx|matrix|mainl|mainr|main|mono)\s*(\d{0,2})(?:\s*[:=,.)\-]\s*|\s+|$)(.*?)\s*$", line, re.I)
            if not m:
                raise ValidationError("Audio lines start with what to watch: ch1, bus3, mtx1, main... (not \"%s\")" % line.strip()[:30])
            kind, label = m.group(1).lower().replace("matrix", "mtx"), m.group(3)
            side = re.match(r"^([LR])(?:\s+(.*))?$", label, re.I) if kind == "main" else None
            if side:                                   # "main L" / "main R" = one side of the main bus
                kind, label = "main" + side.group(1).lower(), side.group(2) or ""
            items.append({"key": kind + m.group(2).lstrip("0"), "label": label})
        raw = items
    valid, out, seen = set(audio_point_keys()), [], set()
    for item in (raw or [])[:32]:
        if not isinstance(item, dict):
            continue
        key = str(item.get("key") or "").lower().strip()
        if key not in valid:
            raise ValidationError("Unknown audio point \"%s\" (use ch1-32, aux1-8, fx1-8, bus1-16, mtx1-6, main, mainl, mainr, mono)." % key)
        if key in seen:
            continue
        seen.add(key)
        out.append({"key": key, "label": str(item.get("label") or "").strip()[:30]})
    return out


def parse_audio_hours(text):
    """'09:30-17:30' or 'Tue-Sun 09:30-17:30', several separated by ; -> [(days, start_min, end_min)]."""
    rules = []
    for part in re.split(r"[;\n]+", text or ""):
        part = part.strip()
        if not part:
            continue
        m = re.fullmatch(r"(?:([A-Za-z]{3})[a-z]*(?:\s*-\s*([A-Za-z]{3})[a-z]*)?\s+)?(\d{1,2})[:.](\d{2})\s*-\s*(\d{1,2})[:.](\d{2})", part)
        days = set(range(7))
        if m and m.group(1):
            try:
                d1 = DAY_NAMES.index(m.group(1).lower())
                d2 = DAY_NAMES.index(m.group(2).lower()) if m.group(2) else d1
            except ValueError:
                m = None
            else:
                days = set((d1 + i) % 7 for i in range((d2 - d1) % 7 + 1))
        if not m or int(m.group(3)) > 23 or int(m.group(5)) > 24 or int(m.group(4)) > 59 or int(m.group(6)) > 59:
            raise ValidationError("Alarm hours look like 09:30-17:30 or Tue-Sun 09:30-17:30 (several separated by ;).")
        rules.append((days, int(m.group(3)) * 60 + int(m.group(4)), int(m.group(5)) * 60 + int(m.group(6))))
    return rules


def audio_hours_now(text, now=None):
    try:
        rules = parse_audio_hours(text)
    except ValidationError:
        return True
    if not rules:
        return True
    now = now or datetime.now()
    wd, mins = now.weekday(), now.hour * 60 + now.minute
    for days, start, end in rules:
        if start <= end:
            if wd in days and start <= mins < end:
                return True
        elif (wd in days and mins >= start) or ((wd - 1) % 7 in days and mins < end):   # over midnight
            return True
    return False


def _osc(addr, *args):
    pad = lambda b: b + b"\0" * (4 - len(b) % 4)
    tags = "," + "".join("s" if isinstance(a, str) else "i" for a in args)
    out = pad(addr.encode()) + pad(tags.encode())
    for a in args:
        out += pad(a.encode()) if isinstance(a, str) else struct.pack(">i", a)
    return out


def _osc_parse(data):
    """-> (address, [args]) for the string / int / float / blob messages an X32 sends."""
    def text(i):
        end = data.index(b"\0", i)
        return data[i:end].decode("latin-1"), (end + 4) & ~3
    addr, i = text(0)
    tags, i = text(i) if i < len(data) else (",", i)
    args = []
    for t in tags[1:]:
        if t == "s":
            v, i = text(i)
        elif t == "i":
            v, i = struct.unpack(">i", data[i:i + 4])[0], i + 4
        elif t == "f":
            v, i = struct.unpack(">f", data[i:i + 4])[0], i + 4
        elif t == "b":
            n = struct.unpack(">i", data[i:i + 4])[0]
            v, i = data[i + 4:i + 4 + n], (i + 4 + n + 3) & ~3
        else:
            break
        args.append(v)
    return addr, args


class X32Meters(object):
    """Keeps the meters of one X32 / M32 coming in (the desk stops sending them 10 s after each request)."""

    def __init__(self, host, port=X32_PORT):
        self.host, self.port = host, int(port or X32_PORT)
        self.blocks, self.frame_at, self.names, self.error = {}, 0.0, {}, ""
        self.model, self.last_use = "", time.time()
        self.closed = False
        self.name_paths = {}
        for kind, (count, _b, _o, path, _d) in X32_POINTS.items():
            for i in range(1, count + 1):
                self.name_paths[path % i] = [kind + str(i)]
        self.name_paths["/main/st/config/name"] = ["main", "mainl", "mainr"]
        self.name_paths["/main/m/config/name"] = ["mono"]
        threading.Thread(target=self._run, name="x32-meters", daemon=True).start()

    def close(self):
        self.closed = True

    def live(self):
        return time.time() - self.frame_at < 5

    def db(self, key):
        """Current level in dBFS (-128 = nothing), or None if no meters are coming in."""
        if not self.live():
            return None
        if key in X32_MAIN:
            m2 = self.blocks.get("m2") or ()
            vals = {"mainl": m2[22:23], "mainr": m2[23:24], "main": m2[22:24], "mono": m2[24:25]}[key]
        else:
            kind, n = re.match(r"([a-z]+)(\d+)", key).groups()
            _c, block, offset, _p, _d = X32_POINTS[kind]
            vals = (self.blocks.get(block) or ())[offset + int(n) - 1:offset + int(n)]
        if not vals:
            return None
        v = max(vals)
        return max(-128.0, min(10.0, 20 * math.log10(v))) if v > 4e-7 else -128.0

    def name(self, key):
        n = self.names.get(key, "")
        if n and key in ("mainl", "mainr"):
            return n + (" L" if key == "mainl" else " R")
        return n

    def default_name(self, key):
        if key in X32_MAIN:
            return X32_MAIN[key][0]
        kind, n = re.match(r"([a-z]+)(\d+)", key).groups()
        return X32_POINTS[kind][4] % int(n)

    def _run(self):
        sock, next_sub, next_names = None, 0.0, 0.0
        while not self.closed:
            try:
                if sock is None:
                    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                    sock.connect((self.host, self.port))
                    sock.settimeout(0.5)
                    sock.send(_osc("/info"))
                now = time.time()
                if now >= next_sub:
                    sock.send(_osc("/meters", "/meters/0"))
                    sock.send(_osc("/meters", "/meters/2"))
                    next_sub = now + 8
                    if not self.live() and self.frame_at == 0 and now - self.last_use > 3:
                        self.error = "no answer from a mixer at %s (UDP %d) - is that the X32 / M32's IP? For a Dante box, set Mixer IP to the desk" % (self.host, self.port)
                if now >= next_names:      # names: a few at a time (a burst loses replies), missing ones asked again
                    missing = [pth for pth, keys in self.name_paths.items() if keys[0] not in self.names]
                    queue = list(self.name_paths) if now - getattr(self, "_names_full", 0) > 60 else missing
                    if queue is self.name_paths or len(queue) == len(self.name_paths):
                        self._names_full = now
                    self._name_queue = queue
                    next_names = now + (5 if missing else 60)
                for path in getattr(self, "_name_queue", [])[:8]:
                    sock.send(_osc(path))
                self._name_queue = getattr(self, "_name_queue", [])[8:]
                self._handle(sock.recv(8192))
            except socket.timeout:
                if self.frame_at and not self.live():
                    self.error = "the mixer stopped sending meters"
            except (OSError, ValueError, struct.error, IndexError):
                self.error = "no answer from a mixer at %s (UDP %d) - is that the X32 / M32's IP? For a Dante box, set Mixer IP to the desk" % (self.host, self.port)
                if sock is not None:
                    try:
                        sock.close()
                    except OSError:
                        pass
                sock, next_sub, next_names = None, 0.0, 0.0
                time.sleep(2)
        if sock is not None:
            try:
                sock.close()
            except OSError:
                pass

    def _handle(self, data):
        addr, args = _osc_parse(data)
        if addr in ("/meters/0", "/meters/2") and args and isinstance(args[0], bytes) and len(args[0]) >= 4:
            blob = args[0]
            n = struct.unpack("<i", blob[:4])[0]
            if 0 < n <= (len(blob) - 4) // 4:
                self.blocks["m0" if addr == "/meters/0" else "m2"] = struct.unpack("<%df" % n, blob[4:4 + 4 * n])
                self.frame_at, self.error = time.time(), ""
        elif addr in self.name_paths and args and isinstance(args[0], str):
            for key in self.name_paths[addr]:
                self.names[key] = args[0].strip()
        elif addr == "/info" and len(args) >= 3:
            self.model = "%s %s" % (args[2], args[3] if len(args) > 3 else "")


class AudioHub(object):
    """Reads the meters of every mixer in the device list and turns them into NO AUDIO / too loud states."""

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.readers = {}
        self.quiet_since, self.loud_since = {}, {}
        threading.Thread(target=self._loop, name="audio", daemon=True).start()

    def reader(self, host, port, create=True):
        key = (host, int(port or X32_PORT))
        with self.lock:
            r = self.readers.get(key)
            if (r is None or r.closed) and create:
                r = self.readers[key] = X32Meters(host, key[1])
            if r is not None:
                r.last_use = time.time() if create else r.last_use
        return r

    def points(self, dev, rdr):
        out = []
        for p in dev.get("audio_points") or []:
            db = rdr.db(p["key"]) if rdr else None
            out.append({"key": p["key"], "name": p.get("label") or (rdr.name(p["key"]) if rdr else "") or
                        (rdr.default_name(p["key"]) if rdr else p["key"]), "db": None if db is None else round(db, 1)})
        return out

    def _loop(self):
        while True:
            time.sleep(0.5)
            try:
                self.tick()
            except Exception as exc:          # this thread must never die
                safe_print("audio: %s" % exc)

    def tick(self):
        with self.m.lock:
            devs = [dict(d) for d in self.m.devices if d.get("enabled", True) and (d.get("audio_src") or "none") != "none"]
        used = set()
        for d in devs:
            rdr = self.reader(d.get("audio_host") or d["host"], d.get("audio_port"))
            used.add((rdr.host, rdr.port))
            self.evaluate(d, rdr)
        with self.lock:
            for key, r in list(self.readers.items()):
                if key not in used and time.time() - r.last_use > 30:     # e.g. a "Find channels" from the device form
                    r.close()
                    del self.readers[key]

    def evaluate(self, d, rdr):
        now, t = time.time(), now_ts()
        silence_db, silence_s = d.get("audio_silence_db", -60), d.get("audio_silence_s", 10)
        loud_db, loud_s = d.get("audio_loud_db"), d.get("audio_loud_s", 3)
        points, silent, loud = self.points(d, rdr), [], []
        for p in points:
            k = (d["id"], p["key"])
            p["state"] = "ok"
            if p["db"] is None:
                self.quiet_since.pop(k, None)
                self.loud_since.pop(k, None)
                p["state"] = "na"
                continue
            if p["db"] < silence_db:
                self.quiet_since.setdefault(k, now)
            else:
                self.quiet_since.pop(k, None)
            if loud_db is not None and p["db"] > loud_db:
                self.loud_since.setdefault(k, now)
            else:
                self.loud_since.pop(k, None)
            if k in self.quiet_since and now - self.quiet_since[k] >= silence_s:
                p["state"] = "silent"
                silent.append(p["name"])
            elif k in self.loud_since and now - self.loud_since[k] >= loud_s:
                p["state"] = "loud"
                loud.append(p["name"])
        hours = audio_hours_now(d.get("audio_hours"))
        armed = hours and d.get("power_expect") != "off"
        if not rdr.live():
            new, text = "na", rdr.error or "waiting for meters from the mixer..."
        elif silent and armed:
            new, text = "silent", "NO AUDIO: " + ", ".join(silent)
        elif loud and armed:
            new, text = "loud", "too loud: " + ", ".join(loud)
        else:
            new, text = "ok", "" if armed else ("audio alarms off outside " + d.get("audio_hours") if not hours else "audio alarms off (switched off)")
        with self.m.lock:
            rt = self.m.runtime.get(d["id"])
            real = self.m._find(d["id"])
            if rt is None or real is None:
                return
            rt.aud_points, rt.aud_live, rt.aud_text, rt.aud_armed = points, rdr.live(), text, armed
            rt.aud_model = rdr.model.strip()
            old = rt.aud_state
            if new == old:
                return
            if new == "silent":
                rt.aud_acked = False
                self.m.add_event("NOSIG", real, "%s (below %g dB for %d s)" % (text, silence_db, silence_s))
            elif old == "silent":
                self.m.add_event("SIGOK", real, "audio back (after %s)" % fmt_duration(t - (rt.aud_since or t)))
            if new == "loud":
                self.m.add_event("INFO", real, "%s (above %g dB for %d s)" % (text, loud_db, loud_s))
            if new == "na" and old in ("ok", "silent", "loud"):
                self.m.add_event("INFO", real, "audio meters stopped - %s" % text)
            rt.aud_state, rt.aud_since = new, t

    def scan(self, host, port):
        """'Find channels' in the device form: every point on the desk with its name and level."""
        rdr = self.reader(host, port)
        deadline, want = time.time() + 7, len(audio_point_keys())
        while time.time() < deadline and not (rdr.live() and len(rdr.names) >= want):
            time.sleep(0.1)
        if not rdr.live():
            return {"ok": False, "error": rdr.error or "no meters from %s - is that the X32 / M32's IP, and is it on?" % host}
        pts = []
        for key in audio_point_keys():
            if key in ("mainl", "mainr"):
                continue
            db = rdr.db(key)
            pts.append({"key": key, "name": rdr.name(key), "default": rdr.default_name(key), "db": None if db is None else round(db, 1)})
        return {"ok": True, "model": rdr.model.strip(), "points": pts}


# --------------------------------------------------------------------------- #
#  PC stats: CPU / GPU / RAM / temperatures from the Show Monitor Agent on each computer
# --------------------------------------------------------------------------- #

AGENT_PORT = 8770
SM_PORT = [8765]          # our own port, told to agents so they can fetch updates from us


def short_gpu(name):
    n = re.sub(r"\((?:R|TM)\)|NVIDIA |GeForce |Laptop GPU|Graphics|AMD |Radeon\(TM\) ", "", name or "", flags=re.I)
    return re.sub(r"\s+", " ", n).strip() or "GPU"


WATCH_GRACE = 30        # a program / screen must be missing this long before the card says so (restarts, input switching)


def proc_key(name):
    """'Resolume Arena.exe' / 'arena' -> comparable form (lower case, no .exe)."""
    n = str(name or "").strip().lower()
    return n[:-4] if n.endswith(".exe") else n


class StatsHub(object):
    """Looks for a Show Monitor Agent on every device in the list (once a minute) and reads the ones it finds every 10 s."""
    POLL, PROBE = 10, 60

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.due, self.found, self.fails, self.busy, self.busy_since = {}, {}, {}, set(), {}
        self.watch_since = {}
        self.pool = ThreadPoolExecutor(max_workers=8)
        threading.Thread(target=self._loop, name="pc-stats", daemon=True).start()

    def _loop(self):
        while True:
            time.sleep(1)
            try:
                now = time.time()
                with self.m.lock:
                    devs = [dict(d) for d in self.m.devices if d.get("enabled", True) and d.get("stats", "auto") != "off"]
                for d in devs:
                    with self.lock:
                        if d["id"] in self.busy or self.due.get(d["id"], 0) > now:
                            continue
                        self.busy.add(d["id"])
                    self.pool.submit(self._check, d)
            except Exception as exc:          # this thread must never die
                safe_print("pc stats: %s" % exc)

    def fetch(self, host, port, timeout=6):
        url = "http://%s:%d/stats" % (host, port)
        req = urllib.request.Request(url, headers={"User-Agent": "ShowMonitor", "X-Show-Monitor-Port": str(SM_PORT[0])})
        with _HTTP_OPENER.open(req, timeout=timeout) as r:
            data = json.loads(r.read(512 * 1024).decode("utf-8", "replace"))
        if not isinstance(data, dict) or data.get("agent") != "ShowMonitorAgent":
            raise ValueError("not a Show Monitor Agent")
        cpu = data.get("cpu")
        if data.get("temps_from") == "board sensor" and isinstance(cpu, dict) and cpu.get("temp") is not None:
            # Windows agents up to 1.2 sent the ACPI thermal zone as the CPU temperature: a board sensor, often a fixed
            # value (27.9 C at idle and at 89 % load on the office laptop). Show it as the board, not the CPU (no HOT on it).
            data["board_temp"], cpu["temp"], data["temps_from"] = cpu["temp"], None, ""
        return data

    def _check(self, d):
        dev_id, port = d["id"], int(d.get("stats_port") or AGENT_PORT)
        try:
            if not self.found.get(dev_id):     # not known yet: is anything listening on the agent port at all?
                try:
                    socket.create_connection((d["host"], port), timeout=0.8).close()
                except OSError:
                    self.due[dev_id] = time.time() + self.PROBE
                    return
            data = self.fetch(d["host"], port)
            self.found[dev_id], self.fails[dev_id] = True, 0
            self.due[dev_id] = time.time() + self.POLL
            self.apply(dev_id, data)
        except Exception:
            self.fails[dev_id] = self.fails.get(dev_id, 0) + 1
            if self.fails[dev_id] >= 3:
                self.found[dev_id] = False     # back to looking once a minute; the card says the agent stopped answering
            self.due[dev_id] = time.time() + (self.POLL if self.found.get(dev_id) else self.PROBE)
        finally:
            with self.lock:
                self.busy.discard(dev_id)

    def apply(self, dev_id, data):
        now = time.time()
        with self.m.lock:
            dev, rt = self.m._find(dev_id), self.m.runtime.get(dev_id)
            if dev is None or rt is None:
                return
            hot_c, busy_pct = self.m.settings.get("hot_c", 85), self.m.settings.get("busy_pct", 95)
            cpu, ram = data.get("cpu") or {}, data.get("ram") or {}
            gpus = [g for g in data.get("gpus") or [] if isinstance(g, dict)]
            problems = []
            temps = [("CPU", cpu.get("temp"))] + [(short_gpu(g.get("name")) if len(gpus) > 1 else "GPU", g.get("temp")) for g in gpus]
            was_hot = "running hot" in (rt.stats_warn or "")
            limit = hot_c - 5 if was_hot else hot_c      # once hot, stay "hot" until 5 °C below the limit (no on / off flapping at 84-85)
            hot = ["%s %.0f °C" % (n, t) for n, t in temps if isinstance(t, (int, float)) and t >= limit]
            if hot:
                problems.append("running hot: " + ", ".join(hot))
            use = cpu.get("usage")
            if isinstance(use, (int, float)) and use >= (busy_pct - 10 if "CPU at" in (rt.stats_warn or "") else busy_pct):
                self.busy_since.setdefault(dev_id, now)
                if now - self.busy_since[dev_id] >= 30:
                    problems.append("CPU at %.0f %% for %s" % (use, fmt_duration(now - self.busy_since[dev_id])))
            else:
                self.busy_since.pop(dev_id, None)
            if isinstance(ram.get("usage"), (int, float)) and ram["usage"] >= 95:
                problems.append("RAM %.0f %% full" % ram["usage"])
            for disk in data.get("disks") or []:
                if disk.get("total_gb") and disk.get("free_gb") is not None and disk["free_gb"] < max(2.0, disk["total_gb"] * 0.05):
                    problems.append("disk %s almost full (%.0f GB free)" % (disk.get("name", ""), disk["free_gb"]))
            text = "; ".join(problems)
            old = rt.stats_warn
            rt.stats, rt.stats_at, rt.stats_warn = data, now, text
            self.watch(dev, rt, data, now)
            if text and not old:
                self.m.add_event("INFO", dev, "PC " + text)
            elif old and not text:
                t = cpu.get("temp")
                self.m.add_event("INFO", dev, "PC back to normal (CPU %s%s)" % ("%.0f %%" % use if isinstance(use, (int, float)) else "?",
                                                                               ", %.0f °C" % t if isinstance(t, (int, float)) else ""))

    def watch(self, dev, rt, data, now):
        """Programs that must be running and screens that must be connected (when the agent reports them)."""
        want_procs, want_screens = dev.get("watch_procs") or [], int(dev.get("watch_displays") or 0)
        if not want_procs and not want_screens:
            rt.watch_state, rt.watch_items, rt.watch_text = "na", [], ""
            return
        running = set(proc_key(p) for p in data.get("procs") or []) if isinstance(data.get("procs"), list) else None
        screens = data.get("displays") if isinstance(data.get("displays"), list) else None
        items, stopped, short = [], [], ""
        for p in want_procs:
            ok = None if running is None else proc_key(p) in running
            items.append({"kind": "program", "name": p, "ok": ok})
            if ok is False:
                stopped.append(p)
        if want_screens:
            have = None if screens is None else len(screens)
            items.append({"kind": "screens", "name": "Screens", "ok": None if have is None else have >= want_screens,
                          "have": have, "want": want_screens, "list": [("%s (%s)" % (x.get("name"), x.get("port"))) for x in screens or []]})
            if have is not None and have < want_screens:
                short = "%d of %d screen%s connected" % (have, want_screens, "" if want_screens == 1 else "s")
        rt.watch_items = items
        if running is None and screens is None:
            rt.watch_state, rt.watch_text = "na", "update the Show Monitor Agent on this PC to watch programs and screens"
            return
        bad = bool(stopped or short)
        armed = dev.get("power_expect") != "off" and not (rt.power_grace_until and now_ts() < rt.power_grace_until)
        if bad and armed:
            self.watch_since.setdefault(dev["id"], now)
        else:
            self.watch_since.pop(dev["id"], None)
        new = "bad" if bad and armed and now - self.watch_since.get(dev["id"], now) >= WATCH_GRACE else "ok"
        parts = (["PROGRAM STOPPED: " + ", ".join(stopped)] if stopped else []) + (["SCREEN MISSING: " + short] if short else [])
        text = "; ".join(parts)
        if new == "bad" and rt.watch_state != "bad":
            rt.watch_since = now_ts()
            self.m.add_event("NOSIG", dev, text)
        elif new == "ok" and rt.watch_state == "bad":
            self.m.add_event("SIGOK", dev, "programs and screens OK again (after %s)" % fmt_duration(now_ts() - (rt.watch_since or now_ts())))
        elif new == "bad" and text != rt.watch_text:
            self.m.add_event("INFO", dev, "still not right: " + text)
        rt.watch_state = new
        rt.watch_text = text if new == "bad" else ("" if not bad else text + " (checking...)")

    def probe_now(self, host, port):
        """'Check now' in the device form."""
        try:
            data = self.fetch(host, int(port or AGENT_PORT), timeout=8)
        except (OSError, ValueError) as exc:
            return {"ok": False, "error": "no Show Monitor Agent answering on %s port %s (%s). Install it on that computer: see README, PC stats."
                    % (host, port or AGENT_PORT, getattr(exc, "reason", exc))}
        return {"ok": True, "stats": data}


# --------------------------------------------------------------------------- #
#  Network switches over SNMP v2c (read-only): ports, speed, errors, PoE, which device is on which port
# --------------------------------------------------------------------------- #

SNMP_PORT = 161
OID_SYS = {"descr": "1.3.6.1.2.1.1.1.0", "uptime": "1.3.6.1.2.1.1.3.0", "name": "1.3.6.1.2.1.1.5.0"}
OID_IF = {"descr": "1.3.6.1.2.1.2.2.1.2", "type": "1.3.6.1.2.1.2.2.1.3", "admin": "1.3.6.1.2.1.2.2.1.7", "oper": "1.3.6.1.2.1.2.2.1.8",
          "in_err": "1.3.6.1.2.1.2.2.1.14", "out_err": "1.3.6.1.2.1.2.2.1.20", "name": "1.3.6.1.2.1.31.1.1.1.1",
          "in_oct": "1.3.6.1.2.1.31.1.1.1.6", "out_oct": "1.3.6.1.2.1.31.1.1.1.10", "speed": "1.3.6.1.2.1.31.1.1.1.15",
          "alias": "1.3.6.1.2.1.31.1.1.1.18"}
OID_POE = "1.3.6.1.2.1.105.1.1.1.6"          # pethPsePortDetectionStatus.<group>.<port>
OID_BRIDGE_PORT = "1.3.6.1.2.1.17.1.4.1.2"   # dot1dBasePortIfIndex.<bridge port> -> ifIndex
OID_FDB = "1.3.6.1.2.1.17.4.3.1.2"           # dot1dTpFdbPort.<mac 6 numbers> -> bridge port
OID_QFDB = "1.3.6.1.2.1.17.7.1.2.2.1.2"      # dot1qTpFdbPort.<vlan>.<mac 6 numbers> -> bridge port
ETHER_TYPES = (6, 62, 69, 117)               # ethernetCsmacd, fastEther, fastEtherFX, gigabitEthernet
POE_STATES = {1: "off", 2: "searching", 3: "on", 4: "fault", 5: "test", 6: "fault"}


class SnmpError(Exception):
    pass


def _ber_len(n):
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def _ber(tag, payload):
    return bytes([tag]) + _ber_len(len(payload)) + payload


def _ber_int(v):
    return _ber(0x02, int(v).to_bytes(max(1, (int(v).bit_length() + 8) // 8), "big", signed=True))


def _ber_oid(oid):
    arcs = [int(x) for x in oid.strip(".").split(".")]
    out = bytearray([40 * arcs[0] + arcs[1]])
    for a in arcs[2:]:
        chunk = [a & 0x7F]
        a >>= 7
        while a:
            chunk.append(0x80 | (a & 0x7F))
            a >>= 7
        out += bytes(reversed(chunk))
    return _ber(0x06, bytes(out))


def _ber_read(data, i):
    """-> (tag, value bytes, next index)"""
    tag = data[i]
    n = data[i + 1]
    i += 2
    if n & 0x80:
        k = n & 0x7F
        n = int.from_bytes(data[i:i + k], "big")
        i += k
    return tag, data[i:i + n], i + n


def _oid_str(b):
    arcs = [b[0] // 40, b[0] % 40]
    v = 0
    for x in b[1:]:
        v = (v << 7) | (x & 0x7F)
        if not x & 0x80:
            arcs.append(v)
            v = 0
    return ".".join(str(a) for a in arcs)


def _snmp_value(tag, v):
    if tag == 0x02:
        return int.from_bytes(v, "big", signed=True)
    if tag in (0x41, 0x42, 0x43, 0x46):          # Counter32, Gauge32, TimeTicks, Counter64
        return int.from_bytes(v, "big")
    if tag == 0x04:
        return v
    if tag == 0x06:
        return _oid_str(v)
    if tag == 0x40:
        return ".".join(str(x) for x in v)
    return None                                    # NULL, noSuchObject, noSuchInstance, endOfMibView


def snmp_message(community, pdu_tag, request_id, varbind_oids, non_rep=0, max_rep=0):
    vbs = b"".join(_ber(0x30, _ber_oid(o) + b"\x05\x00") for o in varbind_oids)
    pdu = _ber(pdu_tag, _ber_int(request_id) + _ber_int(non_rep) + _ber_int(max_rep) + _ber(0x30, vbs))
    return _ber(0x30, _ber_int(1) + _ber(0x04, community.encode("latin-1", "replace")) + pdu)


def snmp_parse(data):
    """-> (request_id, error_status, [(oid, tag, value)])"""
    _t, msg, _ = _ber_read(data, 0)
    i = 0
    _t, _ver, i = _ber_read(msg, i)
    _t, _comm, i = _ber_read(msg, i)
    _pt, pdu, _ = _ber_read(msg, i)
    j = 0
    _t, rid, j = _ber_read(pdu, j)
    _t, err, j = _ber_read(pdu, j)
    _t, _idx, j = _ber_read(pdu, j)
    _t, vbl, j = _ber_read(pdu, j)
    out, k = [], 0
    while k < len(vbl):
        _t, vb, k = _ber_read(vbl, k)
        _t, oid, m = _ber_read(vb, 0)
        tag, val, _ = _ber_read(vb, m)
        out.append((_oid_str(oid), tag, _snmp_value(tag, val)))
    return int.from_bytes(rid, "big", signed=True), int.from_bytes(err, "big"), out


class SnmpClient(object):
    """SNMP v2c, read-only: get + bulk walk."""

    def __init__(self, host, community="public", port=SNMP_PORT, timeout=2.0, retries=1):
        self.host, self.community, self.port = host, community or "public", int(port or SNMP_PORT)
        self.timeout, self.retries, self.rid = timeout, retries, int(time.time()) & 0x7FFF

    def _ask(self, tag, oids, max_rep=0):
        self.rid = (self.rid + 1) & 0x7FFFFFFF
        msg = snmp_message(self.community, tag, self.rid, oids, 0, max_rep)
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.settimeout(self.timeout)
        try:
            for _attempt in range(self.retries + 1):
                try:
                    sock.sendto(msg, (self.host, self.port))
                    while True:
                        data, _a = sock.recvfrom(65535)
                        rid, err, vbs = snmp_parse(data)
                        if rid == self.rid:
                            if err:
                                raise SnmpError("the switch answered with SNMP error %d" % err)
                            return vbs
                except socket.timeout:
                    continue
                except ConnectionResetError:
                    raise SnmpError("nothing answers SNMP on %s port %d (switched off in the switch?)" % (self.host, self.port))
        finally:
            sock.close()
        raise SnmpError("no SNMP answer from %s - is SNMP on in the switch, and is the community right?" % self.host)

    def get(self, oids):
        return {o: v for o, t, v in self._ask(0xA0, list(oids)) if t not in (0x80, 0x81, 0x82)}

    def walk(self, base, limit=4000):
        out, cur = {}, base
        while len(out) < limit:
            vbs = self._ask(0xA5, [cur], max_rep=25)
            if not vbs:
                break
            for oid, tag, val in vbs:
                if tag == 0x82 or not oid.startswith(base + "."):
                    return out
                out[oid[len(base) + 1:]] = val
                cur = oid
            if cur == vbs[-1][0] and len(vbs) < 25:
                break
        return out


def _text(v):
    return v.decode("utf-8", "replace").strip("\x00 ").strip() if isinstance(v, bytes) else ("" if v is None else str(v))


def switch_poll(client, want_fdb=True):
    """One read of a switch -> {sys, ports {ifIndex: {...}}, fdb {mac: ifIndex}, at}."""
    sysv = client.get(OID_SYS.values())
    sysinfo = {k: _text(sysv.get(o)) if k != "uptime" else sysv.get(o) for k, o in OID_SYS.items()}
    cols = {k: client.walk(o) for k, o in OID_IF.items()}
    ports = {}
    for idx, t in cols["type"].items():
        if t not in ETHER_TYPES or "." in idx:
            continue
        ports[int(idx)] = {"index": int(idx), "name": _text(cols["name"].get(idx)) or _text(cols["descr"].get(idx)) or "port %s" % idx,
                           "alias": _text(cols["alias"].get(idx)), "oper": {1: "up", 2: "down"}.get(cols["oper"].get(idx), "other"),
                           "admin": {1: "up", 2: "off"}.get(cols["admin"].get(idx), "?"), "speed": cols["speed"].get(idx) or 0,
                           "in_err": cols["in_err"].get(idx), "out_err": cols["out_err"].get(idx),
                           "in_oct": cols["in_oct"].get(idx), "out_oct": cols["out_oct"].get(idx), "poe": None}
    try:                                           # PoE: <group>.<port> -> the n-th physical port of that unit
        poe = client.walk(OID_POE)
    except SnmpError:
        poe = {}
    order = sorted(ports)
    for key, val in poe.items():
        try:
            _g, p = (int(x) for x in key.split(".")[:2])
        except ValueError:
            continue
        if 1 <= p <= len(order):
            ports[order[p - 1]]["poe"] = POE_STATES.get(val, "?")
    fdb = {}
    if want_fdb:
        try:
            bridge = {int(k): v for k, v in client.walk(OID_BRIDGE_PORT).items() if "." not in k}
            raw = client.walk(OID_QFDB) or {}
            items = [(k.split(".")[1:], v) for k, v in raw.items()] if raw else [(k.split("."), v) for k, v in client.walk(OID_FDB).items()]
            for arcs, bport in items:
                if len(arcs) == 6 and bport in bridge:
                    fdb[":".join("%02X" % int(a) for a in arcs)] = bridge[bport]
        except (SnmpError, ValueError):
            pass
    return {"sys": sysinfo, "ports": ports, "fdb": fdb, "at": time.time()}


def snmp_test(dev):
    """'Test SNMP' in the device form."""
    try:
        c = SnmpClient(dev["host"], dev.get("snmp_community") or "public", dev.get("snmp_port"), timeout=2.5)
        r = switch_poll(c, want_fdb=True)
    except (SnmpError, OSError, ValueError, IndexError) as exc:
        return {"ok": False, "message": str(exc) if isinstance(exc, SnmpError) else "the answer didn't make sense (%s)" % exc}
    p = r["ports"].values()
    return {"ok": True, "message": "%s: %d ports (%d up), %d MAC addresses seen%s" % (
        r["sys"]["name"] or dev["host"], len(r["ports"]), sum(1 for x in p if x["oper"] == "up"), len(r["fdb"]),
        ", PoE" if any(x["poe"] for x in p) else ""), "descr": r["sys"]["descr"][:200]}


def fmt_bps(bps):
    if bps is None:
        return ""
    for unit, n in (("Gb/s", 1e9), ("Mb/s", 1e6), ("kb/s", 1e3)):
        if bps >= n:
            return "%.1f %s" % (bps / n, unit)
    return "%d b/s" % bps


class SwitchHub(object):
    """Reads every switch with SNMP on (ports every 15 s, address table every 2 min) and works out who is on which port."""
    POLL, FDB_EVERY = 15, 120

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.data, self.prev, self.next, self.fdb_at, self.busy = {}, {}, {}, {}, set()
        self.port_of = {}                # device id -> (switch id, ifIndex)
        self.err_hist = {}               # (switch id, ifIndex) -> deque of (t, total errors)
        self.err_logged, self.oper_seen, self.arp, self.arp_at = {}, {}, {}, 0.0
        self.pool = ThreadPoolExecutor(max_workers=4)
        threading.Thread(target=self._loop, name="switches", daemon=True).start()

    def _loop(self):
        while True:
            time.sleep(1)
            try:
                now = time.time()
                with self.m.lock:
                    sws = [dict(d) for d in self.m.devices if d.get("enabled", True) and d.get("snmp", "off") != "off"]
                for d in sws:
                    with self.lock:
                        if d["id"] in self.busy or self.next.get(d["id"], 0) > now:
                            continue
                        self.busy.add(d["id"])
                    self.pool.submit(self._poll, d)
                if now - self.arp_at > 60:
                    self.arp_at = now
                    try:
                        self.arp = {ip: mac.upper() for ip, mac in read_arp_table().items()}
                    except Exception:
                        pass
                self._map()
            except Exception as exc:        # this thread must never die
                safe_print("switches: %s" % exc)

    def _poll(self, d):
        sid = d["id"]
        try:
            want_fdb = time.time() - self.fdb_at.get(sid, 0) > self.FDB_EVERY
            c = SnmpClient(d["host"], d.get("snmp_community") or "public", d.get("snmp_port"))
            r = switch_poll(c, want_fdb)
            old = self.data.get(sid)
            if not want_fdb and old:
                r["fdb"] = old.get("fdb", {})
            else:
                self.fdb_at[sid] = time.time()
            if old and old.get("ports"):
                dt = max(1.0, r["at"] - old["at"])
                for idx, p in r["ports"].items():
                    o = old["ports"].get(idx)
                    if o:
                        for k, ok in (("in_bps", "in_oct"), ("out_bps", "out_oct")):
                            if p[ok] is not None and o.get(ok) is not None and p[ok] >= o[ok]:
                                p[k] = (p[ok] - o[ok]) * 8 / dt
            r["error"] = ""
            self.data[sid] = r
            self._events(d, r)
        except Exception as exc:
            msg = str(exc) if isinstance(exc, SnmpError) else "couldn't read the switch (%s)" % exc
            old = self.data.get(sid) or {"ports": {}, "fdb": {}, "sys": {}, "at": 0}
            old["error"] = msg
            self.data[sid] = old
        finally:
            self.next[sid] = time.time() + self.POLL
            with self.lock:
                self.busy.discard(sid)

    def _map(self):
        """device -> the switch port its MAC is learned on (the edge port: the one with the fewest MACs behind it)."""
        counts = {}
        for sid, r in self.data.items():
            for mac, idx in (r.get("fdb") or {}).items():
                counts[(sid, idx)] = counts.get((sid, idx), 0) + 1
        with self.m.lock:
            devs = [(d["id"], (d.get("mac") or self.arp.get(d["host"], "")).upper()) for d in self.m.devices]
        out = {}
        for did, mac in devs:          # keep the last known port: a link that goes down drops the MAC from the switch's table
            old = self.port_of.get(did)
            if old and old[1] in ((self.data.get(old[0]) or {}).get("ports") or {}):
                out[did] = old
            if not mac:
                continue
            best = None
            for sid, r in self.data.items():
                idx = (r.get("fdb") or {}).get(mac)
                if idx is not None and (best is None or counts[(sid, idx)] < counts[best]):
                    best = (sid, idx)
            if best:
                out[did] = best
        self.port_of = out

    def devices_on(self, sid, idx):
        return [did for did, where in self.port_of.items() if where == (sid, idx)]

    def _events(self, sw, r):
        now = time.time()
        counts = {}
        for idx in (r.get("fdb") or {}).values():
            counts[idx] = counts.get(idx, 0) + 1
        with self.m.lock:
            names = {d["id"]: d["name"] for d in self.m.devices}
        for idx, p in r["ports"].items():
            key = (sw["id"], idx)
            ours = [names[d] for d in self.devices_on(sw["id"], idx) if d in names]
            uplink = counts.get(idx, 0) >= 4
            who = (" (" + ", ".join(ours[:3]) + ")") if ours else (" (uplink)" if uplink else "")
            before = self.oper_seen.get(key)
            self.oper_seen[key] = p["oper"]
            if before and before != p["oper"] and (ours or uplink) and p["oper"] in ("up", "down"):
                with self.m.lock:
                    real = self.m._find(sw["id"])
                    if real:
                        self.m.add_event("INFO", real, "port %s %s%s" % (p["name"], "DOWN" if p["oper"] == "down" else "up again", who))
            if p["in_err"] is None and p["out_err"] is None:
                continue
            total = (p["in_err"] or 0) + (p["out_err"] or 0)
            hist = self.err_hist.setdefault(key, deque(maxlen=40))
            hist.append((now, total))
            recent = [v for t, v in hist if now - t <= 300]           # errors added within the last 5 minutes
            rise = total - min(recent) if recent else 0
            p["err_rise"] = rise if rise > 0 else 0
            if rise >= 10 and now - self.err_logged.get(key, 0) > 1800 and (ours or uplink):
                self.err_logged[key] = now
                with self.m.lock:
                    real = self.m._find(sw["id"])
                    if real:
                        self.m.add_event("INFO", real, "port %s%s: errors rising (+%d in 5 min) - check the cable / connector" % (p["name"], who, rise))

    # ----- for the dashboard -----
    def summary(self, sid):
        r = self.data.get(sid)
        if not r:
            return {"live": False, "error": "", "ports": []}
        ports = sorted(r["ports"].values(), key=lambda p: p["index"])
        return {"live": bool(r.get("at")) and time.time() - r["at"] < 60 and not r.get("error"), "error": r.get("error", ""),
                "name": r["sys"].get("name", ""), "descr": r["sys"].get("descr", "")[:160],
                "total": len(ports), "up": sum(1 for p in ports if p["oper"] == "up"),
                "poe_on": sum(1 for p in ports if p["poe"] == "on"), "poe_fault": sum(1 for p in ports if p["poe"] == "fault"),
                "err_ports": sum(1 for p in ports if p.get("err_rise")),
                "strip": [{"n": p["name"], "s": p["oper"], "poe": p["poe"], "e": bool(p.get("err_rise")), "i": p["index"]} for p in ports]}

    def detail(self, sid):
        r = self.data.get(sid)
        if not r:
            return None
        with self.m.lock:
            names = {d["id"]: (d["name"], d["host"]) for d in self.m.devices}
        counts = {}
        for idx in (r.get("fdb") or {}).values():
            counts[idx] = counts.get(idx, 0) + 1
        out = []
        for p in sorted(r["ports"].values(), key=lambda p: p["index"]):
            out.append({"index": p["index"], "name": p["name"], "alias": p["alias"], "oper": p["oper"], "admin": p["admin"],
                        "speed": p["speed"], "poe": p["poe"], "in": fmt_bps(p.get("in_bps")), "out": fmt_bps(p.get("out_bps")),
                        "err_rise": p.get("err_rise", 0), "errors": (p["in_err"] or 0) + (p["out_err"] or 0), "macs": counts.get(p["index"], 0),
                        "devices": [{"id": did, "name": names[did][0], "host": names[did][1]} for did in self.devices_on(sid, p["index"]) if did in names]})
        return dict(self.summary(sid), ports=out, uptime=r["sys"].get("uptime"))

    def where(self, did):
        """For a normal device card: which switch / port it's on."""
        loc = self.port_of.get(did)
        if not loc:
            return None
        sid, idx = loc
        r = self.data.get(sid) or {}
        p = (r.get("ports") or {}).get(idx)
        if not p:
            return None
        with self.m.lock:
            sw = self.m._find(sid)
        return {"switch_id": sid, "switch": (sw or {}).get("name") or r["sys"].get("name", ""), "port": p["name"], "oper": p["oper"],
                "speed": p["speed"], "poe": p["poe"], "err_rise": p.get("err_rise", 0),
                "stale": not r.get("at") or time.time() - r["at"] > 60 or bool(r.get("error"))}


def pjlink_probe(ip, timeout_ms=600):
    """For the network scan: does this IP speak PJLink? -> {} / {"pjlink": True, "name": ...}"""
    try:
        sock = socket.create_connection((ip, PJLINK_PORT), timeout=timeout_ms / 1000.0)
    except OSError:
        return {}
    try:
        sock.settimeout(1.0)
        greet = _LineSock(sock).readline()
    except (OSError, ConnectionError):
        return {}
    finally:
        try:
            sock.close()
        except OSError:
            pass
    if not greet.upper().startswith("PJLINK"):
        return {}
    found = {"pjlink": True, "name": ""}
    if greet.split()[1:2] == ["0"]:
        res = pjlink_check(ip, PJLINK_PORT, "", 1500, {})
        info = res.get("info") or {}
        label = " ".join(x for x in (info.get("maker", ""), info.get("model", "")) if x).strip()
        found["name"] = info.get("pj_name") or label
    return found


# --------------------------------------------------------------------------- #
#  Monitor state
# --------------------------------------------------------------------------- #

def now_ts():
    return time.time()


def safe_print(*args):
    """print() that never crashes on consoles that can't show some characters."""
    text = " ".join(str(a) for a in args)
    try:
        print(text, flush=True)
    except (UnicodeEncodeError, OSError, ValueError):
        try:
            enc = getattr(sys.stdout, "encoding", None) or "ascii"
            print(text.encode(enc, "replace").decode(enc, "replace"), flush=True)
        except Exception:
            pass


def fmt_ts(ts):
    return datetime.fromtimestamp(ts).strftime("%Y-%m-%d %H:%M:%S")


def fmt_duration(seconds):
    seconds = int(max(0, seconds))
    h, rem = divmod(seconds, 3600)
    m, s = divmod(rem, 60)
    if h:
        return "%dh %02dm %02ds" % (h, m, s)
    if m:
        return "%dm %02ds" % (m, s)
    return "%ds" % s


# Home-screen app icons (phone: Share > Add to Home Screen)
ICONS_B64 = {
    180: (
        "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"
        "FsPBan/9PynJZohwCND2AAAAAElFTkSuQmCC"
    ),
    192: (
        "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"
        "QmCC"
    ),
    512: (
        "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"
    ),
}


def web_manifest(show_name):
    return json.dumps({
        "name": show_name or APP_NAME, "short_name": "Show Monitor", "start_url": "/", "scope": "/",
        "display": "standalone", "orientation": "any", "background_color": "#0A0D12", "theme_color": "#0A0D12",
        "icons": [{"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any"},
                  {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any"}],
    })


def load_dashboard():
    """Return (html_bytes, source). A dashboard.html next to the program wins (for
    customising); otherwise the built-in copy is used, so a missing/blocked file
    can never stop the dashboard from opening."""
    seen = []
    for folder in (BASE_DIR, RES_DIR, os.path.dirname(os.path.abspath(sys.argv[0] or ".")), os.getcwd()):
        path = os.path.join(folder, DASHBOARD_FILE)
        if path in seen:
            continue
        seen.append(path)
        try:
            with open(path, "rb") as fh:
                data = fh.read()
            if b"/api/state" in data:  # sanity check it's really our page
                return data, path
        except OSError:
            continue
    if DASHBOARD_B64:
        import base64
        import gzip
        return gzip.decompress(base64.b64decode(DASHBOARD_B64)), "built-in"
    return None, "missing (looked in: %s)" % "; ".join(seen)


class ValidationError(Exception):
    pass


def clean_device(data, existing=None):
    """Validate and normalise a device dict coming from the UI / CSV."""
    dev = dict(existing or {})
    if "name" in data or not existing:
        name = str(data.get("name") or "").strip()
        if not name:
            raise ValidationError("Device name is required.")
        dev["name"] = name[:80]
    if "host" in data or not existing:
        host = str(data.get("host") or "").strip()
        if not host or " " in host or len(host) > 253:
            raise ValidationError("Enter a valid IP address or hostname.")
        dev["host"] = host
    if "group" in data or not existing:
        dev["group"] = (str(data.get("group") or "").strip() or "Other")[:40]
    if "check" in data or not existing:
        check = str(data.get("check") or "ping").strip().lower()
        if check not in CHECK_TYPES:
            raise ValidationError("Unknown check type: %s" % check)
        dev["check"] = check
    if "port" in data or not existing:
        port = data.get("port")
        if port in (None, ""):
            dev["port"] = None
        else:
            try:
                port = int(port)
            except (TypeError, ValueError):
                raise ValidationError("Port must be a number.")
            if not 1 <= port <= 65535:
                raise ValidationError("Port must be between 1 and 65535.")
            dev["port"] = port
    if dev.get("check") in ("tcp", "command") and not dev.get("port"):
        raise ValidationError("This check needs a port number.")
    for key, limit in (("command", 300), ("expect", 200), ("path", 300)):
        if key in data or not existing:
            dev[key] = str(data.get(key) or "")[:limit]
        dev.setdefault(key, "")
    if data.get("clear_password"):
        dev["password"] = ""
    elif data.get("password") not in (None, ""):
        dev["password"] = str(data.get("password"))[:64]
    dev.setdefault("password", "")
    if "signal_alarm" in data or not existing:
        dev["signal_alarm"] = bool(data.get("signal_alarm", True))
    if dev.get("check") == "command" and not (dev.get("command") or dev.get("expect")):
        raise ValidationError("Enter the command to send and/or the reply to expect.")
    # --- power control ---
    if "mac" in data or not existing:
        raw_mac = str(data.get("mac") or "").strip()
        mac = re.sub(r"[^0-9A-Fa-f]", "", raw_mac)
        if raw_mac and (len(mac) != 12 or re.search(r"[^0-9A-Fa-f:.\- ]", raw_mac)):
            raise ValidationError("MAC address should look like AA:BB:CC:DD:EE:FF.")
        dev["mac"] = ":".join(mac[i:i + 2] for i in range(0, 12, 2)).upper() if mac else ""
    dev.setdefault("mac", "")
    if "power_method" in data or not existing:
        method = str(data.get("power_method") or "").strip().lower()
        if not method:
            method = "pjlink" if dev.get("check") == "pjlink" else "none"
        if method not in POWER_METHODS:
            raise ValidationError("Unknown power method: %s" % method)
        dev["power_method"] = method
    dev.setdefault("power_method", "none")
    for key in ("power_on", "power_off"):
        if key in data or not existing:
            dev[key] = str(data.get(key) or "")[:300]
        dev.setdefault(key, "")
    if "power_port" in data or not existing:
        pp = data.get("power_port")
        if pp in (None, ""):
            dev["power_port"] = None
        else:
            try:
                pp = int(pp)
            except (TypeError, ValueError):
                raise ValidationError("Power port must be a number.")
            if not 1 <= pp <= 65535:
                raise ValidationError("Power port must be between 1 and 65535.")
            dev["power_port"] = pp
    dev.setdefault("power_port", None)
    if "power_expect" in data or not existing:
        dev["power_expect"] = "off" if str(data.get("power_expect") or "").lower() == "off" else "on"
    dev.setdefault("power_expect", "on")
    # --- control buttons (inputs / routes / presets) ---
    if "buttons" in data or not existing:
        buttons = []
        for b in (data.get("buttons") or [])[:24]:
            if not isinstance(b, dict):
                continue
            label = str(b.get("label") or "").strip()[:30]
            command = str(b.get("command") or "")[:300]
            if label and command:
                buttons.append({"label": label, "command": command})
        dev["buttons"] = buttons
    dev.setdefault("buttons", [])
    if "buttons_via" in data or not existing:
        via = str(data.get("buttons_via") or "tcp").lower()
        dev["buttons_via"] = via if via in ("tcp", "http") else "tcp"
    dev.setdefault("buttons_via", "tcp")
    if "buttons_port" in data or not existing:
        bp = data.get("buttons_port")
        if bp in (None, ""):
            dev["buttons_port"] = None
        else:
            try:
                bp = int(bp)
            except (TypeError, ValueError):
                raise ValidationError("Button port must be a number.")
            if not 1 <= bp <= 65535:
                raise ValidationError("Button port must be between 1 and 65535.")
            dev["buttons_port"] = bp
    dev.setdefault("buttons_port", None)
    # --- Windows login for remote shutdown (an admin account of THAT PC) ---
    if "shutdown_user" in data or not existing:
        dev["shutdown_user"] = str(data.get("shutdown_user") or "").strip()[:80]
    dev.setdefault("shutdown_user", "")
    if data.get("clear_shutdown_password"):
        dev["shutdown_password"] = ""
    elif data.get("shutdown_password") not in (None, ""):
        dev["shutdown_password"] = str(data.get("shutdown_password"))[:128]
    dev.setdefault("shutdown_password", "")
    # --- camera view ---
    if "cam_mode" in data or not existing:
        mode = str(data.get("cam_mode") or "none").lower()
        if mode not in CAM_MODES:
            raise ValidationError("Unknown camera source: %s" % mode)
        dev["cam_mode"] = mode
    dev.setdefault("cam_mode", "none")
    if "cam_url" in data or not existing:
        dev["cam_url"] = str(data.get("cam_url") or "").strip()[:500]
    dev.setdefault("cam_url", "")
    if "cam_url_sd" in data or not existing:       # the camera's light sub stream: live SD + small pictures (optional)
        dev["cam_url_sd"] = str(data.get("cam_url_sd") or "").strip()[:500]
    dev.setdefault("cam_url_sd", "")
    if "cam_user" in data or not existing:
        dev["cam_user"] = str(data.get("cam_user") or "").strip()[:80]
    dev.setdefault("cam_user", "")
    if data.get("clear_cam_password"):
        dev["cam_password"] = ""
    elif data.get("cam_password") not in (None, ""):
        dev["cam_password"] = str(data.get("cam_password"))[:128]
    dev.setdefault("cam_password", "")
    if "cam_fps" in data or not existing:
        try:
            dev["cam_fps"] = max(1, min(25, int(data.get("cam_fps") or 5)))
        except (TypeError, ValueError):
            dev["cam_fps"] = 5
    dev.setdefault("cam_fps", 5)
    m = re.match(r"^([a-zA-Z][\w+.-]*://)([^/@]+)@(.*)$", dev["cam_url"])
    if m:   # user:password@ inside the URL -> keep them in the login fields so viewers never see them
        from urllib.parse import unquote
        user, _, pw = m.group(2).partition(":")
        dev["cam_url"] = m.group(1) + m.group(3)
        dev["cam_user"] = unquote(user)[:80]
        if pw:
            dev["cam_password"] = unquote(pw)[:128]
    m = re.match(r"^([a-zA-Z][\w+.-]*://)([^/@]+)@(.*)$", dev["cam_url_sd"])
    if m:   # same for the sub stream (the camera has one login)
        from urllib.parse import unquote
        user, _, pw = m.group(2).partition(":")
        dev["cam_url_sd"] = m.group(1) + m.group(3)
        if not dev["cam_user"]:
            dev["cam_user"] = unquote(user)[:80]
            if pw:
                dev["cam_password"] = unquote(pw)[:128]
    if dev["cam_mode"] not in ("none", "ndi") and not dev["cam_url"]:
        raise ValidationError("Enter the camera's snapshot / stream URL (or set the camera source to None).")
    # --- PTZ control (uses the camera username / password above for HTTP and ONVIF) ---
    if "ptz_proto" in data or not existing:
        proto = str(data.get("ptz_proto") or "none").lower()
        if proto not in PTZ_PROTOCOLS:
            raise ValidationError("Unknown PTZ control: %s" % proto)
        dev["ptz_proto"] = proto
    dev.setdefault("ptz_proto", "none")
    if "ptz_port" in data or not existing:
        pp = data.get("ptz_port")
        if pp in (None, ""):
            dev["ptz_port"] = None
        else:
            try:
                pp = int(pp)
            except (TypeError, ValueError):
                raise ValidationError("PTZ port must be a number.")
            if not 1 <= pp <= 65535:
                raise ValidationError("PTZ port must be between 1 and 65535.")
            dev["ptz_port"] = pp
    dev.setdefault("ptz_port", None)
    if "ptz_presets" in data or not existing:
        presets, seen = [], set()
        raw = data.get("ptz_presets") or []
        if isinstance(raw, str):     # "1 Stage wide" per line (typed in the form, or "1 Wide; 2 Lectern" in CSV)
            lines, raw = [l for l in re.split(r"[\n;|]", raw) if l.strip()], []
            for line in lines:
                m = re.match(r"^\s*(\d{1,3})(?:\s*[:=,.)\-]\s*|\s+|$)(.*?)\s*$", line)
                if not m:
                    raise ValidationError("Preset lines start with the preset number, e.g. 1 Stage wide (not \"%s\")" % line.strip()[:30])
                raw.append({"num": m.group(1), "label": m.group(2)})
        for p in raw[:32]:
            if not isinstance(p, dict):
                continue
            try:
                num = int(p.get("num"))
            except (TypeError, ValueError):
                raise ValidationError("Preset lines start with the preset number, e.g. 1 Stage wide")
            if not 0 <= num <= PTZ_MAX_PRESET:
                raise ValidationError("Preset numbers go from 0 to %d." % PTZ_MAX_PRESET)
            if num in seen:
                raise ValidationError("Preset %d is in the list twice." % num)
            seen.add(num)
            presets.append({"num": num, "label": str(p.get("label") or "").strip()[:24]})
        dev["ptz_presets"] = presets
    dev.setdefault("ptz_presets", [])
    # --- audio levels (meters from the mixer) ---
    if "audio_src" in data or not existing:
        src = str(data.get("audio_src") or "none").lower()
        if src not in AUDIO_SOURCES:
            raise ValidationError("Unknown audio source: %s" % src)
        dev["audio_src"] = src
    dev.setdefault("audio_src", "none")
    if "audio_host" in data or not existing:     # the mixer's IP if it isn't this device (e.g. a Dante box showing desk channels)
        ah = str(data.get("audio_host") or "").strip()
        if ah == dev.get("host") or ah == str(data.get("host") or "").strip():
            ah = ""
        if " " in ah or len(ah) > 253:
            raise ValidationError("Enter the mixer's IP address (or leave it empty when this device is the mixer).")
        dev["audio_host"] = ah
    dev.setdefault("audio_host", "")
    if "audio_port" in data or not existing:
        ap = data.get("audio_port")
        if ap in (None, ""):
            dev["audio_port"] = None
        else:
            try:
                ap = int(ap)
            except (TypeError, ValueError):
                raise ValidationError("Audio port must be a number.")
            if not 1 <= ap <= 65535:
                raise ValidationError("Audio port must be between 1 and 65535.")
            dev["audio_port"] = ap
    dev.setdefault("audio_port", None)
    if "audio_points" in data or not existing:
        dev["audio_points"] = parse_audio_points(data.get("audio_points") or [])
    dev.setdefault("audio_points", [])
    for key, default, lo, hi, kind in (("audio_silence_db", -60.0, -128.0, 0.0, float), ("audio_silence_s", 10, 2, 3600, int),
                                       ("audio_loud_db", -3.0, -60.0, 10.0, float), ("audio_loud_s", 3, 1, 600, int)):
        if key in data or not existing:
            v = data.get(key, default)
            if key == "audio_loud_db" and v in (None, ""):
                dev[key] = None                  # blank = no "too loud" warning
                continue
            try:
                dev[key] = max(lo, min(hi, kind(float(v if v not in (None, "") else default))))
            except (TypeError, ValueError):
                raise ValidationError("Audio levels and times must be numbers.")
        dev.setdefault(key, default)
    if "audio_hours" in data or not existing:
        hours = str(data.get("audio_hours") or "").strip()[:120]
        parse_audio_hours(hours)
        dev["audio_hours"] = hours
    dev.setdefault("audio_hours", "")
    if "audio_notify" in data or not existing:     # NO AUDIO is never an alarm to acknowledge; this only sends it out
        dev["audio_notify"] = bool(data.get("audio_notify", False))
    dev.setdefault("audio_notify", False)
    dev.pop("audio_alarm", None)
    if "snmp" in data or not existing:           # network switch: read its ports over SNMP v2c (read-only)
        dev["snmp"] = "v2c" if str(data.get("snmp") or "off").lower() in ("v2c", "on", "yes", "true", "1") else "off"
    dev.setdefault("snmp", "off")
    if data.get("clear_snmp_community"):
        dev["snmp_community"] = ""
    elif data.get("snmp_community") not in (None, ""):
        dev["snmp_community"] = str(data.get("snmp_community"))[:64]
    dev.setdefault("snmp_community", "")
    if "snmp_port" in data or not existing:
        sp = data.get("snmp_port")
        if sp in (None, ""):
            dev["snmp_port"] = None
        else:
            try:
                sp = int(sp)
            except (TypeError, ValueError):
                raise ValidationError("SNMP port must be a number.")
            if not 1 <= sp <= 65535:
                raise ValidationError("SNMP port must be between 1 and 65535.")
            dev["snmp_port"] = sp
    dev.setdefault("snmp_port", None)
    if "matrix" in data or not existing:           # video matrix: routing panel + presets
        mx = str(data.get("matrix") or "none").lower()
        if mx not in MATRIX_MODELS and mx != "none":
            raise ValidationError("Unknown matrix model.")
        dev["matrix"] = mx
    dev.setdefault("matrix", "none")
    for key, what, hi in (("matrix_port", "Matrix port", 65535), ("matrix_inputs", "Number of inputs", MATRIX_MAX),
                          ("matrix_outputs", "Number of outputs", MATRIX_MAX)):
        if key in data or not existing:
            v = data.get(key)
            if v in (None, "", 0, "0"):
                dev[key] = None
            else:
                try:
                    v = int(v)
                except (TypeError, ValueError):
                    raise ValidationError("%s must be a number." % what)
                if not 1 <= v <= hi:
                    raise ValidationError("%s must be between 1 and %d." % (what, hi))
                dev[key] = v
        dev.setdefault(key, None)
    if "matrix_route_cmd" in data or not existing:
        dev["matrix_route_cmd"] = str(data.get("matrix_route_cmd") or "").strip()[:200]
    dev.setdefault("matrix_route_cmd", "")
    if "matrix_via" in data or not existing:
        dev["matrix_via"] = "http" if str(data.get("matrix_via") or "").lower() == "http" else "tcp"
    dev.setdefault("matrix_via", "tcp")
    if data.get("clear_matrix_password"):          # Extron telnet password (secret: has_matrix_password, never exported)
        dev["matrix_password"] = ""
    elif data.get("matrix_password") not in (None, ""):
        dev["matrix_password"] = str(data.get("matrix_password"))[:64]
    dev.setdefault("matrix_password", "")
    if dev["matrix"] == "custom" and not dev["matrix_route_cmd"] and ("matrix" in data or "matrix_route_cmd" in data):
        raise ValidationError("Write the route command, e.g. {in}*{out}! ({in} / {out} = the numbers).")
    for key in ("matrix_in_names", "matrix_out_names"):
        if key in data or not existing:
            dev[key] = parse_matrix_names(data.get(key))
        dev.setdefault(key, {})
    if "matrix_presets" in data and isinstance(data.get("matrix_presets"), list):
        presets = []
        for p in data["matrix_presets"][:20]:
            if isinstance(p, dict) and str(p.get("name") or "").strip() and isinstance(p.get("routes"), dict):
                routes = {}
                for o, i in p["routes"].items():
                    try:
                        if 1 <= int(o) <= MATRIX_MAX and 1 <= int(i) <= MATRIX_MAX:
                            routes[str(int(o))] = int(i)
                    except (TypeError, ValueError):
                        pass
                presets.append({"name": str(p["name"]).strip()[:40], "routes": routes})
        dev["matrix_presets"] = presets
    dev.setdefault("matrix_presets", [])
    if "matrix_expect" in data:
        dev["matrix_expect"] = str(data.get("matrix_expect") or "")[:40]
    dev.setdefault("matrix_expect", "")
    if "stats" in data or not existing:
        dev["stats"] = "off" if str(data.get("stats") or "auto").lower() == "off" else "auto"
    dev.setdefault("stats", "auto")
    if "stats_port" in data or not existing:
        sp = data.get("stats_port")
        if sp in (None, ""):
            dev["stats_port"] = None
        else:
            try:
                sp = int(sp)
            except (TypeError, ValueError):
                raise ValidationError("Agent port must be a number.")
            if not 1 <= sp <= 65535:
                raise ValidationError("Agent port must be between 1 and 65535.")
            dev["stats_port"] = sp
    dev.setdefault("stats_port", None)
    if "watch_procs" in data or not existing:      # programs that must be running (names as the agent lists them)
        raw = data.get("watch_procs") or []
        if isinstance(raw, str):
            raw = re.split(r"[\n;,]", raw)
        procs, seen = [], set()
        for p in raw[:20]:
            p = str(p or "").strip()[:80]
            if p and proc_key(p) not in seen:
                seen.add(proc_key(p))
                procs.append(p)
        dev["watch_procs"] = procs
    dev.setdefault("watch_procs", [])
    if "watch_displays" in data or not existing:
        try:
            dev["watch_displays"] = max(0, min(16, int(data.get("watch_displays") or 0)))
        except (TypeError, ValueError):
            raise ValidationError("Screens must be a number (0 = don't check).")
    dev.setdefault("watch_displays", 0)
    if "watch_notify" in data or not existing:
        dev["watch_notify"] = bool(data.get("watch_notify", True))
    dev.setdefault("watch_notify", True)
    if dev["audio_src"] != "none" and not dev["audio_points"]:
        raise ValidationError("Pick at least one channel, bus or matrix to watch (or set Audio levels to None).")
    if "notes" in data or not existing:
        dev["notes"] = str(data.get("notes", "") or "").strip()[:200]
    if "critical" in data or not existing:
        dev["critical"] = bool(data.get("critical", False))
    if "enabled" in data or not existing:
        dev["enabled"] = bool(data.get("enabled", True))
    dev.setdefault("id", uuid.uuid4().hex[:10])
    return dev


class DeviceRuntime(object):
    """Live status for one device (not saved to disk)."""

    def __init__(self):
        self.reset()

    def reset(self):
        self.status = "unknown"        # unknown | up | down
        self.latency = None
        self.history = deque(maxlen=HISTORY_LEN)
        self.fails = 0                 # consecutive failures
        self.since = now_ts()          # when the current status started
        self.last_seen = None
        self.last_check = None
        self.checks = 0
        self.ok = 0
        self.acked = False
        self.down_since = None
        self.cache = {}                # protocol session cache (PJLink class, input names...)
        self.info = None               # last details from a signal check
        self.signal_text = ""
        self.sig_state = "na"          # na | ok | bad
        self.sig_bad = 0
        self.sig_since = None
        self.sig_acked = False
        self.power_grace_until = None  # after switching on: don't alarm while it boots / warms up
        self.power_off_at = None       # when Show Monitor last switched it off
        self.pj_off_seen = True        # projector said Standby / Cooling since it last said On (True: no reading yet)
        self.down_logged = False
        self.aud_state = "na"          # audio: na | ok | silent | loud
        self.aud_since = None
        self.aud_acked = False
        self.aud_text = ""
        self.aud_points = []
        self.aud_live = False
        self.aud_armed = True
        self.aud_model = ""
        self.stats = None              # last reading from the Show Monitor Agent on this PC
        self.stats_at = None
        self.stats_warn = ""
        self.watch_state = "na"        # programs / screens: na | ok | bad
        self.watch_items = []
        self.watch_text = ""
        self.watch_since = None
        self.matrix_warn = ""          # routing differs from the expected preset


class Monitor(object):
    def __init__(self, config_path):
        self.config_path = config_path
        self.lock = threading.RLock()
        self.show_name = APP_NAME
        self.settings = dict(DEFAULT_SETTINGS)
        self.devices = []              # list of device config dicts (ordered)
        self.runtime = {}              # id -> DeviceRuntime
        self.events = deque(maxlen=MAX_EVENTS)
        self.ignored_ips = set()       # auto-detect: devices the user dismissed
        self.groups = []               # ordered [{"name", "color"}] - stays even when devices are off
        self.phone = {"pin_hash": "", "salt": "", "can_edit": False, "tokens": {}}   # phone control (PIN)
        self.alerts = dict(ALERT_DEFAULTS)   # Telegram / email / report / watchdog
        self.schedule = []                   # power schedule lines
        self.updates = {"auto": True, "repo": "", "token": ""}   # self-update (repo "" = the one built in)
        self.maint = {}                # device id -> {until, note}: maintenance / rehearsal, no alarms or alerts
        self.net_lost = None           # {since, rounds, announced}: no device answers at all (our own network?)
        self.net_last_ok = None
        self.net_quiet_until = 0
        self.current_show = ""         # file in shows/ that mirrors the open show ("" = not saved as a show yet)
        self.notifier = None
        self.round_done = time.time()  # when the last check round finished (the stuck guard watches it)
        self.expect_changed = False    # a projector switched on elsewhere reset power_expect: save after the round
        self.history = None           # History (minute samples + events on disk)
        self.pin_fails = {}            # ip -> [failed tries, locked until]
        self.started = now_ts()
        self.wake = threading.Event()
        self.stop_flag = threading.Event()
        self.pool = ThreadPoolExecutor(max_workers=64)
        self.load()

    # ---------- persistence ----------
    def load(self):
        if not os.path.exists(self.config_path):
            self.save()
            return
        try:
            with open(self.config_path, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        except (OSError, ValueError) as exc:
            print("! Could not read %s (%s). Starting with an empty list." % (self.config_path, exc))
            return
        self._apply_show(data)
        cur = str(data.get("current_show") or "")
        self.current_show = cur if re.fullmatch(r"[\w-]+\.json", cur) else ""
        for k, v in (data.get("maintenance") or {}).items() if isinstance(data.get("maintenance"), dict) else []:
            try:
                self.maint[str(k)] = {"until": float(v["until"]), "note": str(v.get("note") or "")[:80]}
            except (TypeError, ValueError, KeyError, AttributeError):
                pass
        alerts = data.get("alerts") or {}
        if isinstance(alerts, dict):
            for key, default in ALERT_DEFAULTS.items():
                if key in alerts:
                    try:
                        self.alerts[key] = type(default)(alerts[key])
                    except (TypeError, ValueError):
                        pass
        try:
            self.updates = clean_updates(data.get("updates") or {}, self.updates)
        except ValidationError:
            pass
        phone = data.get("phone") or {}
        if isinstance(phone, dict):
            self.phone["pin_hash"] = str(phone.get("pin_hash") or "")
            self.phone["salt"] = str(phone.get("salt") or "")
            self.phone["can_edit"] = bool(phone.get("can_edit"))
            tokens = phone.get("tokens") if isinstance(phone.get("tokens"), dict) else {}
            self.phone["tokens"] = {str(k): v for k, v in tokens.items() if isinstance(v, dict)}

    def _apply_show(self, data):
        """Load the show part of a config (devices, groups, schedule, check settings, name): at start, or when a show opens.
        Machine settings (phone PIN, alerts, updates) are not part of a show."""
        self.show_name = str(data.get("show_name") or APP_NAME)[:80]
        self.ignored_ips = set(str(x) for x in (data.get("ignored_ips") or []))
        self.groups, self.devices, self.runtime = [], [], {}
        for g in data.get("groups") or []:
            if isinstance(g, dict) and str(g.get("name") or "").strip():
                color = str(g.get("color") or "")
                self.groups.append({"name": str(g["name"]).strip()[:40],
                                    "color": color if re.fullmatch(r"#[0-9A-Fa-f]{6}", color) else ""})
        try:
            self.schedule = clean_schedule(data.get("schedule") or [])
        except ValidationError:
            self.schedule = []
        settings = data.get("settings") or {}
        self.settings = dict(DEFAULT_SETTINGS)
        for key, default in DEFAULT_SETTINGS.items():
            try:
                self.settings[key] = type(default)(settings.get(key, default))
            except (TypeError, ValueError):
                self.settings[key] = default
        self._clamp_settings()
        skipped = 0
        for raw in data.get("devices") or []:
            try:
                dev = clean_device(raw)
                if raw.get("id"):
                    dev["id"] = str(raw["id"])[:40]
                self.devices.append(dev)
                self.runtime[dev["id"]] = DeviceRuntime()
            except (ValidationError, AttributeError, TypeError) as exc:
                skipped += 1
                print("! Skipped device %r: %s" % (raw.get("name") if isinstance(raw, dict) else raw, exc))
        self._ensure_groups()
        return skipped

    # ---------- shows: one file per event in shows/, the open one kept up to date on every save ----------
    SHOW_KEYS = ("show_name", "settings", "devices", "groups", "ignored_ips", "schedule")

    def shows_dir(self):
        return os.path.join(os.path.dirname(os.path.abspath(self.config_path)), "shows")

    def _show_path(self, file):
        if not re.fullmatch(r"[\w-]{1,60}\.json", str(file or "")):
            raise ValidationError("Unknown show.")
        return os.path.join(self.shows_dir(), file)

    def _show_data(self):
        self._ensure_groups()
        return {"format": "showmonitor-show", "app_version": APP_VERSION, "saved": now_ts(),
                "show_name": self.show_name, "settings": self.settings, "devices": self.devices, "groups": self.groups,
                "ignored_ips": sorted(self.ignored_ips), "schedule": self.schedule}

    def _write_json(self, path, data):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=2, ensure_ascii=False)
        os.replace(tmp, path)

    def _read_show(self, file):
        try:
            with open(self._show_path(file), encoding="utf-8") as fh:
                data = json.load(fh)
        except OSError:
            raise ValidationError("That show file isn't there any more.")
        except ValueError:
            raise ValidationError("That show file is damaged (not readable).")
        if not isinstance(data, dict) or not isinstance(data.get("devices", []), list):
            raise ValidationError("That file isn't a Show Monitor show.")
        return data

    def _new_show_file(self, name):
        slug = re.sub(r"[^\w-]+", "-", name.strip().lower()).strip("-")[:50] or "show"
        file, n = slug + ".json", 2
        while os.path.exists(os.path.join(self.shows_dir(), file)):
            file, n = "%s-%d.json" % (slug, n), n + 1
        return file

    def list_shows(self):
        out = []
        try:
            names = [f for f in os.listdir(self.shows_dir()) if re.fullmatch(r"[\w-]{1,60}\.json", f)]
        except OSError:
            names = []
        for f in names:
            try:
                with open(os.path.join(self.shows_dir(), f), encoding="utf-8") as fh:
                    data = json.load(fh)
                out.append({"file": f, "name": str(data.get("show_name") or f[:-5]), "devices": len(data.get("devices") or []),
                            "groups": len(data.get("groups") or []), "saved": data.get("saved"), "current": f == self.current_show})
            except (OSError, ValueError, AttributeError):
                out.append({"file": f, "name": f[:-5] + " (damaged)", "devices": 0, "groups": 0, "saved": None,
                            "current": f == self.current_show, "damaged": True})
        return sorted(out, key=lambda s: (not s["current"], -(s["saved"] or 0)))

    def _name_taken(self, name, except_file=None):
        return any(s["name"].strip().lower() == name.strip().lower() and s["file"] != except_file for s in self.list_shows())

    def _free_name(self, name, mark):
        if not self._name_taken(name):
            return name
        n = 1
        while True:
            cand = "%s (%s%s)" % (name, mark, "" if n == 1 else " %d" % n)
            if not self._name_taken(cand):
                return cand
            n += 1

    def save_show_as(self, name):
        name = str(name or "").strip()[:80]
        if not name:
            raise ValidationError("Give the show a name.")
        if self._name_taken(name):
            raise ValidationError("There's already a show called \"%s\". Pick another name." % name)
        with self.lock:
            self.show_name = name
            self.current_show = self._new_show_file(name)
            self.save()
            self.add_event("INFO", None, "show saved as \"%s\"" % name)
        return self.current_show

    def open_show(self, file):
        data = self._read_show(file)
        with self.lock:
            if not self.current_show and self.devices:      # never lose a list that wasn't saved as a show
                self.current_show = self._new_show_file(self.show_name or "Show")
                self.save()
            skipped = self._apply_show(data)
            self.current_show = file
            self.save()
            self.add_event("INFO", None, "show opened: \"%s\" (%d devices)" % (self.show_name, len(self.devices)) +
                           (" - %d device(s) skipped (damaged)" % skipped if skipped else ""))
        self.wake.set()
        return {"name": self.show_name, "devices": len(self.devices), "skipped": skipped}

    def new_show(self, name, source=""):
        name = str(name or "").strip()[:80]
        if not name:
            raise ValidationError("Give the new show a name.")
        if self._name_taken(name):
            raise ValidationError("There's already a show called \"%s\". Pick another name." % name)
        if source:
            data = self._read_show(source)
        else:
            data = {"devices": [], "groups": [], "schedule": [], "settings": dict(self.settings)}
        data = dict(data, show_name=name, saved=now_ts(), format="showmonitor-show")
        file = self._new_show_file(name)
        self._write_json(os.path.join(self.shows_dir(), file), data)
        return self.open_show(file)

    def delete_show(self, file):
        path = self._show_path(file)
        if file == self.current_show:
            raise ValidationError("That show is open. Open another show first, then delete this one.")
        try:
            os.remove(path)
        except OSError:
            raise ValidationError("Couldn't delete that show file.")

    def rename_show(self, file, name):
        name = str(name or "").strip()[:80]
        if not name:
            raise ValidationError("Give the show a name.")
        if self._name_taken(name, except_file=file):
            raise ValidationError("There's already a show called \"%s\". Pick another name." % name)
        with self.lock:
            if file == self.current_show:
                self.show_name = name
                self.save()
                return
            data = self._read_show(file)
            data["show_name"] = name
            self._write_json(self._show_path(file), data)

    def export_show(self, file=None):
        """A show as a file to download: passwords left out (they never go to a browser)."""
        with self.lock:
            data = self._read_show(file) if file and file != self.current_show else self._show_data()
            data = json.loads(json.dumps(data))
        for d in data.get("devices") or []:
            for key in ("password", "shutdown_password", "cam_password", "snmp_community", "matrix_password"):
                d.pop(key, None)
        data["exported"] = now_ts()
        data["note"] = "Passwords are not included: enter them again after importing."
        return data

    def import_show(self, data, name=""):
        if not isinstance(data, dict) or not isinstance(data.get("devices"), list):
            raise ValidationError("That file isn't a Show Monitor show (export one from the Shows window).")
        good, bad = [], 0
        for raw in data["devices"][:2000]:
            try:
                dev = clean_device(raw)
                if isinstance(raw, dict) and raw.get("id"):
                    dev["id"] = str(raw["id"])[:40]
                good.append(dev)
            except (ValidationError, AttributeError, TypeError):
                bad += 1
        name = self._free_name(str(name or data.get("show_name") or "Imported show").strip()[:70], "imported")
        clean = {k: data.get(k) for k in self.SHOW_KEYS if k in data}
        clean.update(devices=good, show_name=name, saved=now_ts(), format="showmonitor-show")
        file = self._new_show_file(name)
        self._write_json(os.path.join(self.shows_dir(), file), clean)
        return {"file": file, "name": name, "devices": len(good), "skipped": bad}

    def _ensure_groups(self):
        """Every group used by a device exists in the ordered list and has a colour."""
        names = [g["name"] for g in self.groups]
        for d in self.devices:
            if d["group"] not in names:
                self.groups.append({"name": d["group"], "color": ""})
                names.append(d["group"])
        used = set(g["color"] for g in self.groups if g["color"])
        for g in self.groups:
            if not g["color"]:
                free = [c for c in GROUP_COLORS if c not in used] or GROUP_COLORS
                g["color"] = free[0]
                used.add(g["color"])

    def set_groups(self, items):
        """Order, colours and renames from the Settings > Groups editor."""
        with self.lock:
            new, seen = [], set()
            for it in items or []:
                if not isinstance(it, dict):
                    continue
                name = str(it.get("name") or "").strip()[:40]
                if not name or name.lower() in seen:
                    continue
                seen.add(name.lower())
                old = str(it.get("old") or "").strip()
                if old and old != name:
                    for d in self.devices:
                        if d["group"] == old:
                            d["group"] = name
                    for e in self.schedule:           # a schedule line for the group follows the new name
                        if e.get("target") == "group:" + old:
                            e["target"] = ("group:" + name)[:60]
                color = str(it.get("color") or "")
                new.append({"name": name, "color": color if re.fullmatch(r"#[0-9A-Fa-f]{6}", color) else ""})
            self.groups = new
            self.save()

    def move_device(self, dev_id, group=None, before_id=None):
        """Drag and drop: move a device to a group and position."""
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            if group:
                dev["group"] = str(group).strip()[:40] or dev["group"]
            self.devices.remove(dev)
            idx = None
            if before_id:
                for i, d in enumerate(self.devices):
                    if d["id"] == before_id:
                        idx = i
                        break
            if idx is None:
                last = [i for i, d in enumerate(self.devices) if d["group"] == dev["group"]]
                idx = (last[-1] + 1) if last else len(self.devices)
            self.devices.insert(idx, dev)
            self.save()

    def power(self, dev_id, on):
        """Switch a device on/off (PJLink, Wake-on-LAN/shutdown, command, URL) or just mark it."""
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            dev = dict(dev)
        try:
            ok, msg = run_power_action(dev, on)
        except Exception as exc:
            ok, msg = False, str(exc)
        with self.lock:
            real = self._find(dev_id)
            if real is None:
                raise KeyError(dev_id)
            rt = self.runtime.setdefault(dev_id, DeviceRuntime())
            if ok:
                real["power_expect"] = "on" if on else "off"
                rt.power_grace_until = (now_ts() + POWER_GRACE.get(real.get("power_method") or "none", 60)) if on else None
                rt.power_off_at = None if on else now_ts()
                rt.acked = False
                self.save()
                self.add_event("INFO", real, ("switched on" if on else "switched off") + (" - " + msg if msg else ""))
            else:
                self.add_event("INFO", real, "switch %s failed - %s" % ("on" if on else "off", msg))
        self.wake.set()
        return ok, msg

    def _pjlink_target(self, dev_id):
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            if dev["check"] != "pjlink" and dev.get("power_method") != "pjlink":
                raise ValidationError("Input switching and video mute work with PJLink projectors / displays.")
            rt = self.runtime.setdefault(dev_id, DeviceRuntime())
            port = dev.get("port") if dev["check"] == "pjlink" and dev.get("port") else PJLINK_PORT
            return dict(dev), rt, port

    def set_input(self, dev_id, code):
        code = str(code or "").strip().upper()
        if not re.fullmatch(r"[1-9][1-9A-Z]", code):
            raise ValidationError("Unknown input.")
        dev, rt, port = self._pjlink_target(dev_id)
        cls2 = str(rt.cache.get("class", "1")).startswith("2") or not code.isdigit()
        label = (rt.cache.get("input_names") or {}).get(code) or "%s %s" % (PJLINK_INPUT_TYPES.get(code[:1], "Input"), code[1:])
        ok, msg = pjlink_command(dev["host"], port, dev.get("password", ""), ("%2INPT " if cls2 else "%1INPT ") + code)
        with self.lock:
            real = self._find(dev_id) or dev
            if ok:
                self.add_event("INFO", real, "input switched to %s" % label)
                rt.cache["cmd_input"] = (code, time.time())   # so the change isn't logged twice
                rt.last_check = None          # read the new input straight away
            else:
                self.add_event("INFO", real, "input switch to %s failed - %s" % (label, msg))
        self.wake.set()
        return ok, ("Switched to %s" % label) if ok else msg

    def set_mute(self, dev_id, on):
        dev, rt, port = self._pjlink_target(dev_id)
        ok, msg = pjlink_command(dev["host"], port, dev.get("password", ""), "%1AVMT " + ("11" if on else "10"))
        with self.lock:
            real = self._find(dev_id) or dev
            self.add_event("INFO", real, ("video muted" if on else "video unmuted") if ok else "video mute failed - %s" % msg)
            if ok:
                rt.last_check = None
        self.wake.set()
        return ok, ("Video muted" if on else "Video back") if ok else msg

    def press_button(self, dev_id, index):
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            dev = dict(dev)
        buttons = dev.get("buttons") or []
        try:
            button = buttons[int(index)]
        except (ValueError, TypeError, IndexError):
            raise ValidationError("Unknown button.")
        port = dev.get("buttons_port") or dev.get("port")
        if dev.get("buttons_via") == "http":
            ok, msg = http_request(dev["host"], port, button["command"])
        else:
            ok, msg = tcp_send(dev["host"], port, button["command"])
        with self.lock:
            real = self._find(dev_id) or dev
            self.add_event("INFO", real, ("\"%s\" sent" % button["label"]) + (" - " + re.sub(r"^sent, ", "", msg) if ok and msg != "sent" else "")
                           if ok else "\"%s\" failed - %s" % (button["label"], msg))
            rt = self.runtime.get(dev_id)
            if rt and ok:
                rt.last_check = None          # signal checks re-read right away
        self.wake.set()
        return ok, ("%s: %s" % (button["label"], msg)) if ok else msg

    def bulk_power(self, ids, on):
        from concurrent.futures import ThreadPoolExecutor as _TPE
        ids = [str(i) for i in ids][:200]
        results = {}
        with _TPE(max_workers=16) as ex:
            futures = {i: ex.submit(self.power, i, on) for i in ids}
            for i, fut in futures.items():
                try:
                    ok, msg = fut.result()
                except KeyError:
                    ok, msg = False, "device not found"
                results[i] = {"ok": ok, "message": msg}
        return results

    # ---------- phone control (PIN) ----------
    @staticmethod
    def _pin_hash(salt, pin):
        return hashlib.pbkdf2_hmac("sha256", pin.encode("utf-8"), salt.encode("utf-8"), 60000).hex()

    def phone_settings(self, data):
        with self.lock:
            if "pin" in data and data["pin"] is not None:
                pin = str(data["pin"]).strip()
                if pin and not re.fullmatch(r"\d{4,8}", pin):
                    raise ValidationError("The phone PIN must be 4 to 8 digits.")
                if pin:
                    self.phone["salt"] = uuid.uuid4().hex
                    self.phone["pin_hash"] = self._pin_hash(self.phone["salt"], pin)
                else:
                    self.phone["salt"] = self.phone["pin_hash"] = ""
                self.phone["tokens"] = {}          # a new PIN signs every phone out
            if "can_edit" in data:
                self.phone["can_edit"] = bool(data["can_edit"])
            if data.get("signout_all"):
                self.phone["tokens"] = {}
        self.save()

    def phone_login(self, pin, ip, ua):
        """-> (token, "") or (None, reason). 5 wrong PINs lock that phone out for a minute."""
        now = time.time()
        with self.lock:
            if not self.phone["pin_hash"]:
                return None, "No phone PIN is set. Set one on the show laptop: Settings > Phone control."
            fails, until = self.pin_fails.get(ip, [0, 0.0])
            if until > now:
                return None, "Too many wrong PINs. Try again in %d s." % int(until - now + 1)
            salt, want = self.phone["salt"], self.phone["pin_hash"]
        import hmac
        if not hmac.compare_digest(self._pin_hash(salt, str(pin or "").strip()), want):
            with self.lock:
                fails += 1
                self.pin_fails[ip] = [fails, now + (60 if fails >= 5 else 0) * (1 if fails < 8 else 5)]
            return None, "Wrong PIN." + (" Locked for a minute." if fails >= 5 else "")
        token = uuid.uuid4().hex + uuid.uuid4().hex
        with self.lock:
            self.pin_fails.pop(ip, None)
            tokens = self.phone["tokens"]
            tokens[hashlib.sha256(token.encode()).hexdigest()] = {"ip": ip, "device": describe_user_agent(ua)[0] or "browser", "at": now_ts()}
            while len(tokens) > 30:                 # keep the 30 newest phones
                tokens.pop(min(tokens, key=lambda k: tokens[k].get("at", 0)))
        self.save()
        return token, ""

    def phone_check(self, token):
        if not token or len(token) > 100:
            return False
        with self.lock:
            return bool(self.phone["pin_hash"]) and hashlib.sha256(token.encode()).hexdigest() in self.phone["tokens"]

    def phone_logout(self, token):
        with self.lock:
            found = self.phone["tokens"].pop(hashlib.sha256((token or "").encode()).hexdigest(), None)
        if found:
            self.save()

    def save(self):
        with self.lock:
            self._ensure_groups()
            data = {
                "show_name": self.show_name,
                "settings": self.settings,
                "devices": self.devices,
                "ignored_ips": sorted(self.ignored_ips),
                "groups": self.groups,
                "phone": self.phone,
                "alerts": self.alerts,
                "schedule": self.schedule,
                "updates": self.updates,
                "current_show": self.current_show,
                "maintenance": self.maint,
            }
            tmp = self.config_path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(data, fh, indent=2, ensure_ascii=False)
            os.replace(tmp, self.config_path)
            if self.current_show:          # the open show's file follows every change
                try:
                    self._write_json(self._show_path(self.current_show), self._show_data())
                except (OSError, ValidationError) as exc:
                    safe_print("! Couldn't save the show file %s (%s)" % (self.current_show, exc))

    def _clamp_settings(self):
        s = self.settings
        s["interval"] = min(60.0, max(0.5, float(s["interval"])))
        s["timeout_ms"] = min(10000, max(100, int(s["timeout_ms"])))
        s["fail_threshold"] = min(20, max(1, int(s["fail_threshold"])))
        s["warn_latency_ms"] = min(10000, max(1, int(s["warn_latency_ms"])))
        s["watch_new"] = bool(s.get("watch_new", True))
        s["watch_minutes"] = min(60, max(1, int(s.get("watch_minutes", 5))))
        s["problems_first"] = bool(s.get("problems_first", False))
        s["hot_c"] = min(110, max(40, int(s.get("hot_c", 85))))
        s["busy_pct"] = min(100, max(30, int(s.get("busy_pct", 95))))

    # ---------- events ----------
    def add_event(self, kind, dev, detail=""):
        ev = {
            "ts": now_ts(),
            "kind": kind,                      # DOWN | UP | INFO
            "device_id": dev.get("id") if dev else None,
            "name": dev.get("name") if dev else "",
            "host": dev.get("host") if dev else "",
            "group": dev.get("group") if dev else "",
            "critical": bool(dev.get("critical")) if dev else False,
            "detail": detail,
            "maint": bool(dev and self.in_maint(dev.get("id"))),     # during maintenance: logged, but no alerts
            "net": bool(dev) and (bool(self.net_lost) or (kind in ("UP", "SIGOK") and now_ts() < self.net_quiet_until)),   # part of a whole-network outage
        }
        self.events.append(ev)
        self._write_log(ev)
        if self.notifier is not None:
            self.notifier.on_event(ev)
        if self.history is not None:
            self.history.on_event(ev)
        stamp = datetime.fromtimestamp(ev["ts"]).strftime("%H:%M:%S")
        safe_print("[%s] %-5s %s %s %s" % (stamp, kind, ev["name"], ev["host"], detail))

    def _write_log(self, ev):
        try:
            os.makedirs(LOG_DIR, exist_ok=True)
            path = os.path.join(LOG_DIR, datetime.fromtimestamp(ev["ts"]).strftime("%Y-%m-%d") + ".csv")
            new_file = not os.path.exists(path)
            with open(path, "a", newline="", encoding="utf-8-sig") as fh:
                writer = csv.writer(fh)
                if new_file:
                    writer.writerow(["time", "event", "device", "host", "group", "critical", "detail"])
                writer.writerow([fmt_ts(ev["ts"]), ev["kind"], ev["name"], ev["host"],
                                 ev["group"], "yes" if ev["critical"] else "", ev["detail"]])
        except OSError:
            pass

    # ---------- checking ----------
    @staticmethod
    def check_device(dev, timeout_ms, cache=None):
        """Run one check. Always returns a dict with 'latency' (None = no answer)."""
        check = dev["check"]
        if check == "tcp":
            return {"latency": tcp_once(dev["host"], dev["port"], timeout_ms)}
        if check == "pjlink":
            return pjlink_check(dev["host"], dev.get("port") or PJLINK_PORT, dev.get("password", ""),
                                timeout_ms, cache if cache is not None else {})
        if check == "command":
            return command_check(dev["host"], dev.get("port"), dev.get("command", ""), dev.get("expect", ""), timeout_ms)
        if check == "http":
            return http_check(dev["host"], dev.get("port"), dev.get("path") or "/", dev.get("expect", ""), timeout_ms)
        return {"latency": ping_once(dev["host"], timeout_ms)}

    def run_round(self):
        with self.lock:
            now = now_ts()
            if self.maint:
                self._maint_tick()
            targets = []
            for d in self.devices:
                if not d.get("enabled", True):
                    continue
                rt = self.runtime.setdefault(d["id"], DeviceRuntime())
                if d["check"] in SIGNAL_CHECKS and rt.last_check and now - rt.last_check < SIGNAL_MIN_GAP:
                    continue  # don't hammer control ports
                targets.append((dict(d), rt.cache))
            timeout_ms = self.settings["timeout_ms"]
        if not targets:
            return
        futures = [(d, self.pool.submit(self.check_device, d, timeout_ms, cache)) for d, cache in targets]
        results = []
        for dev, fut in futures:
            try:
                results.append((dev, fut.result()))
            except Exception:  # never let one bad check kill the loop
                results.append((dev, {"latency": None}))
        with self.lock:
            self._net_guard(results)
            for dev, result in results:
                self._apply_result(dev, result)
            if self.expect_changed:
                self.expect_changed = False
                self.save()

    NET_MIN = 4               # devices (not this computer) that must all fail together

    def _net_guard(self, results):
        """Every device stops answering in the same round: that's Show Monitor's own network (cable, Wi-Fi, main switch),
        not N separate faults. One NO DEVICE ANSWERS event instead of N alerts (call with the lock held)."""
        local = set(local_ipv4_addresses())
        loop_ok = os.environ.get("SHOWMON_NET_GUARD_LOOPBACK") == "1"      # tests: fakes on 127.0.0.x count as network devices
        remote = [r for d, r in results if (loop_ok and d["host"] != "127.0.0.1" or not d["host"].startswith("127."))
                  and d["host"].lower() != "localhost" and d["host"] not in local]
        t = now_ts()
        if any((r or {}).get("latency") is not None for r in remote):
            self.net_last_ok = t
            if self.net_lost:
                announced = self.net_lost.get("announced")
                since = self.net_lost["since"]
                self.net_lost = None
                if announced:
                    self.net_quiet_until = t + max(8, 3 * self.settings["interval"])      # the "back online" wave that follows is part of it
                    self.add_event("UP", None, "Network back: devices answer again (no answer for %s)" % fmt_duration(t - since))
            return
        if len(remote) < self.NET_MIN:
            return
        if self.net_lost is None:
            self.net_lost = {"since": t, "rounds": 0, "announced": False}
        self.net_lost["rounds"] += 1
        if not self.net_lost["announced"] and self.net_lost["rounds"] >= self.settings["fail_threshold"]:
            self.net_lost["announced"] = True
            no_ip = not [ip for ip in local if not ip.startswith(("127.", "169.254."))]
            self.add_event("DOWN", None, ("NO DEVICE ANSWERS: this computer has no network connection (cable / Wi-Fi?)" if no_ip else
                                          "NO DEVICE ANSWERS: none of the %d devices answers - Show Monitor's own network is probably down "
                                          "(its cable / Wi-Fi, or the main switch)" % len(remote)))


    def _apply_signal(self, dev, rt, result, t, threshold):
        ok = result.get("signal_ok")
        text = result.get("signal_text") or ""
        info = result.get("info") or {}
        old = rt.info or {}
        if rt.info is not None and dev["check"] == "pjlink":
            if info.get("power") and old.get("power") and info["power"] != old["power"]:
                self.add_event("INFO", dev, "power: %s -> %s" % (old["power"], info["power"]))
            commanded = rt.cache.get("cmd_input") or (None, 0)
            if info.get("power") == "On" and old.get("input_label") and info.get("input_label") \
                    and info["input_label"] != old["input_label"] \
                    and not (commanded[0] == info.get("input") and time.time() - commanded[1] < 20):
                self.add_event("INFO", dev, "input changed: %s -> %s" % (old["input_label"], info["input_label"]))
            new_errors = set(info.get("errors") or []) - set(old.get("errors") or [])
            if new_errors:
                self.add_event("INFO", dev, "projector reports: " + ", ".join(sorted(new_errors)))
        if dev["check"] == "pjlink" and info.get("power") in ("Standby", "Cooling down"):
            rt.pj_off_seen = True
        elif dev["check"] == "pjlink" and info.get("power") in ("On", "Warming up") \
                and not (rt.power_off_at and t - rt.power_off_at < POWER_OFF_GRACE):
            # Marked "switched off on purpose", but the projector itself says it's on. Believe the projector, so it's
            # watched again instead of sitting grey "OFF" while it runs (Osaka, 14 Oct 2026: switched off in Show
            # Monitor on an off day, the museum's own timer switched them on the next day).
            why = None
            if dev.get("power_expect") == "off":
                if rt.pj_off_seen:            # it was off (or Show Monitor just started) and came on: timer, remote...
                    why = "switched on outside Show Monitor (projector says %s)" % info["power"].lower()
                elif rt.power_off_at:         # Show Monitor switched it off, it said OK, but it never went off
                    why = "still on %s after Show Monitor switched it off" % fmt_duration(t - rt.power_off_at)
            if why:
                dev["power_expect"] = "on"
                self.expect_changed = True    # run_round saves once after all the results
                self.add_event("INFO", dev, why + " - watching it again")
            rt.pj_off_seen = False
            rt.power_off_at = None
        rt.info = info
        rt.signal_text = text
        if ok is False:
            rt.sig_bad += 1
            if rt.sig_state != "bad" and rt.sig_bad >= SIGNAL_THRESHOLD:
                rt.sig_state, rt.sig_since, rt.sig_acked = "bad", t, False
                where = info.get("input_label")
                self.add_event("NOSIG", dev, (text or "check failed") + ((" on " + where) if where else ""))
        else:
            new_state = "ok" if ok else "na"
            if rt.sig_state == "bad":
                if ok:
                    self.add_event("SIGOK", dev, "signal back: %s (after %s)" % (text, fmt_duration(t - (rt.sig_since or t))))
                else:
                    self.add_event("INFO", dev, "signal check paused: %s" % (text or "n/a"))
            if new_state != rt.sig_state:
                rt.sig_since = t
            rt.sig_state, rt.sig_bad = new_state, 0

    def _apply_result(self, dev_snapshot, result):
        if not isinstance(result, dict):
            result = {"latency": result}
        latency = result.get("latency")
        dev = self._find(dev_snapshot["id"])
        if dev is None or dev["host"] != dev_snapshot["host"] or dev["check"] != dev_snapshot["check"] \
                or dev.get("port") != dev_snapshot.get("port") or not dev.get("enabled", True):
            return  # device was edited / removed / paused while the check ran
        rt = self.runtime.setdefault(dev["id"], DeviceRuntime())
        t = now_ts()
        rt.last_check = t
        rt.checks += 1
        rt.history.append(None if latency is None else round(latency, 2))
        threshold = self.settings["fail_threshold"]

        if latency is not None:
            rt.ok += 1
            rt.latency = round(latency, 2)
            rt.last_seen = t
            rt.fails = 0
            if rt.status != "up":
                if rt.status == "down" and rt.down_logged:
                    outage = t - (rt.down_since or rt.since)
                    self.add_event("UP", dev, "back online after %s" % fmt_duration(outage))
                elif rt.status == "down" or (rt.status == "unknown" and rt.checks > 1):
                    self.add_event("UP", dev, "online")
                rt.down_logged = False
                rt.status = "up"
                rt.since = t
                rt.acked = False
                rt.down_since = None
        else:
            rt.latency = None
            rt.fails += 1
            quiet = dev.get("power_expect") == "off" or bool(rt.power_grace_until and t < rt.power_grace_until)
            if rt.status != "down" and rt.fails >= threshold:
                rt.status = "down"
                rt.since = t
                rt.down_since = t
                rt.acked = False
                rt.down_logged = not quiet
                if not quiet:
                    self.add_event("DOWN", dev, ("no response (%d checks)" % rt.fails) if rt.last_seen else
                                   "not answering since Show Monitor started (%d checks)" % rt.fails)
            elif rt.status == "down" and not rt.down_logged and not quiet:
                # it was switched off / starting, but now it should be on and still isn't
                rt.since = rt.down_since = t
                rt.acked = False
                rt.down_logged = True
                self.add_event("DOWN", dev, "no response (should be on)")
        if latency is not None and "signal_ok" in result:
            self._apply_signal(dev, rt, result, t, threshold)

    def loop(self):
        while not self.stop_flag.is_set():
            started = time.time()
            try:
                self.run_round()
            except Exception as exc:  # keep running no matter what
                print("! check round error:", exc)
            self.round_done = time.time()
            wait = max(0.05, self.settings["interval"] - (time.time() - started))
            self.wake.wait(wait)
            self.wake.clear()

    # ---------- device CRUD ----------
    def _find(self, dev_id):
        for d in self.devices:
            if d["id"] == dev_id:
                return d
        return None

    def add_device(self, data):
        with self.lock:
            dev = clean_device(data)
            while self._find(dev["id"]):
                dev["id"] = uuid.uuid4().hex[:10]
            self.devices.append(dev)
            self.runtime[dev["id"]] = DeviceRuntime()
            self.save()
            self.add_event("INFO", dev, "device added")
        self.wake.set()
        return dev

    def update_device(self, dev_id, data):
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            keys = ("host", "check", "port", "enabled", "command", "expect", "path", "password")
            before = tuple(dev.get(k) for k in keys)
            updated = clean_device(data, existing=dev)
            dev.clear()
            dev.update(updated)
            after = tuple(dev.get(k) for k in keys)
            if before != after:
                self.runtime[dev_id] = DeviceRuntime()
            self.save()
        self.wake.set()
        return dev

    def delete_device(self, dev_id):
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            self.devices.remove(dev)
            self.runtime.pop(dev_id, None)
            self.save()
            self.add_event("INFO", dev, "device removed")

    @staticmethod
    def _target_key(d):
        check = d["check"]
        return (d["host"].lower(), check,
                d.get("port") if check != "ping" else None,
                d.get("command", "") if check == "command" else "",
                d.get("path", "") if check == "http" else "")

    def _same_target(self, a, b):
        return self._target_key(a) == self._target_key(b)

    def add_devices(self, items):
        """Add many devices at once. All-or-nothing: if any row is invalid nothing is
        added and the errors come back per row, so the user can fix and resend."""
        if not isinstance(items, list) or not items:
            raise ValidationError("Nothing to add.")
        if len(items) > MAX_BULK:
            raise ValidationError("Too many rows at once (max %d)." % MAX_BULK)
        with self.lock:
            cleaned, errors = [], []
            for idx, raw in enumerate(items):
                if not isinstance(raw, dict):
                    errors.append({"index": idx, "error": "Invalid row."})
                    continue
                try:
                    dev = clean_device(raw)
                except ValidationError as exc:
                    errors.append({"index": idx, "error": str(exc)})
                    continue
                dup = next((d for d in self.devices if self._same_target(d, dev)), None)
                if dup:
                    errors.append({"index": idx, "error": "Already monitored as \"%s\"." % dup["name"]})
                    continue
                dup = next((c for c in cleaned if self._same_target(c, dev)), None)
                if dup:
                    errors.append({"index": idx, "error": "Same IP/check as another row (%s)." % dup["name"]})
                    continue
                cleaned.append(dev)
            if errors:
                return [], errors
            for dev in cleaned:
                while self._find(dev["id"]) or any(c is not dev and c["id"] == dev["id"] for c in cleaned):
                    dev["id"] = uuid.uuid4().hex[:10]
                self.devices.append(dev)
                self.runtime[dev["id"]] = DeviceRuntime()
            self.save()
            self.add_event("INFO", {"name": "%d devices" % len(cleaned), "host": "", "group": ""}, "added in one go")
        self.wake.set()
        return cleaned, []

    def bulk_update(self, ids, changes):
        allowed = {k: changes[k] for k in ("group", "enabled", "critical") if k in changes}
        if not allowed:
            raise ValidationError("Nothing to change.")
        ids = set(str(i) for i in ids)
        with self.lock:
            count = 0
            for dev in self.devices:
                if dev["id"] not in ids:
                    continue
                before = dev.get("enabled", True)
                updated = clean_device(allowed, existing=dev)
                dev.clear()
                dev.update(updated)
                if dev.get("enabled", True) != before:
                    self.runtime[dev["id"]] = DeviceRuntime()
                count += 1
            if count:
                self.save()
        self.wake.set()
        return count

    def bulk_delete(self, ids):
        ids = set(str(i) for i in ids)
        with self.lock:
            keep = [d for d in self.devices if d["id"] not in ids]
            removed = len(self.devices) - len(keep)
            if removed:
                self.devices = keep
                for i in ids:
                    self.runtime.pop(i, None)
                self.save()
                self.add_event("INFO", {"name": "%d devices" % removed, "host": "", "group": ""}, "removed")
        return removed

    def reorder(self, ids):
        with self.lock:
            lookup = {d["id"]: d for d in self.devices}
            ordered = [lookup.pop(i) for i in ids if i in lookup]
            ordered.extend(lookup.values())
            self.devices = ordered
            self.save()

    # ---------- maintenance / rehearsal: no alarms or alerts for chosen devices until a time ----------
    def in_maint(self, dev_id, t=None):
        m = self.maint.get(dev_id)
        return bool(m and m["until"] > (t or now_ts()))

    def _maint_names(self, devs):
        """'Projection (all 6), Media 1' - whole groups by their name, the rest one by one."""
        ids = set(d["id"] for d in devs)
        parts, done = [], set()
        for d in devs:
            g = d.get("group") or ""
            if g in done:
                continue
            members = [x for x in self.devices if (x.get("group") or "") == g]
            if len(members) > 1 and all(x["id"] in ids for x in members):
                parts.append("%s (all %d)" % (g or "Other", len(members)))
                done.add(g)
        parts += [d["name"] for d in devs if (d.get("group") or "") not in done]
        text = ", ".join(parts)
        return text if len(text) <= 300 else text[:297] + "..."

    def start_maint(self, ids, minutes=None, until=None, note=""):
        with self.lock:
            want = set(str(i) for i in (ids or []))
            devs = [d for d in self.devices if d["id"] in want]
            if not devs:
                raise ValidationError("Pick the devices or groups for maintenance.")
            t = now_ts()
            if until:
                m = re.fullmatch(r"\s*(\d{1,2})[:.](\d{2})\s*", str(until))
                if not m or int(m.group(1)) > 23 or int(m.group(2)) > 59:
                    raise ValidationError("Write the end time like 15:00.")
                end = datetime.now().replace(hour=int(m.group(1)), minute=int(m.group(2)), second=0, microsecond=0)
                if end.timestamp() <= t + 30:
                    end += timedelta(days=1)          # 08:00 when it's already 14:00 = tomorrow morning
                end_ts = end.timestamp()
            else:
                try:
                    minutes = int(minutes)
                except (TypeError, ValueError):
                    raise ValidationError("How long should maintenance last?")
                if not 1 <= minutes <= 24 * 60:
                    raise ValidationError("Maintenance can last 1 minute to 24 hours.")
                end_ts = t + minutes * 60
            if end_ts - t > 24 * 3600 + 60:
                raise ValidationError("Maintenance can last 24 hours at most.")
            note = re.sub(r"\s+", " ", str(note or "")).strip()[:80]
            for d in devs:
                self.maint[d["id"]] = {"until": end_ts, "note": note}
            self.save()
            self.add_event("INFO", None, "Maintenance until %s%s: %s - no alarms or alerts for them" % (
                datetime.fromtimestamp(end_ts).strftime("%H:%M"), (" (" + note + ")") if note else "", self._maint_names(devs)))
        return {"until": end_ts, "count": len(devs)}

    def end_maint(self, ids=None):
        with self.lock:
            keys = [k for k in self.maint if ids is None or not ids or k in set(ids)]
            n = self._finish_maint(keys, "ended")
            self.save()
        return n

    def _finish_maint(self, keys, why):
        """Maintenance over: anything still offline / without signal alarms and alerts from now on (call with the lock held)."""
        devs = [d for d in self.devices if d["id"] in set(keys)]
        for k in keys:
            self.maint.pop(k, None)
        if not devs:
            return 0
        self.add_event("INFO", None, "Maintenance %s: %s" % (why, self._maint_names(devs)))
        for d in devs:
            rt = self.runtime.get(d["id"])
            if not rt or not d.get("enabled", True) or d.get("power_expect") == "off":
                continue
            if rt.status == "down":
                rt.acked, rt.down_logged = False, True
                self.add_event("DOWN", d, "still offline after maintenance")
            elif rt.sig_state == "bad":
                rt.sig_acked = False
                self.add_event("NOSIG", d, "still no signal after maintenance: %s" % (rt.signal_text or "check failed"))
        return len(devs)

    def _maint_tick(self):
        t = now_ts()
        known = set(d["id"] for d in self.devices)
        for k in [k for k in self.maint if k not in known]:     # removed, or another show opened
            self.maint.pop(k, None)
        done = [k for k, v in self.maint.items() if v["until"] <= t]
        if done:
            self._finish_maint(done, "time up")
            self.save()

    def ack(self, dev_id=None):
        with self.lock:
            for d in self.devices:
                if dev_id is None or d["id"] == dev_id:
                    rt = self.runtime.get(d["id"])
                    if rt and rt.status == "down":
                        rt.acked = True
                    if rt and rt.sig_state == "bad":
                        rt.sig_acked = True
                    if rt and rt.aud_state == "silent":
                        rt.aud_acked = True

    def test_check(self, data):
        """Run a check once with the given (unsaved) settings - for the Test button."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("password") and not data.get("clear_password"):
                dev["password"] = existing.get("password", "")
            timeout_ms = max(self.settings["timeout_ms"], 2000)
        result = self.check_device(dev, timeout_ms, {})
        out = {"reachable": result.get("latency") is not None, "latency": result.get("latency")}
        for key in ("signal_ok", "signal_text", "info", "raw"):
            if key in result:
                out[key] = result[key]
        return out

    def test_camera(self, data):
        """Grab one picture with the given (unsaved) camera settings - for the Test camera button."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("cam_password") and not data.get("clear_cam_password"):
                dev["cam_password"] = existing.get("cam_password", "")
        if dev["cam_mode"] == "none":
            raise ValidationError("Pick a camera source first.")
        started = time.time()
        live, probes = [], []
        if dev["cam_mode"] == "ffmpeg" and ffmpeg_available():
            for q in (("hd", "sd") if dev.get("cam_url_sd") else ("hd",)):
                t = threading.Thread(target=lambda q=q: live.append(live_probe(dev, q)), daemon=True)
                t.start()
                probes.append(t)
        ok, error, jpg = camera_grab(dev)
        for t in probes:
            t.join(20)
        live.sort(key=lambda x: x["q"])
        where = redact(camera_url(dev)) if dev["cam_mode"] != "ndi" else \
            ("NDI source: " + dev["cam_url"] if dev["cam_url"] else "NDI source at " + dev["host"])
        if not ok:
            return {"ok": False, "error": error, "url": where, "live": live}
        where = error or where   # on success camera_grab returns which source it actually used
        size = jpeg_size(jpg)
        return {"ok": True, "image": "data:image/jpeg;base64," + base64.b64encode(jpg).decode("ascii"),
                "size": "%dx%d" % size if size else "", "kb": round(len(jpg) / 1024.0), "ms": int((time.time() - started) * 1000),
                "url": where, "live": live}

    def test_matrix(self, data):
        """'Test matrix' button: read the routing with the given (unsaved) settings."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("matrix_password") and not data.get("clear_matrix_password"):
                dev["matrix_password"] = existing.get("matrix_password", "")
        if dev.get("matrix", "none") == "none":
            return {"ok": False, "message": "Pick the matrix model first."}
        return matrix_test(dev)

    def test_snmp(self, data):
        """'Test SNMP' button: read the switch with the given (unsaved) settings."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("snmp_community") and not data.get("clear_snmp_community"):
                dev["snmp_community"] = existing.get("snmp_community", "")
        return snmp_test(dev)

    def test_ptz(self, data):
        """'Test PTZ' button: talk to the camera with the given (unsaved) settings."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("cam_password") and not data.get("clear_cam_password"):
                dev["cam_password"] = existing.get("cam_password", "")
        return ptz_test(dev)

    def update_settings(self, data):
        with self.lock:
            if "show_name" in data:
                self.show_name = (str(data["show_name"]).strip() or APP_NAME)[:80]
            for key, default in DEFAULT_SETTINGS.items():
                if key in data:
                    try:
                        self.settings[key] = type(default)(data[key])
                    except (TypeError, ValueError):
                        raise ValidationError("Invalid value for %s." % key)
            self._clamp_settings()
            self.save()
        self.wake.set()

    # ---------- CSV ----------
    CSV_FIELDS = ["name", "host", "group", "check", "port", "notes", "critical", "enabled",
                  "command", "expect", "path", "signal_alarm",
                  "mac", "power_method", "power_on", "power_off", "power_port",
                  "cam_mode", "cam_url", "cam_user", "cam_fps",
                  "ptz_proto", "ptz_port", "ptz_presets",
                  "audio_src", "audio_host", "audio_port", "audio_points", "audio_silence_db", "audio_silence_s", "audio_loud_db",
                  "audio_hours", "stats", "stats_port", "watch_procs", "watch_displays", "snmp", "snmp_port",
                  "matrix", "matrix_port", "matrix_inputs", "matrix_outputs", "matrix_route_cmd",
                  "cam_url_sd"]   # passwords / communities never exported

    def export_devices_csv(self):
        buf = io.StringIO()
        writer = csv.writer(buf)
        writer.writerow(self.CSV_FIELDS)
        with self.lock:
            for d in self.devices:
                writer.writerow([
                    d["name"], d["host"], d["group"], d["check"], d.get("port") or "",
                    d.get("notes", ""), "yes" if d.get("critical") else "",
                    "yes" if d.get("enabled", True) else "no",
                    d.get("command", ""), d.get("expect", ""), d.get("path", ""),
                    "yes" if d.get("signal_alarm", True) else "no",
                    d.get("mac", ""), d.get("power_method", "none"), d.get("power_on", ""), d.get("power_off", ""),
                    d.get("power_port") or "",
                    d.get("cam_mode", "none"), d.get("cam_url", ""), d.get("cam_user", ""), d.get("cam_fps", 5),
                    d.get("ptz_proto", "none"), d.get("ptz_port") or "",
                    "; ".join(("%d %s" % (p["num"], p["label"])).strip() for p in d.get("ptz_presets") or []),
                    d.get("audio_src", "none"), d.get("audio_host", ""), d.get("audio_port") or "",
                    "; ".join(("%s %s" % (p["key"], p["label"])).strip() for p in d.get("audio_points") or []),
                    d.get("audio_silence_db", -60), d.get("audio_silence_s", 10),
                    "" if d.get("audio_loud_db") is None else d.get("audio_loud_db"), d.get("audio_hours", ""),
                    d.get("stats", "auto"), d.get("stats_port") or "",
                    "; ".join(d.get("watch_procs") or []), d.get("watch_displays") or "",
                    d.get("snmp", "off"), d.get("snmp_port") or "",
                    d.get("matrix", "none"), d.get("matrix_port") or "", d.get("matrix_inputs") or "", d.get("matrix_outputs") or "",
                    d.get("matrix_route_cmd", ""), d.get("cam_url_sd", ""),
                ])
        return buf.getvalue()

    def import_devices_csv(self, text):
        reader = csv.DictReader(io.StringIO(text.lstrip("﻿")))
        if not reader.fieldnames or "name" not in [f.strip().lower() for f in reader.fieldnames]:
            raise ValidationError("CSV needs a header row with at least: name, host")
        added, errors = 0, []

        def truthy(v, default):
            v = str(v or "").strip().lower()
            if not v:
                return default
            return v in ("1", "yes", "y", "true", "x", "on")

        for lineno, row in enumerate(reader, start=2):
            row = {(k or "").strip().lower(): (v or "").strip() for k, v in row.items()}
            if not row.get("name") and not row.get("host"):
                continue
            data = {
                "name": row.get("name"),
                "host": row.get("host") or row.get("ip"),
                "group": row.get("group"),
                "check": (row.get("check") or "ping").lower(),
                "port": row.get("port") or None,
                "notes": row.get("notes"),
                "critical": truthy(row.get("critical"), False),
                "enabled": truthy(row.get("enabled"), True),
                "command": row.get("command") or "",
                "expect": row.get("expect") or "",
                "path": row.get("path") or "",
                "signal_alarm": truthy(row.get("signal_alarm"), True),
                "password": row.get("password") or "",
                "mac": row.get("mac") or "",
                "power_method": row.get("power_method") or "",
                "power_on": row.get("power_on") or "",
                "power_off": row.get("power_off") or "",
                "power_port": row.get("power_port") or None,
                "cam_mode": (row.get("cam_mode") or "none").lower(),
                "cam_url": row.get("cam_url") or "",
                "cam_url_sd": row.get("cam_url_sd") or "",
                "cam_user": row.get("cam_user") or "",
                "cam_password": row.get("cam_password") or "",
                "cam_fps": row.get("cam_fps") or 5,
                "ptz_proto": (row.get("ptz_proto") or "none").lower(),
                "ptz_port": row.get("ptz_port") or None,
                "ptz_presets": row.get("ptz_presets") or "",
                "audio_src": (row.get("audio_src") or "none").lower(),
                "audio_host": row.get("audio_host") or "",
                "audio_port": row.get("audio_port") or None,
                "audio_points": row.get("audio_points") or "",
                "audio_silence_db": row.get("audio_silence_db") or -60,
                "audio_silence_s": row.get("audio_silence_s") or 10,
                "audio_loud_db": row.get("audio_loud_db") if "audio_loud_db" in row else -3,
                "audio_hours": row.get("audio_hours") or "",
                "stats": row.get("stats") or "auto",
                "stats_port": row.get("stats_port") or None,
                "watch_procs": row.get("watch_procs") or "",
                "watch_displays": row.get("watch_displays") or 0,
                "snmp": row.get("snmp") or "off",
                "snmp_port": row.get("snmp_port") or None,
                "matrix": row.get("matrix") or "none",
                "matrix_port": row.get("matrix_port") or None,
                "matrix_inputs": row.get("matrix_inputs") or None,
                "matrix_outputs": row.get("matrix_outputs") or None,
                "matrix_route_cmd": row.get("matrix_route_cmd") or "",
                "matrix_password": row.get("matrix_password") or "",
            }
            try:
                self.add_device(data)
                added += 1
            except ValidationError as exc:
                errors.append("Line %d: %s" % (lineno, exc))
        return added, errors

    def export_events_csv(self):
        buf = io.StringIO()
        writer = csv.writer(buf)
        writer.writerow(["time", "event", "device", "host", "group", "critical", "detail"])
        with self.lock:
            for ev in self.events:
                writer.writerow([fmt_ts(ev["ts"]), ev["kind"], ev["name"], ev["host"],
                                 ev["group"], "yes" if ev["critical"] else "", ev["detail"]])
        return buf.getvalue()

    # ---------- snapshot for the UI ----------
    def snapshot(self):
        with self.lock:
            t = now_ts()
            devices = []
            summary = {"total": 0, "up": 0, "down": 0, "nosignal": 0, "warn": 0, "unknown": 0, "paused": 0, "alarm": 0,
                       "signal_devices": 0, "standby": 0, "off": 0, "starting": 0, "warming": 0, "maint": 0}
            warn_ms = self.settings["warn_latency_ms"]
            for d in self.devices:
                rt = self.runtime.get(d["id"]) or DeviceRuntime()
                hist = list(rt.history)
                fails_in_hist = sum(1 for h in hist if h is None)
                loss = round(100.0 * fails_in_hist / len(hist), 1) if hist else None
                info = rt.info or {}
                has_audio = (d.get("audio_src") or "none") != "none"
                aud = rt.aud_state if has_audio and d.get("enabled", True) else "na"
                watch_bad = rt.watch_state == "bad" and bool(rt.stats_at and time.time() - rt.stats_at < 40) and \
                    d.get("stats", "auto") != "off" and bool(d.get("watch_procs") or d.get("watch_displays"))
                if d["check"] in SIGNAL_CHECKS or has_audio:
                    summary["signal_devices"] += 1
                expect_off = d.get("power_expect") == "off"
                in_grace = bool(rt.power_grace_until and t < rt.power_grace_until)
                pj_power = info.get("power") if d["check"] == "pjlink" else None
                if not d.get("enabled", True):
                    state = "paused"
                elif rt.status == "down" or (rt.status == "unknown" and (expect_off or in_grace)):
                    if expect_off:
                        state = "off"
                    elif in_grace:
                        state = "starting"
                    else:
                        state = "down" if rt.status == "down" else "unknown"
                elif rt.status == "up" and pj_power == "Standby":
                    state = "standby"          # on the network, but powered down
                elif rt.status == "up" and pj_power in ("Warming up", "Cooling down"):
                    state = "warming"
                elif rt.status == "up" and expect_off:
                    state = "standby"          # marked off, but still answers on the network
                elif rt.status == "up" and (rt.sig_state == "bad" or aud == "silent" or watch_bad):
                    state = "nosignal"
                elif rt.status == "up" and (rt.fails > 0 or (rt.latency is not None and rt.latency > warn_ms)
                                            or info.get("errors") or info.get("error") or aud == "loud"
                                            or (aud == "na" and has_audio and rt.aud_text)
                                            or (rt.stats_warn and rt.stats_at and time.time() - rt.stats_at < 60)
                                            or (rt.matrix_warn and d.get("matrix", "none") != "none")):
                    state = "warn"
                elif rt.status == "up":
                    state = "up"
                else:
                    state = "unknown"
                in_maint = self.in_maint(d["id"], t)
                if in_maint and state in ("down", "nosignal", "warn", "unknown"):
                    state = "maint"            # being worked on: shown, but no alarm
                summary["total"] += 1
                summary[state] += 1
                alarm = (state == "down" and not rt.acked) or \
                        (state == "nosignal" and rt.sig_state == "bad" and d.get("signal_alarm", True) and not rt.sig_acked)
                if alarm:
                    summary["alarm"] += 1
                item = dict(d)
                item["has_password"] = bool(item.pop("password", ""))   # never send passwords to browsers
                item["has_shutdown_password"] = bool(item.pop("shutdown_password", ""))
                item["has_cam_password"] = bool(item.pop("cam_password", ""))
                item["has_snmp_community"] = bool(item.pop("snmp_community", ""))
                item["has_matrix_password"] = bool(item.pop("matrix_password", ""))
                item.update({
                    "state": state,
                    "latency": rt.latency,
                    "history": hist,
                    "loss": loss,
                    "fails": rt.fails,
                    "since": rt.since,
                    "last_seen": rt.last_seen,
                    "last_check": rt.last_check,
                    "maint": dict(self.maint[d["id"]]) if in_maint else None,
                    "uptime": round(100.0 * rt.ok / rt.checks, 1) if rt.checks else None,
                    "checks": rt.checks,
                    "acked": rt.acked if state != "nosignal" else (rt.sig_acked if rt.sig_state == "bad" else False),
                    "alarm": alarm,
                    "signal": {"state": rt.sig_state, "text": rt.signal_text, "since": rt.sig_since,
                               "info": info} if d["check"] in SIGNAL_CHECKS else None,
                    "audio": {"state": aud, "text": rt.aud_text, "since": rt.aud_since, "points": rt.aud_points,
                              "live": rt.aud_live, "armed": rt.aud_armed, "model": rt.aud_model} if has_audio else None,
                    "stats": dict(rt.stats, age=round(time.time() - rt.stats_at), warn=rt.stats_warn, procs=None)
                    if rt.stats and d.get("stats", "auto") != "off" else None,
                    "watch": {"state": "bad" if watch_bad else rt.watch_state, "text": rt.watch_text, "items": rt.watch_items,
                              "since": rt.watch_since} if (d.get("watch_procs") or d.get("watch_displays")) else None,
                })
                devices.append(item)
            return {
                "app": APP_NAME,
                "version": APP_VERSION,
                "show_name": self.show_name,
                "settings": dict(self.settings),
                "server_time": t,
                "started": self.started,
                "devices": devices,
                "summary": summary,
                "events": list(self.events)[-300:],
                "groups": [dict(g) for g in self.groups],
                "net_lost": {"since": self.net_lost["since"]} if self.net_lost and self.net_lost.get("announced") else None,
            }


# --------------------------------------------------------------------------- #
#  Video matrix: read the routing (who is on which output), switch it, presets
# --------------------------------------------------------------------------- #

MATRIX_MODELS = {
    "videohub": ("Blackmagic Videohub", 9990),
    "extron": ("Extron (SIS)", 23),
    "kramer": ("Kramer (Protocol 3000)", 5000),
    "lightware": ("Lightware (LW3)", 6107),
    "kumo": ("AJA KUMO", 80),
    "custom": ("Other (route command only)", 23),
}
MATRIX_MAX = 288
MX_SILENT = "The matrix took the connection but didn't answer (busy, or another program is connected?)"


class MatrixError(Exception):
    pass


class _MxSock(object):
    """Small text connection: send, and read until a condition or until it goes quiet."""

    def __init__(self, host, port, timeout=3.0):
        try:
            self.s = socket.create_connection((host, int(port)), timeout=timeout)
        except (OSError, ValueError):
            raise MatrixError("No answer from the matrix on port %s (is the IP / port right, is it on the network?)" % port)
        self.buf = ""

    def send(self, text):
        try:
            self.s.sendall(text.encode("latin-1", "replace"))
        except OSError as exc:
            raise MatrixError("The matrix closed the connection (%s)" % exc)

    def read(self, done=None, timeout=3.0, quiet=0.5):
        """Read until done(buf) is true, or nothing new arrived for `quiet` s after something did, or `timeout`."""
        end, got_at = time.time() + timeout, None
        while time.time() < end:
            if done and done(self.buf):
                break
            if got_at and not done and time.time() - got_at > quiet:
                break
            self.s.settimeout(0.15)
            try:
                chunk = self.s.recv(65536)
            except socket.timeout:
                continue
            except OSError:
                break
            if not chunk:
                break
            self.buf += chunk.decode("utf-8", "replace").replace("\r\n", "\n")
            got_at = time.time()
        out, self.buf = self.buf, ""
        return out

    def close(self):
        try:
            self.s.close()
        except OSError:
            pass


def _mx_port(dev):
    return dev.get("matrix_port") or MATRIX_MODELS.get(dev.get("matrix"), ("", 23))[1]


def _mx_size(dev, default=8):
    return int(dev.get("matrix_inputs") or default), int(dev.get("matrix_outputs") or default)


def _videohub_parse(text):
    r = {"in_names": {}, "out_names": {}, "routes": {}}
    for block in text.split("\n\n"):
        lines = [l for l in block.strip("\n").split("\n") if l.strip()]
        if not lines:
            continue
        head, body = lines[0].strip(), lines[1:]
        if head == "VIDEOHUB DEVICE:":
            for l in body:
                k, _, v = l.partition(":")
                if k.strip() == "Video inputs" and v.strip().isdigit():
                    r["inputs"] = int(v)
                elif k.strip() == "Video outputs" and v.strip().isdigit():
                    r["outputs"] = int(v)
                elif k.strip() == "Model name":
                    r["model"] = v.strip()
        elif head in ("INPUT LABELS:", "OUTPUT LABELS:", "VIDEO OUTPUT ROUTING:"):
            for l in body:
                a, _, b = l.strip().partition(" ")
                if not a.isdigit():
                    continue
                if head == "VIDEO OUTPUT ROUTING:":
                    if b.strip().isdigit():
                        r["routes"][int(a) + 1] = int(b) + 1
                else:
                    r["in_names" if head.startswith("INPUT") else "out_names"][int(a) + 1] = b.strip()
    return r


def _vh_dump_done(buf):
    """The status dump is complete: protocol 2.x ends it with "END PRELUDE:", older ones after the routing block."""
    if re.search(r"(^|\n)END PRELUDE:\s*\n", buf):
        return True
    i = buf.find("VIDEO OUTPUT ROUTING:")
    return i >= 0 and buf.find("\n\n", i) >= 0 and "END PRELUDE" not in buf[:i] and "Version: 2." not in buf[:i]


def _vh_check(text):
    """Plain errors for what a Videohub (or Blackmagic's Videohub software) can say instead of its routing."""
    if not text.strip():
        raise MatrixError(MX_SILENT)
    if "VIDEOHUB DEVICE:" in text and re.search(r"Device present:\s*false", text):
        raise MatrixError("Blackmagic's Videohub software answers, but no Videohub is connected to it (Device present: false).")
    if re.search(r"Device present:\s*needs_update", text):
        raise MatrixError("The Videohub needs a firmware update (Blackmagic Videohub Setup) before it can be controlled.")
    if "VIDEO OUTPUT ROUTING:" not in text:
        raise MatrixError("That doesn't answer like a Blackmagic Videohub (port 9990).")


def _extron_login(c, dev):
    """Read the Extron's hello; if it asks for a password, send the one saved on the device (SIS: "Password:" → "Login ...")."""
    banner = c.read(timeout=1.0, quiet=0.3)
    if not re.search(r"password", banner, re.I):
        return
    pw = dev.get("matrix_password") or ""
    if not pw:
        raise MatrixError("The Extron asks for a password: enter it in the device settings (Video matrix → Password).")
    c.send(pw + "\r")
    reply = c.read(lambda b: re.search(r"Login\s+\w+\s*\n|password|E\d\d", b, re.I), timeout=3)
    if re.search(r"Login", reply, re.I):
        return
    if re.search(r"password|E\d\d", reply, re.I):
        raise MatrixError("The Extron didn't accept the password (check it in the device settings).")
    raise MatrixError("The Extron didn't answer after the password (%s)" % (reply.strip()[:60] or "no answer"))


def _kumo_get(dev, param):
    url = "http://%s:%s/config?action=get&configid=0&paramid=%s" % (dev["host"], _mx_port(dev), param)
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=3) as resp:
            return str(json.loads(resp.read().decode("utf-8", "replace") or "{}").get("value", ""))
    except (OSError, ValueError) as exc:
        raise MatrixError("The KUMO didn't answer (%s)" % getattr(exc, "reason", exc))


def matrix_read(dev, names=True):
    """{inputs, outputs, routes {out: in}, in_names, out_names, model} straight from the matrix (numbers start at 1)."""
    kind = dev.get("matrix")
    host, port = dev["host"], _mx_port(dev)
    if kind == "custom":
        n_in, n_out = _mx_size(dev)
        return {"inputs": n_in, "outputs": n_out, "routes": {}, "in_names": {}, "out_names": {}, "blind": True}
    if kind == "kumo":
        n_in = int(_kumo_get(dev, "eParamID_NumberOfSources") or 0) or _mx_size(dev, 16)[0]
        n_out = int(_kumo_get(dev, "eParamID_NumberOfDestinations") or 0) or _mx_size(dev, 16)[1]
        r = {"inputs": n_in, "outputs": n_out, "routes": {}, "in_names": {}, "out_names": {}, "model": "AJA KUMO"}
        for o in range(1, n_out + 1):
            v = _kumo_get(dev, "eParamID_XPT_Destination%d_Status" % o)
            if v.isdigit() and int(v):
                r["routes"][o] = int(v)
        if names:
            for i in range(1, n_in + 1):
                r["in_names"][i] = _kumo_get(dev, "eParamID_XPT_Source%d_Line_1" % i)
            for o in range(1, n_out + 1):
                r["out_names"][o] = _kumo_get(dev, "eParamID_XPT_Destination%d_Line_1" % o)
        return r
    c = _MxSock(host, port)
    try:
        if kind == "videohub":
            text = c.read(_vh_dump_done, timeout=4)
            _vh_check(text)
            r = _videohub_parse(text)
            r.setdefault("inputs", max(list(r["in_names"]) + list(r["routes"].values()) + [0]))
            r.setdefault("outputs", max(list(r["out_names"]) + list(r["routes"]) + [0]))
            return r
        if kind == "extron":
            _extron_login(c, dev)
            c.send("I")
            info = c.read(lambda b: "\n" in b, timeout=2)
            m = re.search(r"V(?:id)?\s*(\d+)\s*X\s*(\d+)", info, re.I)
            n_in, n_out = (int(m.group(1)), int(m.group(2))) if m else _mx_size(dev)
            r = {"inputs": n_in, "outputs": n_out, "routes": {}, "in_names": {}, "out_names": {}, "model": "Extron " + info.strip()[:40]}
            for o in range(1, min(n_out, MATRIX_MAX) + 1):
                c.send("%d%%" % o)            # Extron SIS: "N%" = which video input is on output N
                line = c.read(lambda b: "\n" in b, timeout=1.5).strip()
                if line.isdigit() and int(line):
                    r["routes"][o] = int(line)
                elif line.startswith("E"):
                    break
            return r
        if kind == "kramer":
            n_in, n_out = _mx_size(dev)
            c.send("#\r")
            hello = c.read(lambda b: "OK" in b or "ERR" in b, timeout=2)
            if not hello.strip():
                raise MatrixError(MX_SILENT)
            if "~" not in hello:
                raise MatrixError("That doesn't answer like a Kramer (Protocol 3000, port 5000).")
            c.send("#ROUTE? 1,*\r")
            text = c.read(timeout=3, quiet=0.5)
            r = {"inputs": n_in, "outputs": n_out, "routes": {}, "in_names": {}, "out_names": {}, "model": "Kramer"}
            for o, i in re.findall(r"ROUTE\s+1,(\d+),(\d+)", text):
                if int(i):
                    r["routes"][int(o)] = int(i)
            if r["routes"]:
                r["outputs"] = max(n_out, max(r["routes"]))
            return r
        if kind == "lightware":
            c.send("GET /MEDIA/XP/VIDEO.DestinationConnectionList\n")
            text = c.read(lambda b: "DestinationConnectionList=" in b and b.rstrip(" ").endswith("\n"), timeout=3)
            m = re.search(r"DestinationConnectionList=([^\n]*)", text)
            if not m and not text.strip():
                raise MatrixError(MX_SILENT)
            if not m:
                raise MatrixError("That doesn't answer like a Lightware (LW3, port 6107).")
            c.send("GET /MEDIA/XP/VIDEO.SourcePortCount\n")
            cnt = re.search(r"SourcePortCount=(\d+)", c.read(lambda b: "SourcePortCount=" in b and b.endswith("\n"), timeout=2))
            items = [x.strip() for x in m.group(1).split(";")]
            r = {"inputs": int(cnt.group(1)) if cnt else _mx_size(dev)[0], "outputs": len(items), "routes": {}, "in_names": {},
                 "out_names": {}, "model": "Lightware"}
            for o, x in enumerate(items, 1):
                if re.fullmatch(r"I\d+", x):
                    r["routes"][o] = int(x[1:])
            return r
        raise MatrixError("Pick the matrix model.")
    finally:
        c.close()


def matrix_route(dev, inp, out):
    """Put input `inp` on output `out` (numbers start at 1). Returns a short message; raises MatrixError."""
    kind = dev.get("matrix")
    inp, out = int(inp), int(out)
    if kind == "custom":
        tmpl = dev.get("matrix_route_cmd") or ""
        if not tmpl:
            raise MatrixError("Set the route command for this matrix first (device settings → Video matrix).")
        cmd = tmpl.replace("{in}", str(inp)).replace("{out}", str(out)).replace("{in0}", str(inp - 1)).replace("{out0}", str(out - 1))
        ok, msg = http_request(dev["host"], _mx_port(dev), cmd) if dev.get("matrix_via") == "http" else tcp_send(dev["host"], _mx_port(dev), cmd)
        if not ok:
            raise MatrixError(msg)
        return msg
    if kind == "kumo":
        url = "http://%s:%s/config?action=set&configid=0&paramid=eParamID_XPT_Destination%d_Status&value=%d" % (dev["host"], _mx_port(dev), out, inp)
        try:
            urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=3).read()
        except OSError as exc:
            raise MatrixError("The KUMO didn't answer (%s)" % getattr(exc, "reason", exc))
        return "ok"
    c = _MxSock(dev["host"], _mx_port(dev))
    try:
        if kind == "videohub":
            _vh_check(c.read(_vh_dump_done, timeout=4))
            c.send("VIDEO OUTPUT ROUTING:\n%d %d\n\n" % (out - 1, inp - 1))
            reply = c.read(lambda b: "ACK" in b or "NAK" in b, timeout=3)
            if "NAK" in reply or "ACK" not in reply:
                raise MatrixError("The Videohub refused it (does input %d / output %d exist?)" % (inp, out))
            return "ok"
        if kind == "extron":
            _extron_login(c, dev)
            c.send("%d*%d!" % (inp, out))
            reply = c.read(lambda b: "\n" in b, timeout=2).strip()
            if not re.search(r"Out0*%d\s+In0*%d" % (out, inp), reply):
                raise MatrixError("The Extron refused it (%s)" % (reply or "no answer"))
            return "ok"
        if kind == "kramer":
            c.send("#ROUTE 1,%d,%d\r" % (out, inp))
            reply = c.read(lambda b: "OK" in b or "ERR" in b, timeout=2)
            if "OK" not in reply:
                raise MatrixError("The Kramer refused it (%s)" % (reply.strip() or "no answer"))
            return "ok"
        if kind == "lightware":
            c.send("CALL /MEDIA/XP/VIDEO:switch(I%d:O%d)\n" % (inp, out))
            reply = c.read(lambda b: "mO " in b or "mE " in b or "\n" in b, timeout=2)
            if "mO " not in reply:
                raise MatrixError("The Lightware refused it (%s)" % (reply.strip() or "no answer"))
            return "ok"
        raise MatrixError("Pick the matrix model.")
    finally:
        c.close()


def parse_matrix_names(value):
    """'1 Media server A' / '2: Camera' lines (or a dict) -> {"1": "Media server A", ...}; plain lines count up from 1."""
    if isinstance(value, dict):
        items = [(str(k), str(v)) for k, v in value.items()]
    else:
        items, n = [], 0
        for line in str(value or "").splitlines():
            line = line.strip()
            if not line:
                continue
            m = re.match(r"^(\d{1,3})\s*[:=.)-]?\s+(.*)$", line) or re.match(r"^(\d{1,3})\s*[:=]\s*(.*)$", line)
            if m:
                n = int(m.group(1))
                items.append((str(n), m.group(2)))
            else:
                n += 1
                items.append((str(n), line))
    out = {}
    for k, v in items:
        if k.isdigit() and 1 <= int(k) <= MATRIX_MAX and v.strip():
            out[str(int(k))] = v.strip()[:40]
    return out


class MatrixHub(object):
    """Reads every matrix every 15 s (names every 5 min), logs routing changes, warns when it differs from the expected preset."""
    POLL = 15
    NAMES_EVERY = 300

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.state = {}               # id -> {at, error, inputs, outputs, routes, in_names, out_names, model, names_at}
        self.ours = {}                # id -> {out: (in, time)} routes we just made (not "changed by someone")
        self.busy = {}
        threading.Thread(target=self._loop, name="matrix", daemon=True).start()

    def _devices(self):
        with self.m.lock:
            return [dict(d) for d in self.m.devices if d.get("matrix", "none") != "none" and d.get("enabled", True)]

    def _loop(self):
        nxt = {}
        while True:
            try:
                devs = self._devices()
                live = set(d["id"] for d in devs)
                with self.lock:
                    for k in list(self.state):
                        if k not in live:
                            self.state.pop(k, None)
                for d in devs:
                    if time.time() >= nxt.get(d["id"], 0) and not self.busy.get(d["id"]):
                        nxt[d["id"]] = time.time() + self.POLL
                        self.busy[d["id"]] = True
                        threading.Thread(target=self.poll, args=(d,), daemon=True).start()
            except Exception as exc:   # never let the matrix reader die
                safe_print("! matrix:", exc)
            time.sleep(1)

    def poll(self, dev):
        try:
            old = self.state.get(dev["id"]) or {}
            names = time.time() - old.get("names_at", 0) > self.NAMES_EVERY or dev.get("matrix") != "kumo"
            try:
                r = matrix_read(dev, names=names)
                r["error"] = ""
            except MatrixError as exc:
                r = dict(old, error=str(exc))
            except Exception as exc:
                r = dict(old, error="couldn't read the matrix (%s)" % exc)
            r["at"] = time.time()
            if names and not r["error"]:
                r["names_at"] = time.time()
            elif old.get("names_at"):
                r.setdefault("names_at", old["names_at"])
                if not r.get("in_names"):
                    r["in_names"], r["out_names"] = old.get("in_names", {}), old.get("out_names", {})
            if r.get("blind"):
                r["routes"] = dict(old.get("routes") or {})       # can't read it back: keep what we sent
            with self.lock:
                self.state[dev["id"]] = r
            self._changes(dev, old, r)
        finally:
            self.busy[dev["id"]] = False

    def name(self, dev, side, n, r=None):
        own = (dev.get("matrix_in_names" if side == "in" else "matrix_out_names") or {}).get(str(n))
        r = r or self.state.get(dev["id"]) or {}
        theirs = (r.get("in_names" if side == "in" else "out_names") or {}).get(n)
        return own or theirs or ("In %d" % n if side == "in" else "Out %d" % n)

    def _label(self, dev, side, n, r=None):
        nm = self.name(dev, side, n, r)
        base = ("In %d" if side == "in" else "Out %d") % n
        return base if nm == base else "%s %d (%s)" % ("In" if side == "in" else "Out", n, nm)

    def _changes(self, dev, old, r):
        if r.get("error"):
            if not old.get("error") and old.get("at"):
                with self.m.lock:
                    self.m.add_event("INFO", self.m._find(dev["id"]) or dev, "matrix not answering: %s" % r["error"])
            return
        real = None
        with self.m.lock:
            real = self.m._find(dev["id"])
        if real is None:
            return
        if old.get("error") and old.get("at"):
            with self.m.lock:
                self.m.add_event("INFO", real, "matrix answering again")
        ours = self.ours.get(dev["id"]) or {}
        if old.get("routes") is not None and old.get("at") and not old.get("error") and not r.get("blind"):
            changed = []
            for o, i in sorted(r["routes"].items()):
                if old["routes"].get(o) != i:
                    mine = ours.get(o)
                    if mine and mine[0] == i and time.time() - mine[1] < 60:
                        continue
                    changed.append("%s now shows %s" % (self._label(real, "out", o, r), self._label(real, "in", i, r)))
            if changed:
                with self.m.lock:
                    self.m.add_event("INFO", real, "routing changed on the matrix: " + "; ".join(changed[:6]) +
                                     (" (+%d more)" % (len(changed) - 6) if len(changed) > 6 else ""))
        self._expect(real, r)

    def _expect(self, dev, r):
        want = self.preset(dev, dev.get("matrix_expect"))
        diff = []
        if want and not r.get("error") and not r.get("blind"):
            for o, i in sorted(want["routes"].items(), key=lambda kv: int(kv[0])):
                if r["routes"].get(int(o)) != int(i):
                    diff.append(int(o))
        with self.m.lock:
            rt = self.m.runtime.get(dev["id"])
            if rt is None:
                return
            text = ("routing differs from preset \"%s\" on %s" % (want["name"], ", ".join("Out %d" % o for o in diff[:8]) +
                                                                     (" +%d" % (len(diff) - 8) if len(diff) > 8 else ""))) if diff else ""
            if text and not rt.matrix_warn:
                self.m.add_event("INFO", self.m._find(dev["id"]) or dev, text)
            elif rt.matrix_warn and not text and want:
                self.m.add_event("INFO", self.m._find(dev["id"]) or dev, "routing matches preset \"%s\" again" % want["name"])
            rt.matrix_warn = text

    @staticmethod
    def preset(dev, name):
        for p in dev.get("matrix_presets") or []:
            if name and p["name"].lower() == str(name).lower():
                return p
        return None

    # ----- for the browser -----
    def summary(self, dev):
        r = self.state.get(dev["id"])
        if not r:
            return {"reading": True}
        with self.m.lock:
            rt = self.m.runtime.get(dev["id"])
            warn = rt.matrix_warn if rt else ""
        return {"inputs": r.get("inputs"), "outputs": r.get("outputs"), "error": r.get("error", ""), "age": round(time.time() - r["at"]),
                "routed": len(r.get("routes") or {}), "warn": warn, "expect": dev.get("matrix_expect") or "", "blind": bool(r.get("blind"))}

    def detail(self, dev):
        r = self.state.get(dev["id"]) or {}
        n_in, n_out = int(r.get("inputs") or 0), int(r.get("outputs") or 0)
        want = self.preset(dev, dev.get("matrix_expect"))
        with self.m.lock:
            rt = self.m.runtime.get(dev["id"])
            warn = rt.matrix_warn if rt else ""
        return {"id": dev["id"], "name": dev["name"], "model": r.get("model") or MATRIX_MODELS.get(dev.get("matrix"), ("",))[0],
                "error": r.get("error", ""), "at": r.get("at"), "blind": bool(r.get("blind")), "reading": not r,
                "inputs": [{"n": i, "name": self.name(dev, "in", i, r)} for i in range(1, min(n_in, MATRIX_MAX) + 1)],
                "outputs": [{"n": o, "name": self.name(dev, "out", o, r), "in": (r.get("routes") or {}).get(o),
                             "want": int(want["routes"][str(o)]) if want and str(o) in want["routes"] else None}
                            for o in range(1, min(n_out, MATRIX_MAX) + 1)],
                "presets": [{"name": p["name"], "count": len(p["routes"])} for p in dev.get("matrix_presets") or []],
                "expect": dev.get("matrix_expect") or "", "warn": warn}

    # ----- commands -----
    def route(self, dev_id, routes, why=""):
        """routes {out: in}. Returns (ok, message)."""
        with self.m.lock:
            dev = self.m._find(dev_id)
            dev = dict(dev) if dev else None
        if dev is None:
            raise KeyError(dev_id)
        if dev.get("matrix", "none") == "none":
            return False, "This device isn't set up as a video matrix."
        done, errs = [], []
        for o, i in sorted(routes.items()):
            try:
                matrix_route(dev, i, o)
                self.ours.setdefault(dev_id, {})[int(o)] = (int(i), time.time())
                done.append((int(o), int(i)))
                st = self.state.get(dev_id)
                if st and st.get("blind"):
                    st.setdefault("routes", {})[int(o)] = int(i)
            except MatrixError as exc:
                errs.append("Out %s: %s" % (o, exc))
                break
        with self.m.lock:
            real = self.m._find(dev_id) or dev
            if done:
                self.m.add_event("INFO", real, (why + ": " if why else "routed ") + "; ".join(
                    "%s -> %s" % (self._label(real, "in", i), self._label(real, "out", o)) for o, i in done[:6]) +
                    (" (+%d more)" % (len(done) - 6) if len(done) > 6 else ""))
            if errs:
                self.m.add_event("INFO", real, "routing failed - " + errs[0])
        if done and not dev.get("matrix") == "custom":
            threading.Thread(target=self.poll, args=(dev,), daemon=True).start()
        if errs:
            return False, errs[0]
        return True, ("Routed %d output%s" % (len(done), "" if len(done) == 1 else "s")) if len(done) != 1 else \
            "%s → %s" % (self.name(dev, "in", done[0][1]), self.name(dev, "out", done[0][0]))

    def command(self, dev_id, data, can_edit):
        act = data.get("action")
        with self.m.lock:
            dev = self.m._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            if act in ("save", "delete", "expect") and not can_edit:
                return False, "Presets are saved / changed from the show laptop."
            if act == "save":
                name = re.sub(r"\s+", " ", str(data.get("name") or "")).strip()[:40]
                if not name:
                    raise ValidationError("Give the preset a name, e.g. Show or Rehearsal.")
                r = self.state.get(dev_id) or {}
                if r.get("error") or not r.get("routes"):
                    raise ValidationError("Can't read the routing right now, so there's nothing to save.")
                outs = data.get("outputs")
                routes = {str(o): int(i) for o, i in r["routes"].items() if not outs or int(o) in [int(x) for x in outs]}
                presets = [p for p in dev.get("matrix_presets") or [] if p["name"].lower() != name.lower()]
                if len(presets) >= 20:
                    raise ValidationError("20 presets at most: delete one first.")
                presets.append({"name": name, "routes": routes})
                dev["matrix_presets"] = presets
                self.m.save()
                self.m.add_event("INFO", dev, "matrix preset \"%s\" saved (%d outputs)" % (name, len(routes)))
                return True, "Preset \"%s\" saved." % name
            if act == "delete":
                name = str(data.get("name") or "")
                before = len(dev.get("matrix_presets") or [])
                dev["matrix_presets"] = [p for p in dev.get("matrix_presets") or [] if p["name"].lower() != name.lower()]
                if (dev.get("matrix_expect") or "").lower() == name.lower():
                    dev["matrix_expect"] = ""
                self.m.save()
                return len(dev["matrix_presets"]) < before, "Preset deleted."
            if act == "expect":
                name = str(data.get("name") or "")
                if name and not self.preset(dev, name):
                    raise ValidationError("Unknown preset.")
                dev["matrix_expect"] = self.preset(dev, name)["name"] if name else ""
                self.m.save()
                rt = self.m.runtime.get(dev_id)
                if rt and not name:
                    rt.matrix_warn = ""
                snap = dict(dev)
            if act == "recall":
                p = self.preset(dev, data.get("name"))
                if not p:
                    raise ValidationError("Unknown preset.")
                routes, why = {int(o): int(i) for o, i in p["routes"].items()}, "preset \"%s\" recalled" % p["name"]
                p = dict(p)
        if act == "expect":
            r = self.state.get(dev_id)
            if r:
                self._expect(snap, r)
            return True, ("Show Monitor now warns when the routing differs from \"%s\"." % snap["matrix_expect"]) if snap["matrix_expect"] else "Routing watch off."
        if act == "recall":
            r = self.state.get(dev_id) or {}
            if not r.get("error") and r.get("routes") and not r.get("blind"):
                routes = {o: i for o, i in routes.items() if r["routes"].get(o) != i}      # only what differs
            if not routes:
                return True, "Already as preset \"%s\"." % p["name"]
            return self.route(dev_id, routes, why)
        if act == "route":
            try:
                o, i = int(data.get("output")), int(data.get("input"))
            except (TypeError, ValueError):
                raise ValidationError("Pick an input and an output.")
            r = self.state.get(dev_id) or {}
            if not (1 <= i <= int(r.get("inputs") or MATRIX_MAX) and 1 <= o <= int(r.get("outputs") or MATRIX_MAX)):
                raise ValidationError("This matrix has %s inputs and %s outputs." % (r.get("inputs"), r.get("outputs")))
            return self.route(dev_id, {o: i})
        raise ValidationError("Unknown matrix action.")


def matrix_test(dev):
    try:
        r = matrix_read(dev)
    except MatrixError as exc:
        return {"ok": False, "message": str(exc)}
    if r.get("blind"):
        return {"ok": True, "message": "Route command set: Show Monitor can switch this matrix but can't read its routing back (%d x %d)." % (r["inputs"], r["outputs"])}
    named = sum(1 for v in list(r["in_names"].values()) + list(r["out_names"].values()) if v)
    return {"ok": True, "message": "%s: %d inputs x %d outputs, %d output%s routed%s." % (
        r.get("model") or "Matrix", r["inputs"], r["outputs"], len(r["routes"]), "" if len(r["routes"]) == 1 else "s",
        (", %d names read" % named) if named else "")}


# --------------------------------------------------------------------------- #
#  Inventory: the company's gear (tags, serials, MACs), where each item is, and which items are on the network
# --------------------------------------------------------------------------- #

INV_STATUS = {"store": "In store", "out": "Out at a show", "repair": "Repair", "lost": "Missing"}
INV_CATEGORIES = ["Projector", "LED processor", "Camera", "Media server", "Computer", "Switch", "Audio", "Video", "Lighting",
                  "Control", "Power", "Cable", "Other"]
INV_MAX = 5000
INV_FIELDS = ["tag", "name", "category", "model", "serial", "mac", "status", "show", "notes"]


def _inv_mac(value):
    raw = str(value or "").strip()
    mac = re.sub(r"[^0-9A-Fa-f]", "", raw)
    if raw and (len(mac) != 12 or re.search(r"[^0-9A-Fa-f:.\- ]", raw)):
        raise ValidationError("MAC address should look like AA:BB:CC:DD:EE:FF.")
    return ":".join(mac[i:i + 2] for i in range(0, 12, 2)).upper() if mac else ""


class Inventory(object):
    """inventory.json next to the config (machine level: the same gear list whatever show is open)."""

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.RLock()
        self.items = []
        self.arp = {"at": 0, "table": {}}
        self.load()

    def path(self):
        return os.path.join(os.path.dirname(os.path.abspath(self.m.config_path)), "inventory.json")

    def load(self):
        try:
            with open(self.path(), encoding="utf-8") as fh:
                data = json.load(fh)
            self.items = [i for i in data.get("items") or [] if isinstance(i, dict) and i.get("id") and i.get("name")]
        except (OSError, ValueError):
            self.items = []

    def save(self):
        tmp = self.path() + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump({"format": "showmonitor-inventory", "saved": now_ts(), "items": self.items}, fh, indent=1, ensure_ascii=False)
        os.replace(tmp, self.path())

    def _find(self, iid):
        for i in self.items:
            if i["id"] == iid:
                return i
        return None

    @staticmethod
    def _log(item, what):
        item.setdefault("log", []).append({"t": now_ts(), "what": what})
        item["log"] = item["log"][-50:]

    def clean(self, data, existing=None):
        item = dict(existing or {})
        for key, limit in (("tag", 30), ("name", 80), ("category", 30), ("model", 80), ("serial", 60), ("notes", 300)):
            if key in data or not existing:
                item[key] = re.sub(r"\s+", " ", str(data.get(key) or "")).strip()[:limit]
        if not item.get("name"):
            raise ValidationError("Give the item a name (e.g. Epson EB-PU2010 projector).")
        if "mac" in data or not existing:
            item["mac"] = _inv_mac(data.get("mac"))
        if item.get("tag"):
            for other in self.items:
                if other.get("id") != item.get("id") and (other.get("tag") or "").lower() == item["tag"].lower():
                    raise ValidationError("Asset tag %s is already used by %s." % (item["tag"], other["name"]))
        if item.get("mac"):
            for other in self.items:
                if other.get("id") != item.get("id") and other.get("mac") == item["mac"]:
                    raise ValidationError("MAC %s is already on %s." % (item["mac"], other["name"]))
        item.setdefault("status", "store")
        item.setdefault("show", "")
        return item

    # ----- edit (laptop) -----
    def save_item(self, data):
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            if data.get("id") and existing is None:
                raise ValidationError("That item was deleted meanwhile.")
            if existing is None and len(self.items) >= INV_MAX:
                raise ValidationError("The inventory is full (%d items)." % INV_MAX)
            item = self.clean(data, existing)
            if existing is None:
                item["id"] = uuid.uuid4().hex[:10]
                item["since"] = now_ts()
                self._log(item, "added")
                self.items.append(item)
            else:
                changed = [k for k in ("tag", "name", "serial", "mac") if existing.get(k) != item.get(k)]
                existing.clear()
                existing.update(item)
                if changed:
                    self._log(existing, "edited: " + ", ".join(changed))
                item = existing
            self.save()
            return dict(item)

    def delete(self, ids):
        with self.lock:
            ids = set(str(i) for i in ids or [])
            before = len(self.items)
            self.items = [i for i in self.items if i["id"] not in ids]
            self.save()
            return before - len(self.items)

    def import_csv(self, text):
        """Columns (any order, header row): tag, name, category, model, serial, mac, notes. Same tag = update that item."""
        reader = csv.DictReader(io.StringIO(str(text or "").lstrip("﻿")))
        if not reader.fieldnames or "name" not in [f.strip().lower() for f in reader.fieldnames]:
            raise ValidationError("The first row must name the columns, with at least: name (also tag, category, model, serial, mac, notes).")
        added, updated, errors = 0, 0, []
        with self.lock:
            for n, row in enumerate(reader, 2):
                row = {str(k or "").strip().lower(): (v or "").strip() for k, v in row.items()}
                if not any(row.values()):
                    continue
                data = {k: row.get(k, "") for k in ("tag", "name", "category", "model", "serial", "mac", "notes")}
                same = next((i for i in self.items if data["tag"] and (i.get("tag") or "").lower() == data["tag"].lower()), None)
                try:
                    if same:
                        self.save_item(dict(data, id=same["id"]))
                        updated += 1
                    else:
                        self.save_item(data)
                        added += 1
                except ValidationError as exc:
                    errors.append("Line %d: %s" % (n, exc))
        return {"added": added, "updated": updated, "errors": errors[:20]}

    def export_csv(self):
        buf = io.StringIO()
        w = csv.writer(buf)
        w.writerow(INV_FIELDS + ["since"])
        with self.lock:
            for i in self.items:
                w.writerow([i.get(k, "") if k != "status" else INV_STATUS.get(i.get("status"), "") for k in INV_FIELDS] +
                           [fmt_ts(i["since"]) if i.get("since") else ""])
        return buf.getvalue()

    def from_devices(self, ids):
        """Make inventory items from monitored devices (name, MAC, group as category)."""
        with self.m.lock:
            devs = [dict(d) for d in self.m.devices if d["id"] in set(ids or [])]
        made, skipped = 0, []
        for d in devs:
            if d.get("mac") and any(i.get("mac") == d["mac"] for i in self.items):
                skipped.append(d["name"])
                continue
            cat = next((c for c in INV_CATEGORIES if c.lower() in (d.get("group") or "").lower() or c.lower() in d["name"].lower()), "Other")
            try:
                self.save_item({"name": d["name"], "mac": d.get("mac") or "", "category": cat,
                                "notes": "from Show Monitor (%s)" % d["host"]})
                made += 1
            except ValidationError as exc:
                skipped.append("%s (%s)" % (d["name"], exc))
        return {"added": made, "skipped": skipped}

    # ----- crew (laptop or PIN phone): where things are -----
    def move(self, ids, status, show=None):
        if status not in INV_STATUS:
            raise ValidationError("Unknown status.")
        with self.m.lock:
            show = (show or self.m.show_name or "").strip()[:80] if status == "out" else ""
        with self.lock:
            moved = []
            for i in self.items:
                if i["id"] in set(ids or []) and (i.get("status"), i.get("show", "")) != (status, show):
                    i["status"], i["show"], i["since"] = status, show, now_ts()
                    self._log(i, INV_STATUS[status] + ((": " + show) if show else ""))
                    moved.append(i["tag"] or i["name"])
            if moved:
                self.save()
        if moved:
            with self.m.lock:
                self.m.add_event("INFO", None, "Inventory: %d item%s %s%s" % (
                    len(moved), "" if len(moved) == 1 else "s", {"out": "out to", "store": "back in store", "repair": "to repair",
                                                                  "lost": "marked missing"}[status], (" " + show) if show else ""))
        return len(moved)

    # ----- which items are on the network now (by MAC) -----
    def seen(self, devices=None):
        with self.lock:
            if not any(i.get("mac") for i in self.items):
                return {}
        if time.time() - self.arp["at"] > 30:
            try:
                table = {ip: mac.upper() for ip, mac in read_arp_table().items()}
            except Exception:
                table = {}
            self.arp = {"at": time.time(), "table": table}
        by_mac = {}
        for ip, mac in self.arp["table"].items():
            by_mac.setdefault(mac, ip)
        devs = {}
        for d in (devices if devices is not None else self.m.snapshot()["devices"]):
            mac = d.get("mac") or self.arp["table"].get(d["host"], "")
            if mac:
                devs[mac] = d
        out = {}
        with self.lock:
            for i in self.items:
                mac = i.get("mac")
                if not mac:
                    continue
                d = devs.get(mac)
                if d:
                    out[i["id"]] = {"device": d["name"], "device_id": d["id"], "ip": d["host"],
                                    "online": d["state"] not in ("down", "unknown", "paused", "off")}
                elif mac in by_mac:
                    out[i["id"]] = {"device": "", "device_id": "", "ip": by_mac[mac], "online": True}
        return out

    def asset_tags(self, devices):
        """device id -> asset tag / name, for the cards."""
        out = {}
        for iid, s in self.seen(devices).items():
            if s["device_id"]:
                i = self._find(iid)
                if i:
                    out[s["device_id"]] = i.get("tag") or i["name"]
        return out

    def state(self):
        seen = self.seen()
        with self.lock:
            items = [dict(i, seen=seen.get(i["id"])) for i in self.items]
        with self.m.lock:
            show = self.m.show_name
        return {"items": items, "statuses": INV_STATUS, "categories": sorted(set(INV_CATEGORIES) | {i.get("category") for i in items if i.get("category")}),
                "show": show, "counts": {k: sum(1 for i in items if i.get("status") == k) for k in INV_STATUS}}


def packing_html(inv, show):
    st = inv.state()
    show = show or st["show"]
    items = [i for i in st["items"] if i.get("status") == "out" and i.get("show") == show]
    seen_not_out = [i for i in st["items"] if i.get("seen") and not (i.get("status") == "out" and i.get("show") == show)]
    esc = html_escape
    rows, cat = [], None
    for i in sorted(items, key=lambda x: ((x.get("category") or "Other").lower(), (x.get("tag") or "").lower(), x["name"].lower())):
        if (i.get("category") or "Other") != cat:
            cat = i.get("category") or "Other"
            rows.append('<tr class="grp"><td colspan="7">%s (%d)</td></tr>' % (esc(cat), sum(1 for x in items if (x.get("category") or "Other") == cat)))
        s = i.get("seen")
        rows.append("<tr><td class='box'>☐</td><td class='box'>☐</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (
            esc(i.get("tag") or ""), esc(i["name"]), esc(i.get("model") or ""), esc(i.get("serial") or ""),
            ("<span class='good'>on the network now (%s)</span>" % esc(s["ip"])) if s and s.get("online") else ""))
    extra = "".join("<tr><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (
        esc(i.get("tag") or ""), esc(i["name"]), esc(INV_STATUS.get(i.get("status"), "") + ((": " + i["show"]) if i.get("show") else "")),
        esc(i["seen"]["ip"])) for i in seen_not_out)
    return ("<!doctype html><html lang='en'><head><meta charset='utf-8'><meta name='viewport' content='width=device-width, initial-scale=1'>"
            "<title>%s - packing list</title><style>%s .box{width:34px;text-align:center;font-size:16px}</style></head><body>"
            "<div class='bar'><button type='button' onclick='history.length>1?history.back():window.close()'>Close</button>"
            "<button type='button' class='primary' onclick='window.print()'>Print / save as PDF</button></div><div class='page'>"
            "<h1>%s</h1><div class='sub'>Packing list · %d item%s out to this show · printed %s</div>"
            "<h2>Gear out to this show</h2>%s"
            "%s<div class='foot'><span>Made by Show Monitor v%s · tick Out when it leaves, Back when it's back in store</span></div></div></body></html>") % (
        esc(show), REPORT_CSS, esc(show), len(items), "" if len(items) == 1 else "s", esc(datetime.now().strftime("%d %b %Y %H:%M")),
        ("<div class='tw'><table><thead><tr><th class='box'>Out</th><th class='box'>Back</th><th>Tag</th><th>Item</th><th>Model</th>"
         "<th>Serial</th><th>Seen</th></tr></thead><tbody>%s</tbody></table></div>" % "".join(rows)) if items else
        "<p class='empty'>Nothing is checked out to this show yet: in Show Monitor, Inventory → tick the items → Out to this show.</p>",
        ("<h2>On the network here, but not checked out to this show</h2><div class='tw'><table><thead><tr><th>Tag</th><th>Item</th>"
         "<th>Inventory says</th><th>Seen at</th></tr></thead><tbody>%s</tbody></table></div>" % extra) if extra else "",
        APP_VERSION)


# --------------------------------------------------------------------------- #
#  History: one line a minute per device (state, ping, CPU, temperatures) + the events,
#  one file per day in history/ next to the config; graphs and the post-show report read it
# --------------------------------------------------------------------------- #

HIST_STEP = 60             # seconds between samples
HIST_KEEP_DAYS = 120
# state letters in the files, and how bad each one is (the worst one wins when minutes are merged)
HIST_CODE = {"up": "u", "warn": "w", "down": "d", "nosignal": "n", "standby": "s", "off": "o", "starting": "b",
             "warming": "m", "paused": "p", "unknown": "x", "maint": "r"}
HIST_WORST = "pusombrxwnd"         # later = worse
HIST_COUNTED = "uwdn"               # minutes that count for availability (expected on and checked)
HIST_INFO_RE = re.compile(r"running hot|busy|almost full|errors rising|port \S+ DOWN|projector reports|too loud|"
                          r"meters stopped|failed|PROGRAM STOPPED|SCREEN MISSING", re.I)


def _hist_worse(a, b):
    return a if HIST_WORST.find(a) >= HIST_WORST.find(b) else b


class History(object):
    """Writes and reads history/<day>.jsonl. Lines: {"t", "names": {id: [name, group, host]}, "show"} when the list changes,
    {"t", "d": {id: [state, ms, cpu, cpu_temp, gpu_temp, ram]}} every minute, {"t", "ev": event} for every event."""

    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.names = None
        self.day = None
        self.cache = {}                # path -> {"pos", "names", "samples", "events"} (read incrementally)
        self.pruned = None
        monitor.history = self
        threading.Thread(target=self._loop, name="history", daemon=True).start()

    def folder(self):
        return os.path.join(os.path.dirname(os.path.abspath(self.monitor.config_path)), "history")

    def _path(self, ts):
        return os.path.join(self.folder(), datetime.fromtimestamp(ts).strftime("%Y-%m-%d") + ".jsonl")

    def _write(self, obj):
        try:
            os.makedirs(self.folder(), exist_ok=True)
            with open(self._path(obj["t"]), "a", encoding="utf-8") as fh:
                fh.write(json.dumps(obj, ensure_ascii=False, separators=(",", ":")) + "\n")
        except OSError:
            pass

    def on_event(self, ev):
        if not ev.get("device_id") and ev["kind"] == "INFO" and not (ev.get("detail") or "").startswith("Maintenance"):
            return
        e = {"kind": ev["kind"], "id": ev.get("device_id"), "name": ev.get("name") or "", "detail": ev.get("detail") or ""}
        if ev.get("maint"):
            e["m"] = 1
        if ev.get("net"):
            e["n"] = 1
        with self.lock:
            self._write({"t": ev["ts"], "ev": e})

    def _loop(self):
        time.sleep(HIST_STEP - time.time() % HIST_STEP + 1)
        while True:
            try:
                self.sample()
            except Exception as exc:   # history must never stop the program
                print("! history:", exc)
            time.sleep(max(5, HIST_STEP - time.time() % HIST_STEP + 1))

    def sample(self, t=None):
        mon = self.monitor
        snap = mon.snapshot()
        t = int(t or time.time())
        per = max(1, int(round(HIST_STEP / max(1, snap["settings"].get("interval") or 5))))
        names, rows = {}, {}
        for d in snap["devices"]:
            names[d["id"]] = [d["name"], d.get("group") or "", d["host"]]
            hist = [h for h in (d.get("history") or [])[-per:] if h is not None]
            ms = round(sum(hist) / len(hist), 1) if hist else None
            s = d.get("stats") if d.get("stats") and (d["stats"].get("age") or 0) < 90 else {}
            cpu = (s.get("cpu") or {}) if s else {}
            gtemps = [g.get("temp") for g in (s.get("gpus") or []) if g.get("temp") is not None] if s else []
            code = HIST_CODE.get(d["state"], "x")
            if snap.get("net_lost") and code in "dw":
                code = "x"                 # our own network was down: we don't know, so it doesn't count against the device
            rows[d["id"]] = [code, ms, cpu.get("usage"), cpu.get("temp"),
                             max(gtemps) if gtemps else None, (s.get("ram") or {}).get("usage") if s else None]
        day = datetime.fromtimestamp(t).strftime("%Y-%m-%d")
        with self.lock:
            if names != self.names or day != self.day:
                self._write({"t": t, "show": snap["show_name"], "names": names})
                self.names, self.day = names, day
            if rows:
                self._write({"t": t, "d": rows})
        if self.pruned != day:
            self.pruned = day
            self._prune()

    def _prune(self):
        cutoff = (datetime.now() - timedelta(days=HIST_KEEP_DAYS)).strftime("%Y-%m-%d")
        try:
            for f in os.listdir(self.folder()):
                if re.fullmatch(r"\d{4}-\d\d-\d\d\.jsonl", f) and f[:10] < cutoff:
                    os.remove(os.path.join(self.folder(), f))
        except OSError:
            pass

    # ----- reading -----
    def _day(self, path):
        """Everything in one day file; only the new part of a growing file is read again."""
        try:
            size = os.path.getsize(path)
        except OSError:
            return None
        with self.lock:
            c = self.cache.get(path)
            if c is None or size < c["pos"]:
                c = {"pos": 0, "names": [], "samples": [], "events": []}
            if size > c["pos"]:
                try:
                    with open(path, "rb") as fh:
                        fh.seek(c["pos"])
                        chunk = fh.read(size - c["pos"])
                except OSError:
                    return c
                end = chunk.rfind(b"\n") + 1          # leave a half-written last line for next time
                for line in chunk[:end].splitlines():
                    try:
                        o = json.loads(line.decode("utf-8"))
                        t = int(o["t"])
                    except (ValueError, KeyError, TypeError, UnicodeDecodeError):
                        continue
                    if "d" in o:
                        c["samples"].append((t, o["d"]))
                    elif "ev" in o:
                        c["events"].append(dict(o["ev"], ts=t))
                    elif "names" in o:
                        c["names"].append((t, o.get("show") or "", o["names"]))
                c["pos"] += end
            self.cache[path] = c
            if len(self.cache) > 8:
                for k in sorted(self.cache)[:len(self.cache) - 8]:
                    if k != path:
                        self.cache.pop(k, None)
            return c

    def read(self, t0, t1):
        """(samples, events, names) between t0 and t1; names = id -> [name, group, host, show] (latest wins)."""
        samples, events, names = [], [], {}
        day = datetime.fromtimestamp(t0).date()
        while day <= datetime.fromtimestamp(t1).date():
            c = self._day(os.path.join(self.folder(), day.strftime("%Y-%m-%d") + ".jsonl"))
            day += timedelta(days=1)
            if not c:
                continue
            for t, show, nm in c["names"]:
                if t <= t1:
                    for k, v in nm.items():
                        names[k] = list(v[:3]) + [show]
            samples.extend(s for s in c["samples"] if t0 <= s[0] <= t1)
            events.extend(e for e in c["events"] if t0 <= e["ts"] <= t1)
        return samples, events, names

    @staticmethod
    def _range(q, default_hours=24):
        now = time.time()
        try:
            t1 = float(q.get("to") or now)
            t0 = float(q.get("from") or (t1 - float(q.get("hours") or default_hours) * 3600))
        except ValueError:
            raise ValidationError("Bad time range.")
        t1 = min(t1, now)
        if t1 - t0 < 600:
            t0 = t1 - 600
        if t1 - t0 > 62 * 86400:
            raise ValidationError("Pick at most two months at a time.")
        return t0, t1

    def device(self, dev_id, q):
        """Graph points for one device: [t, worst state, avg ping, max cpu, max cpu temp, max gpu temp, max ram] per bucket."""
        t0, t1 = self._range(q)
        samples, events, names = self.read(t0, t1)
        n = 360
        step = max(HIST_STEP, (t1 - t0) / n)
        buckets = {}
        for t, rows in samples:
            r = rows.get(dev_id)
            if not r:
                continue
            b = int((t - t0) // step)
            cur = buckets.get(b)
            if cur is None:
                buckets[b] = [r[0], [r[1]] if r[1] is not None else [], r[2], r[3], r[4], r[5]]
                continue
            cur[0] = _hist_worse(r[0], cur[0])
            if r[1] is not None:
                cur[1].append(r[1])
            for i in (2, 3, 4, 5):
                if r[i] is not None and (cur[i] is None or r[i] > cur[i]):
                    cur[i] = r[i]
        points = [[round(t0 + (b + 0.5) * step), v[0], round(sum(v[1]) / len(v[1]), 1) if v[1] else None] + v[2:]
                  for b, v in sorted(buckets.items())]
        nm = names.get(dev_id) or [dev_id, "", "", ""]
        evs = [e for e in events if e.get("id") == dev_id][-200:]
        return {"id": dev_id, "name": nm[0], "group": nm[1], "host": nm[2], "from": t0, "to": t1, "step": step,
                "points": points, "events": evs}

    def overview(self, q):
        """A state strip per device (worst state per bucket, '' = not recorded) for the timeline of the whole show."""
        t0, t1 = self._range(q)
        samples, events, names = self.read(t0, t1)
        n = 240
        step = max(HIST_STEP, (t1 - t0) / n)
        strips = {}
        for t, rows in samples:
            b = min(n - 1, int((t - t0) // step))
            for k, r in rows.items():
                s = strips.setdefault(k, [""] * n)
                s[b] = _hist_worse(r[0], s[b]) if s[b] else r[0]
        with self.monitor.lock:
            order = [d["id"] for d in self.monitor.devices]
            gorder = [g["name"] for g in self.monitor.groups]
            for d in self.monitor.devices:
                names[d["id"]] = [d["name"], d.get("group") or "", d["host"], ""]
        rank = {i: n for n, i in enumerate(order)}
        ids = sorted(strips, key=lambda i: (i not in rank, gorder.index((names.get(i) or ["", ""])[1]) if (names.get(i) or ["", ""])[1] in gorder else len(gorder),
                                            rank.get(i, 0), (names.get(i) or [i])[0].lower()))
        return {"from": t0, "to": t1, "step": step, "buckets": n,
                "devices": [{"id": i, "name": (names.get(i) or [i])[0], "group": (names.get(i) or ["", ""])[1],
                             "current": i in order, "strip": "".join(c or "-" for c in strips[i])} for i in ids]}

    def report_data(self, t0, t1, only_show=True):
        """Numbers for the post-show report."""
        samples, events, names = self.read(t0, t1)
        mon = self.monitor
        with mon.lock:
            show = mon.show_name
            current = [d["id"] for d in mon.devices]
            cur_info = {d["id"]: [d["name"], d.get("group") or "", d["host"]] for d in mon.devices}
            group_order = [g["name"] for g in mon.groups]
        keep = set(current) | {k for k, v in names.items() if v[3] == show} if only_show else set(names) | set(current)
        stats = {}
        last_t = {}
        for t, rows in samples:
            for k, r in rows.items():
                if k not in keep:
                    continue
                st = stats.setdefault(k, {"min": 0, "counted": 0, "down": 0, "nosig": 0, "warn": 0, "ms": [], "cpu": None,
                                          "ct": None, "gt": None, "strip": {}})
                dt = min(HIST_STEP * 3, t - last_t[k]) if k in last_t else HIST_STEP
                last_t[k] = t
                st["min"] += dt
                if r[0] in HIST_COUNTED:
                    st["counted"] += dt
                if r[0] == "d":
                    st["down"] += dt
                elif r[0] == "n":
                    st["nosig"] += dt
                elif r[0] == "w":
                    st["warn"] += dt
                if r[1] is not None:
                    st["ms"].append(r[1])
                for key, i in (("cpu", 2), ("ct", 3), ("gt", 4)):
                    if r[i] is not None and (st[key] is None or r[i] > st[key]):
                        st[key] = r[i]
                b = min(119, int((t - t0) * 120 // max(1, t1 - t0)))
                st["strip"][b] = _hist_worse(r[0], st["strip"].get(b, "p")) if b in st["strip"] else r[0]
        # incidents: DOWN -> UP and NOSIG -> SIGOK per device
        incidents, open_ = [], {}
        notes, maint = [], []
        for e in sorted(events, key=lambda e: e["ts"]):
            k = e.get("id")
            if k is None and e["kind"] == "INFO" and (e.get("detail") or "").startswith("Maintenance"):
                maint.append(e)
                continue
            if k is None and e["kind"] == "DOWN" and (e.get("detail") or "").startswith("NO DEVICE ANSWERS"):
                if open_.get("net") is None:
                    open_["net"] = {"id": None, "name": "Show Monitor's own network", "kind": "network lost", "start": e["ts"],
                                    "end": None, "detail": e["detail"].split(": ", 1)[-1], "end_detail": ""}
                    incidents.append(open_["net"])
                continue
            if k is None and e["kind"] == "UP" and (e.get("detail") or "").startswith("Network back"):
                item = open_.pop("net", None)
                if item:
                    item["end"], item["end_detail"] = e["ts"], e["detail"]
                continue
            if k not in keep:
                continue
            kind = e["kind"]
            if kind in ("DOWN", "NOSIG") and (e.get("m") or e.get("n")):
                open_.setdefault((k, kind), None)      # dropped during maintenance: not an incident
                continue
            if kind in ("DOWN", "NOSIG"):
                if open_.get((k, kind)) is None:
                    item = {"id": k, "name": e["name"], "kind": ("offline at start" if (e.get("detail") or "").startswith("not answering since")
                                                                 else "offline") if kind == "DOWN" else "no signal",
                            "start": e["ts"], "end": None, "detail": e["detail"], "end_detail": ""}
                    open_[(k, kind)] = item
                    incidents.append(item)
            elif kind in ("UP", "SIGOK"):
                item = open_.pop((k, "DOWN" if kind == "UP" else "NOSIG"), None)
                if item:
                    item["end"], item["end_detail"] = e["ts"], e["detail"]
            elif kind == "INFO" and HIST_INFO_RE.search(e["detail"] or ""):
                notes.append(e)
        devs = []
        for k, st in stats.items():
            nm = cur_info.get(k) or (names.get(k) or [k, "", ""])[:3]
            av = round(100.0 * (st["counted"] - st["down"]) / st["counted"], 2) if st["counted"] else None
            devs.append({"id": k, "name": nm[0], "group": nm[1], "host": nm[2], "monitored": st["min"], "counted": st["counted"],
                         "down": st["down"], "nosig": st["nosig"], "warn": st["warn"], "availability": av,
                         "drops": sum(1 for i in incidents if i["id"] == k and i["kind"] == "offline"),
                         "sig_issues": sum(1 for i in incidents if i["id"] == k and i["kind"] == "no signal"),
                         "ping": round(sum(st["ms"]) / len(st["ms"]), 1) if st["ms"] else None,
                         "ping_max": max(st["ms"]) if st["ms"] else None,
                         "cpu_max": st["cpu"], "cpu_temp_max": st["ct"], "gpu_temp_max": st["gt"],
                         "strip": "".join(st["strip"].get(b, "-") for b in range(120))})
        rank = {d: i for i, d in enumerate(current)}
        devs.sort(key=lambda d: (group_order.index(d["group"]) if d["group"] in group_order else len(group_order), rank.get(d["id"], 1e9), d["name"].lower()))
        counted = sum(d["counted"] for d in devs)
        down = sum(d["down"] for d in devs)
        return {"show": show, "from": t0, "to": t1, "devices": devs, "incidents": incidents, "notes": notes[-60:], "maint": maint[-40:],
                "availability": round(100.0 * (counted - down) / counted, 2) if counted else None,
                "downtime": down, "samples": len(samples),
                "first": samples[0][0] if samples else None, "last": samples[-1][0] if samples else None}


REPORT_CSS = """
:root { --ink:#11161D; --muted:#5B6575; --line:#D9DEE5; --up:#1FA055; --warn:#E09400; --down:#D93636; --nosig:#D9448C; --off:#9AA3B1; }
* { box-sizing: border-box; }
body { margin: 0; background: #EEF1F5; color: var(--ink); font: 13px/1.45 -apple-system, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif; }
.page { max-width: 1000px; margin: 18px auto; overflow: hidden; background: #fff; padding: 28px 34px; border-radius: 10px; box-shadow: 0 2px 14px rgba(0,0,0,.08); }
.bar { max-width: 1000px; margin: 14px auto 0; display: flex; gap: 8px; justify-content: flex-end; padding: 0 4px; }
.bar button { font: inherit; padding: 8px 14px; border-radius: 8px; border: 1px solid #B8C0CC; background: #fff; cursor: pointer; }
.bar button.primary { background: #2D6BE4; color: #fff; border-color: #2D6BE4; }
h1 { font-size: 22px; margin: 0 0 2px; }
h2 { font-size: 15px; margin: 22px 0 8px; padding-bottom: 4px; border-bottom: 2px solid var(--ink); }
.sub { color: var(--muted); }
.kpis { display: grid; grid-template-columns: repeat(5, 1fr); gap: 10px; margin: 18px 0 6px; }
.kpi { border: 1px solid var(--line); border-radius: 8px; padding: 10px 12px; }
.kpi b { display: block; font-size: 20px; }
.kpi span { color: var(--muted); font-size: 11.5px; }
table { width: 100%; border-collapse: collapse; }
th, td { text-align: left; padding: 5px 6px; border-bottom: 1px solid var(--line); vertical-align: top; }
th { font-size: 11px; text-transform: uppercase; letter-spacing: .03em; color: var(--muted); font-weight: 600; }
td.n, th.n { text-align: right; white-space: nowrap; }
tr.grp td { background: #F4F6F9; font-weight: 700; padding-top: 7px; }
.strip { display: flex; height: 12px; width: 100%; min-width: 120px; border-radius: 2px; overflow: hidden; background: #F1F3F6; }
.strip i { flex: 1; }
.c-u { background: var(--up); } .c-w { background: var(--warn); } .c-d { background: var(--down); } .c-n { background: var(--nosig); }
.c-s, .c-o, .c-b, .c-m { background: var(--off); } .c-r { background: #4C7DDB; } .c-p, .c-x { background: #DADFE6; } .c-z { background: transparent; }
.tw { overflow-x: auto; }
.good { color: var(--up); font-weight: 700; } .bad { color: var(--down); font-weight: 700; } .meh { color: var(--warn); font-weight: 700; }
.legend { color: var(--muted); font-size: 11.5px; margin-top: 6px; display: flex; gap: 12px; flex-wrap: wrap; }
.legend i { display: inline-block; width: 10px; height: 10px; border-radius: 2px; margin-right: 4px; vertical-align: -1px; }
.notes { border: 1px dashed #B8C0CC; border-radius: 8px; min-height: 64px; padding: 10px 12px; white-space: pre-wrap; }
.notes:empty::before { content: attr(data-ph); color: #9AA3B1; }
.foot { margin-top: 22px; color: var(--muted); font-size: 11px; display: flex; justify-content: space-between; gap: 10px; flex-wrap: wrap; }
.empty { color: var(--muted); padding: 8px 0; }
@media (max-width: 860px) { .page { padding: 18px 16px; margin: 8px; } .kpis { grid-template-columns: repeat(3, 1fr); } }
@media (max-width: 700px) { .page { padding: 18px 14px; margin: 8px; } .kpis { grid-template-columns: repeat(2, 1fr); } .hide-sm { display: none; } }
@media print {
  body { background: #fff; } .bar { display: none; } .page { box-shadow: none; margin: 0; max-width: none; padding: 0; border-radius: 0; }
  .notes { border-color: #ccc; } .notes:empty { display: none; } h2 { break-after: avoid; } tr { break-inside: avoid; }
  * { -webkit-print-color-adjust: exact; print-color-adjust: exact; }
}
"""


def _rep_dur(sec):
    sec = int(sec or 0)
    if sec < 60:
        return "%d s" % sec if sec else "0"
    m = sec // 60
    if m < 60:
        return "%d min" % m
    h, m = divmod(m, 60)
    if h < 48:
        return "%d h %02d min" % (h, m)
    return "%d days %d h" % divmod(h, 24)


def report_html(data):
    esc = html_escape
    t0, t1 = data["from"], data["to"]

    def when(ts, with_day=None):
        dt = datetime.fromtimestamp(ts)
        multi = datetime.fromtimestamp(t0).date() != datetime.fromtimestamp(t1).date()
        return dt.strftime("%a %d %b %H:%M" if (with_day if with_day is not None else multi) else "%H:%M")

    offset = -(time.altzone if time.localtime().tm_isdst > 0 else time.timezone) // 60
    tz = "UTC%+03d:%02d" % (offset // 60, abs(offset) % 60) if offset % 60 else "UTC%+d" % (offset // 60)
    av = data["availability"]
    cls = (lambda v: "good" if v is None or v >= 99.9 else "meh" if v >= 99 else "bad")
    devs = data["devices"]
    inc = data["incidents"]
    longest = max(((i["end"] or t1) - i["start"] for i in inc if i["kind"] == "offline"), default=0)
    out = ['<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">',
           "<title>%s - show report</title><style>%s</style></head><body>" % (esc(data["show"]), REPORT_CSS),
           '<div class="bar"><button type="button" onclick="history.length>1?history.back():window.close()">Close</button>'
           '<button type="button" class="primary" onclick="window.print()">Print / save as PDF</button></div><div class="page">',
           "<h1>%s</h1>" % esc(data["show"]),
           '<div class="sub">Show report · %s → %s (%s, venue time)</div>' % (esc(when(t0, True)), esc(when(t1, True)), esc(tz))]
    if not data["samples"]:
        out.append('<p class="empty">Nothing was recorded in this time. History starts when Show Monitor v1.19 or newer runs; '
                   "pick a time when it was running.</p>")
    out.append('<div class="kpis">'
               '<div class="kpi"><b class="%s">%s</b><span>availability (all devices)</span></div>' % (cls(av), "%.2f %%" % av if av is not None else "–") +
               '<div class="kpi"><b>%d</b><span>devices monitored</span></div>' % len(devs) +
               '<div class="kpi"><b class="%s">%d</b><span>times a device went offline</span></div>' % ("bad" if any(i["kind"] == "offline" for i in inc) else "good",
                                                                                                     sum(1 for i in inc if i["kind"] == "offline")) +
               '<div class="kpi"><b>%s</b><span>total device downtime</span></div>' % esc(_rep_dur(data["downtime"])) +
               '<div class="kpi"><b>%s</b><span>longest outage</span></div></div>' % esc(_rep_dur(longest)))
    if data["first"] and (data["first"] - t0 > 900 or t1 - data["last"] > 900):
        out.append('<div class="sub">Recorded from %s to %s.</div>' % (esc(when(data["first"], True)), esc(when(data["last"], True))))
    out.append('<h2>Notes</h2><div class="notes" contenteditable="true" data-ph="Click here to add notes for the client before printing '
               '(what was fixed, changes made, recommendations)…"></div>')
    # devices
    out.append("<h2>Devices</h2>")
    if devs:
        out.append('<div class="tw"><table><thead><tr><th>Device</th><th class="hide-sm">Address</th><th class="n">Available</th><th class="n">Offline</th>'
                   '<th class="n hide-sm">Drops</th><th class="n hide-sm">No signal</th><th class="n hide-sm">Ping</th>'
                   '<th class="n hide-sm">Hottest</th><th style="width:28%%">%s → %s</th></tr></thead><tbody>' % (esc(when(t0)), esc(when(t1))))
        group = None
        for d in devs:
            if d["group"] != group:
                group = d["group"]
                out.append('<tr class="grp"><td colspan="9">%s</td></tr>' % esc(group or "Other"))
            hot = max([v for v in (d["cpu_temp_max"], d["gpu_temp_max"]) if v is not None], default=None)
            out.append("<tr><td>%s</td><td class='hide-sm'>%s</td><td class='n %s'>%s</td><td class='n'>%s</td><td class='n hide-sm'>%s</td>"
                       "<td class='n hide-sm'>%s</td><td class='n hide-sm'>%s</td><td class='n hide-sm'>%s</td><td><div class='strip'>%s</div></td></tr>" % (
                           esc(d["name"]), esc(d["host"]), cls(d["availability"]),
                           "%.2f %%" % d["availability"] if d["availability"] is not None else "–",
                           esc(_rep_dur(d["down"])) if d["down"] else "–", d["drops"] or "–",
                           esc(_rep_dur(d["nosig"])) if d["nosig"] else "–",
                           "%s ms" % d["ping"] if d["ping"] is not None else "–",
                           "%d °C" % round(hot) if hot is not None else "–",
                           "".join('<i class="c-%s"></i>' % ("z" if c == "-" else c) for c in d["strip"])))
        out.append("</tbody></table></div>")
        out.append('<div class="legend"><span><i class="c-u"></i>online</span><span><i class="c-w"></i>unstable</span><span><i class="c-d"></i>offline</span>'
                   '<span><i class="c-n"></i>no signal / audio / program</span><span><i class="c-s"></i>switched off / starting</span>'
                   '<span><i class="c-r"></i>maintenance</span><span><i class="c-p"></i>paused</span><span>blank = Show Monitor wasn\'t running</span></div>')
        out.append('<div class="legend">Available = time online ÷ time it should have been on (switched off, paused, starting and maintenance times don\'t count).</div>')
    else:
        out.append('<p class="empty">No devices recorded in this time.</p>')
    # incidents
    out.append("<h2>Incidents</h2>")
    if inc:
        out.append('<div class="tw"><table><thead><tr><th>Started</th><th>Device</th><th>What happened</th><th>Back</th><th class="n">Lasted</th></tr></thead><tbody>')
        for i in inc:
            out.append("<tr><td>%s</td><td>%s</td><td>%s%s</td><td>%s</td><td class='n'>%s</td></tr>" % (
                esc(when(i["start"])), esc(i["name"]), "<b>%s</b> · " % esc(i["kind"].upper()), esc(i["detail"]),
                esc(when(i["end"])) if i["end"] else "<span class='bad'>not back by the end</span>",
                esc(_rep_dur((i["end"] or t1) - i["start"]))))
        out.append("</tbody></table></div>")
    else:
        out.append('<p class="empty good">No device went offline and no signal was lost.</p>' if data["samples"] else '<p class="empty">–</p>')
    if data["maint"]:
        out.append('<h2>Maintenance / rehearsal</h2><div class="tw"><table><tbody>')
        for e in data["maint"]:
            out.append("<tr><td style='width:120px'>%s</td><td>%s</td></tr>" % (esc(when(e["ts"])), esc(e.get("detail") or "")))
        out.append("</tbody></table></div>")
    if data["notes"]:
        out.append('<h2>Warnings</h2><div class="tw"><table><tbody>')
        for e in data["notes"]:
            out.append("<tr><td style='width:120px'>%s</td><td style='width:200px'>%s</td><td>%s</td></tr>" % (
                esc(when(e["ts"])), esc(e.get("name") or ""), esc(e.get("detail") or "")))
        out.append("</tbody></table></div>")
    out.append('<div class="foot"><span>Made by Show Monitor v%s · checked every few seconds, recorded every minute</span><span>Printed %s</span></div>'
               % (APP_VERSION, esc(datetime.now().strftime("%d %b %Y %H:%M"))))
    out.append("</div></body></html>")
    return "".join(out)


# --------------------------------------------------------------------------- #
#  Network scan (ping sweep) - find what's alive so it can be added in one go
# --------------------------------------------------------------------------- #

_MAC_RE = re.compile(r"\b([0-9a-fA-F]{1,2}[:-]){5}[0-9a-fA-F]{1,2}\b")
_IP_RE = re.compile(r"\b(\d{1,3}(?:\.\d{1,3}){3})\b")


def parse_scan_target(text):
    """'192.168.1.0/24', '192.168.1.10-192.168.1.50', '192.168.1.10-50' or one IP."""
    text = str(text or "").strip().replace(" ", "")
    if not text:
        raise ValidationError("Enter a range to scan, e.g. 192.168.1.0/24")
    try:
        if "/" in text:
            net = ipaddress.ip_network(text, strict=False)
            if net.version != 4:
                raise ValidationError("Only IPv4 ranges can be scanned.")
            if net.num_addresses > MAX_SCAN_HOSTS + 2:
                raise ValidationError("That range is too big (max %d addresses). Try a /24, e.g. %s/24."
                                      % (MAX_SCAN_HOSTS, str(net.network_address)))
            hosts = list(net.hosts()) if net.num_addresses > 2 else list(net)
        elif "-" in text:
            first, last = text.split("-", 1)
            start = ipaddress.IPv4Address(first)
            if "." not in last:
                last = first.rsplit(".", 1)[0] + "." + last
            end = ipaddress.IPv4Address(last)
            if end < start:
                start, end = end, start
            count = int(end) - int(start) + 1
            if count > MAX_SCAN_HOSTS:
                raise ValidationError("That range is too big (max %d addresses)." % MAX_SCAN_HOSTS)
            hosts = [ipaddress.IPv4Address(int(start) + i) for i in range(count)]
        else:
            hosts = [ipaddress.IPv4Address(text)]
    except ValueError:
        raise ValidationError("Not a valid range. Examples: 192.168.1.0/24 or 192.168.1.10-50")
    return [str(h) for h in hosts]


def read_arp_table():
    """IP -> MAC from the OS neighbour table (filled in by the ping sweep)."""
    cmds = [["arp", "-a"]] if (IS_WINDOWS or IS_MAC) else [["ip", "neigh"], ["arp", "-an"]]
    kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
    table = {}
    for cmd in cmds:
        try:
            out = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                                 errors="replace", timeout=5, **kwargs).stdout or ""
        except (OSError, subprocess.TimeoutExpired):
            continue
        for line in out.splitlines():
            ip_m, mac_m = _IP_RE.search(line), _MAC_RE.search(line)
            if not (ip_m and mac_m):
                continue
            mac = ":".join(part.zfill(2) for part in re.split("[:-]", mac_m.group(0))).upper()
            if mac in ("FF:FF:FF:FF:FF:FF", "00:00:00:00:00:00"):
                continue
            table[ip_m.group(1)] = mac
        if table:
            break
    return table


# ---------- laptop network detection ----------

_SKIP_ADAPTER_RE = re.compile(r"(vEthernet|Loopback|VMware|VirtualBox|Hyper-V|WSL|Bluetooth|Teredo|isatap|docker|br-|veth|utun|awdl|llw|tailscale|ZeroTier)", re.I)
_net_cache = {"at": 0, "nets": []}


def _prefix_from_mask(mask):
    try:
        return sum(bin(int(p)).count("1") for p in mask.split("."))
    except ValueError:
        return 24


def _run_text(cmd, timeout=8):
    kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
    try:
        return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                              errors="replace", timeout=timeout, **kwargs).stdout or ""
    except (OSError, subprocess.TimeoutExpired):
        return ""


def _windows_networks():
    nets = []
    ps = ("Get-NetIPAddress -AddressFamily IPv4 | "
          "Select-Object IPAddress,PrefixLength,InterfaceAlias | ConvertTo-Json -Compress")
    out = _run_text(["powershell", "-NoProfile", "-NonInteractive", "-Command", ps], timeout=10).strip()
    if out:
        try:
            data = json.loads(out)
            for row in (data if isinstance(data, list) else [data]):
                nets.append((row.get("InterfaceAlias") or "", row.get("IPAddress"), int(row.get("PrefixLength") or 24)))
        except (ValueError, TypeError, AttributeError):
            nets = []
    if nets:
        return nets
    # Fallback: ipconfig (works in any Windows language: an IPv4 line, then a 255.x mask line)
    name, ip = "", None
    for line in _run_text(["ipconfig"]).splitlines():
        if line and not line[0].isspace() and line.rstrip().endswith(":"):
            name, ip = line.strip().rstrip(":"), None
            continue
        found = _IP_RE.findall(line)
        if not found:
            continue
        if "IPv4" in line or "IP Address" in line:
            ip = found[-1]
        elif ip and found[-1].startswith("255."):
            nets.append((name, ip, _prefix_from_mask(found[-1])))
            ip = None
    return nets


def _posix_networks():
    nets = []
    out = _run_text(["ip", "-o", "-4", "addr", "show"])
    for line in out.splitlines():
        m = re.search(r"^\d+:\s+(\S+)\s+inet\s+(\d+\.\d+\.\d+\.\d+)/(\d+)", line)
        if m:
            nets.append((m.group(1), m.group(2), int(m.group(3))))
    if nets:
        return nets
    name = ""
    for line in _run_text(["ifconfig"]).splitlines():
        if line and not line[0].isspace():
            name = line.split(":")[0].split()[0]
        m = re.search(r"inet (?:addr:)?(\d+\.\d+\.\d+\.\d+).*?(?:netmask|Mask:)\s*(0x[0-9a-fA-F]+|\d+\.\d+\.\d+\.\d+)", line)
        if m:
            mask = m.group(2)
            prefix = bin(int(mask, 16)).count("1") if mask.startswith("0x") else _prefix_from_mask(mask)
            nets.append((name, m.group(1), prefix))
    if nets:
        return nets
    try:  # last resort on Linux: ask the kernel directly
        import fcntl
        import struct as _st
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        for _, ifname in socket.if_nameindex():
            try:
                req = _st.pack("256s", ifname[:15].encode())
                ip = socket.inet_ntoa(fcntl.ioctl(s.fileno(), 0x8915, req)[20:24])     # SIOCGIFADDR
                mask = socket.inet_ntoa(fcntl.ioctl(s.fileno(), 0x891b, req)[20:24])   # SIOCGIFNETMASK
                nets.append((ifname, ip, _prefix_from_mask(mask)))
            except OSError:
                continue
        s.close()
    except (ImportError, OSError, AttributeError):
        pass
    return nets


def cached_networks():
    """For the 1-second dashboard poll: never blocks. Refreshes in the background when stale."""
    if time.time() - _net_cache["at"] > 30 and not _net_cache.get("refreshing"):
        _net_cache["refreshing"] = True

        def refresh():
            try:
                local_networks(max_age=0)
            finally:
                _net_cache["refreshing"] = False
        threading.Thread(target=refresh, daemon=True).start()
    return [dict(n) for n in _net_cache["nets"]]


def local_networks(max_age=30):
    """Every IPv4 network this computer is on: [{adapter, ip, prefix, cidr, kind, scan, note}]
    'scan' is the range the auto scan pings (or None, with a note saying why)."""
    if time.time() - _net_cache["at"] < max_age and _net_cache["nets"]:
        return [dict(n) for n in _net_cache["nets"]]
    raw = _windows_networks() if IS_WINDOWS else _posix_networks()
    result, seen = [], set()
    for adapter, ip, prefix in raw:
        try:
            addr = ipaddress.IPv4Address(ip)
            net = ipaddress.IPv4Network("%s/%d" % (ip, prefix), strict=False)
        except (ValueError, TypeError):
            continue
        if addr.is_loopback or ip in seen:
            continue
        seen.add(ip)
        item = {"adapter": adapter, "ip": ip, "prefix": prefix, "cidr": str(net), "kind": "lan", "scan": None, "note": ""}
        if addr.is_link_local:
            item["kind"] = "link-local"
            item["note"] = "Link-local (169.254.x.x, usual for Dante without DHCP). Found by listening for announcements."
        elif _SKIP_ADAPTER_RE.search(adapter or ""):
            item["kind"] = "virtual"
            item["note"] = "Virtual adapter, skipped."
        elif net.num_addresses <= MAX_SCAN_HOSTS + 2:
            item["scan"] = str(net)
        else:
            near = ipaddress.IPv4Network("%s/24" % ip, strict=False)
            item["scan"] = str(near)
            item["note"] = "Big network (/%d), so only %s around this laptop is pinged. Scan a wider range by hand if needed." % (prefix, near)
        result.append(item)
    _net_cache.update(at=time.time(), nets=result)
    return [dict(n) for n in result]


def ip_in_networks(ip, nets):
    try:
        addr = ipaddress.IPv4Address(ip)
    except ValueError:
        return False
    for n in nets:
        try:
            if addr in ipaddress.IPv4Network(n["cidr"]):
                return True
        except ValueError:
            continue
    return False


# ---------- mDNS / DNS-SD listening (finds gear that announces itself) ----------

MDNS_GROUP = "224.0.0.251"
MDNS_PORT = 5353
MDNS_SERVICES = {
    "_netaudio-arc._udp": "Dante", "_netaudio-cmc._udp": "Dante", "_netaudio-dbc._udp": "Dante",
    "_netaudio-chan._udp": "Dante", "_http._tcp": "Web UI", "_https._tcp": "Web UI",
    "_workstation._tcp": "Computer", "_smb._tcp": "Computer", "_device-info._tcp": "",
    "_ssh._tcp": "SSH", "_osc._udp": "OSC", "_airplay._tcp": "AirPlay", "_raop._tcp": "AirPlay",
    "_ipp._tcp": "Printer", "_printer._tcp": "Printer", "_ndi._tcp": "NDI", "_rtsp._tcp": "Video stream",
    "_companion-link._tcp": "Apple device", "_rfb._tcp": "Screen sharing", "_afpovertcp._tcp": "File sharing",
    "_sftp-ssh._tcp": "SSH", "_apple-mobdev2._tcp": "iPhone/iPad", "_googlecast._tcp": "Cast device",
}


def _dns_qname(name):
    out = b""
    for label in name.strip(".").split("."):
        raw = label.encode("utf-8")[:63]
        out += bytes([len(raw)]) + raw
    return out + b"\x00"


def build_mdns_query(names, qtype=12):
    """A multicast DNS query (PTR by default) for several names at once."""
    import struct
    header = struct.pack("!6H", 0, 0, len(names), 0, 0, 0)
    return header + b"".join(_dns_qname(n) + struct.pack("!HH", qtype, 1) for n in names)


def _read_dns_name(data, off):
    labels, end, jumps = [], None, 0
    while True:
        if off >= len(data):
            raise ValueError("name runs past packet")
        length = data[off]
        if length == 0:
            off += 1
            break
        if length & 0xC0 == 0xC0:
            if off + 1 >= len(data) or jumps > 20:
                raise ValueError("bad pointer")
            if end is None:
                end = off + 2
            off = ((length & 0x3F) << 8) | data[off + 1]
            jumps += 1
            continue
        off += 1
        labels.append(data[off:off + length].decode("utf-8", "replace"))
        off += length
    return ".".join(labels), (end if end is not None else off)


def parse_mdns_packet(data):
    """Return a list of (type, name, value) for A, PTR and SRV records."""
    import struct
    if len(data) < 12:
        return []
    qd, an, ns, ar = struct.unpack("!4H", data[4:12])
    off, records = 12, []
    try:
        for _ in range(qd):
            _, off = _read_dns_name(data, off)
            off += 4
        for _ in range(an + ns + ar):
            name, off = _read_dns_name(data, off)
            if off + 10 > len(data):
                break
            rtype, _rclass, _ttl, rdlen = struct.unpack("!HHIH", data[off:off + 10])
            off += 10
            rdata = off
            off += rdlen
            if off > len(data):
                break
            if rtype == 1 and rdlen == 4:
                records.append(("A", name, socket.inet_ntoa(data[rdata:rdata + 4])))
            elif rtype == 12:
                records.append(("PTR", name, _read_dns_name(data, rdata)[0]))
            elif rtype == 33 and rdlen >= 7:
                port = struct.unpack("!H", data[rdata + 4:rdata + 6])[0]
                records.append(("SRV", name, (_read_dns_name(data, rdata + 6)[0], port)))
            elif rtype == 16:
                strings, i = [], rdata
                while i < off:
                    ln = data[i]
                    strings.append(data[i + 1:i + 1 + ln].decode("utf-8", "replace"))
                    i += 1 + ln
                records.append(("TXT", name, strings))
    except (ValueError, IndexError, struct.error):
        pass
    return records


def _service_of(instance):
    """'FOH-Rio._netaudio-arc._udp.local' -> ('FOH-Rio', '_netaudio-arc._udp')"""
    parts = instance.split(".")
    for i in range(len(parts) - 2):
        if parts[i].startswith("_") and parts[i + 1] in ("_tcp", "_udp"):
            return ".".join(parts[:i]), parts[i] + "." + parts[i + 1]
    return instance, ""


def mdns_reverse(ips, interface_ips, wait=2.0):
    """Ask 'who is 192.168.1.23?' over mDNS. iPhones, iPads and Macs answer with their name
    (e.g. Boss-iPhone.local); Android phones and Windows PCs usually don't."""
    import select
    out = {}
    ips = [ip for ip in ips if not ip.startswith("127.")][:200]
    if not ips:
        return out
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        s.bind(("", 0))
        s.setblocking(False)
    except OSError:
        return out
    try:
        names = [".".join(reversed(ip.split("."))) + ".in-addr.arpa" for ip in ips]
        for i in range(0, len(names), 12):
            packet = build_mdns_query(names[i:i + 12])
            for iface in interface_ips or [None]:
                try:
                    if iface:
                        s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(iface))
                    s.sendto(packet, (MDNS_GROUP, MDNS_PORT))
                except OSError:
                    pass
        deadline = time.time() + wait
        while time.time() < deadline:
            try:
                ready, _, _ = select.select([s], [], [], 0.2)
            except (OSError, ValueError):
                break
            if not ready:
                continue
            try:
                data, _addr = s.recvfrom(9000)
            except OSError:
                continue
            for rtype, name, value in parse_mdns_packet(data):
                if rtype == "PTR" and name.lower().endswith(".in-addr.arpa"):
                    parts = name.split(".")[:4]
                    if len(parts) == 4:
                        ip = ".".join(reversed(parts))
                        host = value[:-6] if value.lower().endswith(".local") else value
                        out[ip] = host[:60]
    finally:
        s.close()
    return out


def mdns_discover(interface_ips, duration=4.0, cancelled=lambda: False):
    """Ask the network who's there via mDNS and listen. Works across IP ranges on the same
    physical network/VLAN, because answers are multicast to everyone on the link.
    Returns ({ip: {"names": set, "services": set, "dante": str}}, status_text)."""
    devices, status = {}, "ok"
    own = set(interface_ips)
    socks = []
    listener = None
    try:
        listener = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
        listener.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        if hasattr(socket, "SO_REUSEPORT"):
            try:
                listener.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
            except OSError:
                pass
        listener.bind(("", MDNS_PORT))
        joined = 0
        for ip in interface_ips or ["0.0.0.0"]:
            try:
                listener.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP,
                                    socket.inet_aton(MDNS_GROUP) + socket.inet_aton(ip))
                joined += 1
            except OSError:
                pass
        if not joined:
            listener.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP,
                                socket.inet_aton(MDNS_GROUP) + socket.inet_aton("0.0.0.0"))
        listener.setblocking(False)
        socks.append(listener)
    except OSError as exc:
        status = "limited (port 5353 busy: %s) - only devices in this laptop's range can answer" % exc
        if listener:
            listener.close()
        listener = None
    try:  # extra socket on a random port: devices answer it directly (same range only)
        oneshot = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
        oneshot.bind(("", 0))
        oneshot.setblocking(False)
        socks.append(oneshot)
    except OSError:
        oneshot = None
    if not socks:
        return devices, "unavailable"

    def send(names):
        packet = build_mdns_query(names)
        for ip in interface_ips or [None]:
            for s in (listener, oneshot):
                if s is None:
                    continue
                try:
                    if ip:
                        s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(ip))
                    s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 255)
                    s.sendto(packet, (MDNS_GROUP, MDNS_PORT))
                except OSError:
                    pass

    base = ["_services._dns-sd._udp.local"] + [t + ".local" for t in MDNS_SERVICES]
    queried = set(base)
    send(base[:9])
    send(base[9:])
    import select
    started, resent = time.time(), False
    while time.time() - started < duration and not cancelled():
        if not resent and time.time() - started > 1.2:
            # second round: repeat (packets get lost) + any service types we just learned about
            learned = set()
            for info in devices.values():
                learned |= info["types"]
            extra = [t + ".local" for t in learned if t + ".local" not in queried]
            queried |= set(extra)
            send(base[:9])
            send(base[9:] + extra[:20])
            insts = set()
            for info in devices.values():
                insts |= info["instances"]
            if insts:   # ask Macs for their model (MacBook... = laptop)
                packet = build_mdns_query([i + "._device-info._tcp.local" for i in sorted(insts)[:15]], qtype=16)
                for ip in interface_ips or [None]:
                    for sk in (listener, oneshot):
                        if sk is None:
                            continue
                        try:
                            if ip:
                                sk.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(ip))
                            sk.sendto(packet, (MDNS_GROUP, MDNS_PORT))
                        except OSError:
                            pass
            resent = True
        try:
            ready, _, _ = select.select(socks, [], [], 0.25)
        except (OSError, ValueError):
            break
        for s in ready:
            try:
                data, addr = s.recvfrom(9000)
            except OSError:
                continue
            records = parse_mdns_packet(data)
            if not records:
                continue
            a_records = {}
            for rtype, name, value in records:
                if rtype == "A":
                    a_records.setdefault(name.lower(), set()).add(value)
            src = addr[0]
            targets = {src}
            for ips in a_records.values():
                targets |= ips
            for ip in targets:
                if ip in own or ip.startswith("127."):
                    continue
                info = devices.setdefault(ip, {"names": set(), "instances": set(), "services": set(), "types": set(),
                                               "dante": "", "model": ""})
                for host, ips in a_records.items():
                    if ip in ips:
                        info["names"].add(host[:-6] if host.endswith(".local") else host)
                for rtype, name, value in records:
                    if rtype == "TXT" and "_device-info._tcp" in name.lower():
                        for kv in value:
                            if kv.lower().startswith("model="):
                                info["model"] = kv[6:][:60]
                    if rtype == "PTR":
                        if name.lower() == "_services._dns-sd._udp.local":
                            info["types"].add(value.lower().replace(".local", ""))
                            continue
                        inst, stype = _service_of(value)
                        stype = stype.lower()
                        if stype:
                            info["types"].add(stype)
                            label = MDNS_SERVICES.get(stype)
                            if label:
                                info["services"].add(label)
                            if stype == "_netaudio-arc._udp" and inst:
                                info["dante"] = inst
                            elif inst and label is not None:
                                info["instances"].add(inst)
                    elif rtype == "SRV":
                        inst, stype = _service_of(name)
                        stype = stype.lower()
                        if stype in MDNS_SERVICES and MDNS_SERVICES[stype]:
                            info["services"].add(MDNS_SERVICES[stype])
                        if stype == "_netaudio-arc._udp" and inst:
                            info["dante"] = inst
                        elif inst and stype in MDNS_SERVICES:
                            info["instances"].add(inst)
    for s in socks:
        try:
            s.close()
        except OSError:
            pass
    return devices, status


# --------------------------------------------------------------------------- #
#  Device identification - what kind of thing is at this IP? (auto, evidence-based)
# --------------------------------------------------------------------------- #

ID_PORTS = (22, 80, 135, 139, 443, 445, 548, 554, 3389, 5900, 8000, 8080, 8088, 9990, 9993, 53000, 3040)
WEB_PORTS = (80, 8080, 8088, 8000, 443)
# (label, kind, regex) matched against a web page's <title>, Server header and first part of the page.
WEB_SIGNS = [
    ("vMix", "software", r"<vmix>|vMix"),
    ("Bitfocus Companion", "software", r"(?i)bitfocus|<title>[^<]*companion"),
    ("Resolume", "media", r"(?i)resolume"),
    ("PIXERA", "media", r"(?i)pixera"),
    ("WATCHOUT", "media", r"(?i)watchout|dataton"),
    ("disguise", "media", r"(?i)\bdisguise\b"),
    ("Hippotizer", "media", r"(?i)hippotizer|green hippo"),
    ("Millumin", "media", r"(?i)millumin"),
    ("Hirender", "media", r"(?i)hirender"),
    ("Supermicro BMC", "bmc", r"(?i)supermicro"),
    ("Dell iDRAC", "bmc", r"iDRAC"),
    ("HPE iLO", "bmc", r"\biLO\b|Integrated Lights.Out"),
    ("IPMI / BMC", "bmc", r"\bIPMI\b|\bBMC\b"),
    ("NovaStar", "led", r"(?i)novastar"),
    ("PTZOptics", "camera", r"(?i)ptzoptics"),
    ("Panasonic PTZ", "camera", r"AW-(?:UE|HE|UN|UR)\d"),
    ("Sony camera", "camera", r"\b(?:SRG|BRC|FR7)-"),
    ("BirdDog", "camera", r"(?i)birddog"),
    ("Lumens", "camera", r"(?i)\blumens\b"),
    ("AVer", "camera", r"\bAVer\b"),
    ("Marshall", "camera", r"(?i)marshall"),
    ("Axis camera", "camera", r"\bAXIS\b"),
    ("Hikvision", "camera", r"(?i)hikvision"),
    ("Dahua", "camera", r"(?i)dahua"),
    ("IP camera", "camera", r"(?i)\bptz\b|ip ?camera|network camera"),
    ("Blackmagic", "video", r"(?i)blackmagic"),
    ("Q-SYS", "audio", r"Q-SYS"),
    ("Yamaha", "audio", r"YAMAHA"),
    ("NETGEAR", "network", r"NETGEAR"),
    ("Cisco", "network", r"\bCisco\b"),
    ("UniFi", "network", r"UniFi|Ubiquiti"),
    ("Windows web server", "windows", r"Microsoft-IIS|Microsoft-HTTPAPI"),
]
MEDIA_NAME_RE = re.compile(r"(pixera|watch ?out|resolume|disguise|(?<![a-z0-9])d3(?![a-z0-9])|hippo|hirender|millumin|qlab|"
                           r"media.?server|playback|(?<![a-z])vj(?![a-z]))", re.I)
SERVER_NAME_RE = re.compile(r"(super ?server|(?<![a-z])srv(?![a-z])|server)", re.I)
LAPTOP_NAME_RE = re.compile(r"(laptop|macbook|notebook)", re.I)
PHONE_NAME_RE = re.compile(r"(iphone|ipad|android|galaxy|pixel|oneplus|redmi|xiaomi|huawei|honor|oppo|vivo|realme|"
                           r"poco|nokia|motorola|(?<![a-z])moto|(?<![a-z])sm-[a-z]\d)", re.I)
VENDOR_HINTS = [
    (r"(?i)super ?micro", "server_hw"), (r"(?i)\bapple\b", "apple"), (r"(?i)audinate", "dante"),
    (r"(?i)dell|hewlett|hp inc|lenovo|asustek|micro-star|giga-?byte|intel corporate|liteon|azurewave|quanta|compal|wistron|pegatron", "pc_nic"),
    (r"(?i)yamaha|shure|sennheiser|allen ?& ?heath|music tribe|behringer|midas|digico|focusrite", "audio"),
    (r"(?i)epson|panasonic|barco|christie|\bnec\b|sony|optoma|benq|vivitek", "av"),
    (r"(?i)blackmagic", "video"), (r"(?i)novastar", "led"),
    (r"(?i)cisco|netgear|ubiquiti|tp-link|aruba|juniper|mikrotik|d-link|zyxel|luminex", "network"),
]
# Used only when no IEEE oui.csv is next to the program: a few prefixes that matter here.
BUILTIN_OUI = {"002590": "Super Micro Computer, Inc.", "0CC47A": "Super Micro Computer, Inc.",
               "AC1F6B": "Super Micro Computer, Inc.", "003048": "Super Micro Computer, Inc.",
               "001DC1": "Audinate Pty Ltd"}
_oui = {"loaded": False, "map": {}, "source": "built-in (small)"}


def oui_vendor(mac):
    """MAC -> manufacturer. Put the IEEE list (oui.csv or oui.txt) next to the program for full coverage."""
    if not mac:
        return ""
    if not _oui["loaded"]:
        _oui["loaded"] = True
        for fname in ("oui.csv", "oui.txt"):
            path = os.path.join(BASE_DIR, fname)
            if not os.path.exists(path):
                continue
            try:
                with open(path, encoding="utf-8", errors="replace") as fh:
                    if fname.endswith(".csv"):
                        for row in csv.reader(fh):
                            if len(row) >= 3 and re.fullmatch(r"[0-9A-Fa-f]{6}", row[1].strip()):
                                _oui["map"][row[1].strip().upper()] = row[2].strip()
                    else:
                        for line in fh:
                            m = re.match(r"^([0-9A-F]{2})-([0-9A-F]{2})-([0-9A-F]{2})\s+\(hex\)\s+(.+)$", line.strip(), re.I)
                            if m:
                                _oui["map"][(m.group(1) + m.group(2) + m.group(3)).upper()] = m.group(4).strip()
                if _oui["map"]:
                    _oui["source"] = fname
                    break
            except OSError:
                pass
    key = re.sub(r"[^0-9A-Fa-f]", "", mac)[:6].upper()
    return _oui["map"].get(key) or BUILTIN_OUI.get(key, "")


def mac_is_random(mac):
    """Locally administered (randomised) MAC - phones and laptops on Wi-Fi do this for privacy."""
    digits = re.sub(r"[^0-9A-Fa-f]", "", mac or "")
    return len(digits) == 12 and bool(int(digits[1], 16) & 0x2)


def _nb_name_query():
    import struct
    encoded = b"".join(bytes([0x41 + (c >> 4), 0x41 + (c & 0x0F)]) for c in b"*" + b"\x00" * 15)
    return struct.pack("!6H", 0x5eed, 0, 1, 0, 0, 0) + b"\x20" + encoded + b"\x00" + struct.pack("!HH", 0x21, 1)


def parse_nbstat(data):
    """NetBIOS node-status reply -> {'name', 'group', 'mac', 'file_server'} (what 'nbtstat -A' shows)."""
    import struct
    try:
        if len(data) < 57:
            return None
        off = 12
        if data[off] & 0xC0 == 0xC0:
            off += 2
        else:
            while data[off] != 0:
                off += data[off] + 1
            off += 1
        rtype, _cls, _ttl, _len = struct.unpack("!HHIH", data[off:off + 10])
        off += 10
        if rtype != 0x21:
            return None
        count = data[off]
        off += 1
        name, group, file_server = "", "", False
        for _ in range(count):
            entry = data[off:off + 18]
            off += 18
            if len(entry) < 18:
                break
            label = entry[:15].decode("latin-1", "replace").strip()
            suffix, flags = entry[15], struct.unpack("!H", entry[16:18])[0]
            is_group = bool(flags & 0x8000)
            if suffix == 0x00 and not is_group and not name:
                name = label
            elif suffix == 0x00 and is_group and not group:
                group = label
            elif suffix == 0x20:
                file_server = True
        mac = ""
        if off + 6 <= len(data) and any(data[off:off + 6]):
            mac = ":".join("%02X" % b for b in data[off:off + 6])
        return {"name": name, "group": group, "mac": mac, "file_server": file_server} if name else None
    except (IndexError, struct.error):
        return None


def _udp_sweep(ips, port, packet, wait, parse, extra_send=None):
    """Send one UDP packet to each IP and collect parsed replies by source IP."""
    import select
    out = {}
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.bind(("", 0))
        s.setblocking(False)
    except OSError:
        return out
    try:
        if extra_send:
            extra_send(s)
        for ip in ips:
            try:
                s.sendto(packet, (ip, port))
            except OSError:
                pass
        deadline = time.time() + wait
        while time.time() < deadline:
            try:
                ready, _, _ = select.select([s], [], [], 0.2)
            except (OSError, ValueError):
                break
            if not ready:
                continue
            try:
                data, addr = s.recvfrom(9000)
            except OSError:
                continue
            parsed = parse(data)
            if parsed:
                if isinstance(parsed, dict) and addr[0] in out and isinstance(out[addr[0]], dict):
                    merged = out[addr[0]]
                    for k, v in parsed.items():
                        if v and not merged.get(k):
                            merged[k] = v
                else:
                    out[addr[0]] = parsed
    finally:
        s.close()
    return out


def netbios_sweep(ips, wait=1.5):
    return _udp_sweep(ips, 137, _nb_name_query(), wait, parse_nbstat)


RMCP_PING = bytes([0x06, 0x00, 0xFF, 0x06, 0x00, 0x00, 0x11, 0xBE, 0x80, 0x00, 0x00, 0x00])


def rmcp_sweep(ips, wait=1.2):
    """IPMI/ASF presence ping (UDP 623): server management controllers (BMC) answer with a pong."""
    def parse(data):
        return {"bmc": True} if len(data) >= 9 and data[0] == 0x06 and data[3] == 0x06 and data[8] == 0x40 else None
    return _udp_sweep(ips, 623, RMCP_PING, wait, parse)


def ssdp_sweep(iface_ips, ips, wait=2.5):
    """UPnP discovery: Windows PCs (network discovery on), TVs, NAS, some AV gear answer with a SERVER line."""
    msg = ("M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: \"ssdp:discover\"\r\n"
           "MX: 2\r\nST: ssdp:all\r\n\r\n").encode()

    def multicast(s):
        try:
            s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 2)
        except OSError:
            pass
        for ip in iface_ips or [None]:
            try:
                if ip:
                    s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(ip))
                s.sendto(msg, ("239.255.255.250", 1900))
            except OSError:
                pass

    def parse(data):
        text = data.decode("utf-8", "replace")
        if not text.upper().startswith(("HTTP/1.1 200", "NOTIFY")):
            return None
        headers = {}
        for line in text.split("\r\n")[1:]:
            if ":" in line:
                k, v = line.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        return {"server": headers.get("server", "")[:120], "location": headers.get("location", "")[:300]}
    return _udp_sweep(list(ips)[:256], 1900, msg, wait, parse, extra_send=multicast)


def ssdp_describe(location, timeout=2.0):
    import html as _html
    if not location.lower().startswith("http://"):
        return {}
    try:
        body = _HTTP_OPENER.open(location, timeout=timeout).read(65536).decode("utf-8", "replace")
    except Exception:
        return {}

    def tag(t):
        m = re.search(r"<%s>\s*([^<]{1,120}?)\s*</%s>" % (t, t), body, re.I)
        return _html.unescape(m.group(1)) if m else ""
    return {"friendly": tag("friendlyName"), "maker": tag("manufacturer"), "model": tag("modelName")}


def web_fingerprint(ip, port, timeout=2.0):
    """Look at a device's web page: title, Server header and known product names."""
    import html as _html
    scheme = "https" if port == 443 else "http"
    path = "/api" if port == 8088 else "/"          # vMix serves its API at /api on 8088
    url = "%s://%s:%d%s" % (scheme, ip, port, path)
    try:
        resp = _HTTP_OPENER.open(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=timeout)
        code, headers, body = resp.getcode(), resp.headers, resp.read(65536)
    except urllib.error.HTTPError as exc:
        code, headers = exc.code, exc.headers
        try:
            body = exc.read(16384)
        except Exception:
            body = b""
    except Exception:
        return None
    text = body.decode("utf-8", "replace")
    m = re.search(r"<title[^>]*>(.*?)</title>", text, re.I | re.S)
    title = _html.unescape(re.sub(r"\s+", " ", m.group(1)).strip())[:100] if m else ""
    server = (headers.get("Server") if headers else "") or ""
    hay = " ".join([title, server, text[:6000]])
    signs = [(label, kind) for label, kind, rx in WEB_SIGNS if re.search(rx, hay)]
    return {"port": port, "title": title, "server": server[:80], "code": code, "signs": signs}


def grab_banner(ip, port, timeout=1.0):
    try:
        sock = socket.create_connection((ip, port), timeout=timeout)
    except OSError:
        return ""
    data = b""
    try:
        sock.settimeout(0.3)
        deadline = time.time() + timeout
        while time.time() < deadline and len(data) < 2048:
            try:
                chunk = sock.recv(1024)
            except socket.timeout:
                if data:
                    break
                continue
            if not chunk:
                break
            data += chunk
    except OSError:
        pass
    finally:
        try:
            sock.close()
        except OSError:
            pass
    return data.decode("utf-8", "replace")


def classify_device(item, ports, nb, ssdp, webs, banners, bmc_ping):
    """Turn the collected evidence into a type label. Writes kind/os/software/evidence/confidence."""
    ev, sw, tags = [], [], set()

    def note(text):
        if text and text not in ev:
            ev.append(text)

    if nb:
        tags.add("computer")
        item["netbios"] = nb["name"]
        note("Computer name %s%s" % (nb["name"], " · workgroup " + nb["group"] if nb.get("group") else ""))
        if nb.get("mac") and not item.get("mac"):
            item["mac"] = nb["mac"]
    if 445 in ports:
        tags.add("computer"); note("File sharing (SMB) open")
    if 135 in ports:
        tags.add("windows"); note("Windows RPC open")
    if 3389 in ports:
        tags |= {"windows", "computer"}; note("Remote Desktop open")
    if 548 in ports:
        tags |= {"mac", "computer"}; note("Mac file sharing open")
    if 5900 in ports:
        tags.add("computer"); note("Screen sharing (VNC) open")
    ssh = (banners.get(22) or "").strip()
    if ssh.startswith("SSH-"):
        line = ssh.splitlines()[0][:60]
        note("SSH: " + line)
        if "Windows" in line:
            tags |= {"windows", "computer"}
        elif re.search(r"(?i)ubuntu|debian|raspbian|centos|fedora|red ?hat", line):
            tags.add("linux")
        else:
            tags.add("ssh")
    if re.search(r"(?i)protocol preamble|videohub", banners.get(9990) or ""):
        tags.add("video"); sw.append("Blackmagic Videohub"); note("Videohub protocol on port 9990")
    if re.search(r"(?i)connection info|hyperdeck", banners.get(9993) or ""):
        tags.add("video"); sw.append("Blackmagic HyperDeck"); note("HyperDeck protocol on port 9993")
    if 554 in ports:
        tags.add("rtsp"); note("RTSP video stream (554) open")
    if 53000 in ports:
        tags.add("media_maybe"); sw.append("QLab?"); note("Port 53000 open (QLab uses it)")
    if 3040 in ports:
        tags.add("media_maybe"); sw.append("WATCHOUT?"); note("Port 3040 open (WATCHOUT displays use it)")
    for w in webs:
        note("Web page on port %d: %s" % (w["port"], w["title"] or w["server"] or "HTTP %d" % w["code"]))
        for label, kind in w["signs"]:
            if kind == "media":
                tags |= {"media", "computer"}
            elif kind == "software":
                tags.add("computer")
            elif kind == "windows":
                tags.add("windows")
                continue
            else:
                tags.add(kind)
            if label not in sw:
                sw.append(label)
    if bmc_ping:
        tags.add("bmc"); note("Answers IPMI (server management)")
    if ssdp:
        srv = ssdp.get("server") or ""
        if srv:
            note("UPnP: " + srv[:70])
            if "Windows" in srv:
                tags |= {"windows", "computer"}
        desc = ssdp.get("desc") or {}
        made = " ".join(x for x in (desc.get("maker"), desc.get("model")) if x)
        if made:
            note("UPnP device: " + made)
            for rx, tag in VENDOR_HINTS:
                if re.search(rx, made):
                    tags.add(tag)
        if desc.get("friendly") and not item.get("name"):
            item["upnp_name"] = desc["friendly"]
    model = item.get("model") or ""
    if model:
        note("Model: " + model)
        if re.match(r"(?i)macbook", model):
            tags |= {"laptop", "mac", "computer"}
        elif re.match(r"(?i)(imac|macmini|macpro|mac\d)", model):
            tags |= {"mac", "computer"}
        elif re.match(r"(?i)(iphone|ipad|ipod|appletv|audioaccessory)", model):
            tags.add("apple_mobile")
    services = item.get("services") or []
    if "Computer" in services or "Screen sharing" in services or "File sharing" in services:
        tags.add("computer")
    if "Apple device" in services:
        tags.add("apple")
    if "NDI" in services:
        tags.add("media_maybe"); note("Sends NDI video")
    if "Dante" in services:
        tags.add("dante")
    if "Projector (PJLink)" in services:
        tags.add("projector")
    if "Printer" in services:
        tags.add("printer")
    vendor = oui_vendor(item.get("mac") or "")
    if vendor:
        item["vendor"] = vendor
        note("Network card made by " + vendor)
        for rx, tag in VENDOR_HINTS:
            if re.search(rx, vendor):
                tags.add(tag)
    elif mac_is_random(item.get("mac")):
        tags.add("random_mac"); note("Randomised MAC (Wi-Fi privacy, usually a laptop or phone)")
    ttl = item.get("ttl")
    if ttl:
        if 64 < ttl <= 128:
            tags.add("ttl128"); note("Ping TTL %d (typical of Windows)" % ttl)
        elif ttl <= 64:
            tags.add("ttl64")
        else:
            tags.add("ttl255")
    viewer = VIEWERS.get(item["ip"])
    if viewer:
        what, ua_os = describe_user_agent(viewer.get("ua"))
        if what:
            note("Opened the dashboard: " + what)
            if ua_os in ("iOS", "Android"):
                tags.add("phone_ua")
                item["phone_model"] = what
            if ua_os == "Windows":
                tags |= {"windows", "computer"}
            if ua_os == "macOS":
                tags |= {"mac", "computer"}
            item["ua_os"] = ua_os
    if item.get("mdns_name"):
        note("Answers to its name over Bonjour: %s.local" % item["mdns_name"])
        tags.add("mdns_name")
    if "iPhone/iPad" in services:
        tags.add("apple_mobile")
    if "Cast device" in services:
        tags.add("cast")
    names = " ".join(x for x in (item.get("name"), item.get("hostname"), item.get("netbios"), item.get("upnp_name"),
                                 item.get("mdns_name")) if x)
    pm = PHONE_NAME_RE.search(names)
    if pm:
        tags.add("phone_name"); note("Name says phone/tablet (\"%s\")" % pm.group(1))
    if re.search(r"(?i)(^|\s)LAPTOP-", names):
        tags.add("laptop"); note("Windows default laptop name (LAPTOP-…)")
    elif LAPTOP_NAME_RE.search(names):
        tags.add("laptop_name"); note("Name says laptop")
    if re.search(r"(?i)(^|\s)DESKTOP-", names):
        tags.add("desktop_name"); note("Windows default PC name (DESKTOP-…)")
    m = MEDIA_NAME_RE.search(names)
    if m:
        tags.add("media_name"); note("Name contains \"%s\"" % m.group(1))
    if SERVER_NAME_RE.search(names):
        tags.add("server_name")

    computer = bool(tags & {"computer", "windows", "mac"})
    phone_os = ""
    if "apple_mobile" in tags or re.search(r"(?i)iphone|ipad", names) or item.get("ua_os") == "iOS":
        phone_os = "iOS"
    elif re.search(r"(?i)android|galaxy|pixel|oneplus|redmi|xiaomi|huawei|honor|oppo|vivo|realme|poco|(?<![a-z])sm-[a-z]\d", names) \
            or item.get("ua_os") == "Android":
        phone_os = "Android"
    quiet = not ports and not nb and not webs and not (ssdp or {}).get("server")
    kind, conf = "", ""
    if "bmc" in tags:
        kind, conf = "Server management (BMC)", "high"
    elif "media" in tags:
        kind, conf = "Media server", "high"
    elif ("apple_mobile" in tags or "phone_ua" in tags or ("phone_name" in tags and not computer)):
        kind = "Phone / tablet"
        conf = "high" if ("apple_mobile" in tags or "phone_ua" in tags) else "medium"
        if item.get("phone_model"):
            item["model"] = item.get("model") or item["phone_model"]
    elif "random_mac" in tags and "ttl64" in tags and quiet and not computer:
        if "mdns_name" in tags or "apple" in tags:
            kind, conf, phone_os = "Phone / tablet", "medium", "iOS"
            note("Private Wi-Fi address + answers Bonjour, like an iPhone/iPad")
        else:
            kind, conf, phone_os = "Phone / tablet", "low", "Android"
            note("Private Wi-Fi address, no open ports, no Bonjour: usually an Android phone")
    elif "media_name" in tags and (computer or "linux" in tags):
        kind, conf = "Media server", "medium"
    elif "media_maybe" in tags and computer:
        kind, conf = "Media server", "low"
    elif "laptop" in tags and (computer or "pc_nic" in tags or "random_mac" in tags):
        kind, conf = "Laptop", "high" if ("mac" in tags or nb) else "medium"
    elif "laptop" in tags or ("laptop_name" in tags and computer):
        kind, conf = "Laptop", "medium"
    elif "server_hw" in tags:
        kind, conf = "Server", "medium"
    elif "server_name" in tags and computer:
        kind, conf = "Server", "low"
    elif computer:
        kind = "Computer"
        conf = "high" if (nb or "windows" in tags or "mac" in tags) else "medium"
    elif "media_name" in tags:
        kind, conf = "Media server", "low"
    elif "camera" in tags or ("rtsp" in tags and not computer):
        kind, conf = "Camera", "high" if "camera" in tags else "medium"
    elif "projector" in tags:
        kind, conf = "Projector / display", "high"
    elif "dante" in tags:
        kind, conf = "Dante device", "high"
    elif "video" in tags:
        kind, conf = "Video device", "high"
    elif "led" in tags:
        kind, conf = "LED processor", "medium"
    elif "audio" in tags:
        kind, conf = "Audio device", "medium"
    elif "av" in tags:
        kind, conf = "AV device", "low"
    elif "network" in tags:
        kind, conf = "Network device", "medium"
    elif "printer" in tags:
        kind, conf = "Printer", "high"
    elif "cast" in tags:
        kind, conf = "TV / cast device", "medium"
    elif "random_mac" in tags:
        kind, conf = "Phone or laptop (Wi-Fi)", "low"
    elif "apple" in tags:
        kind, conf = "Apple device", "medium"
    elif tags & {"linux", "ssh"}:
        kind, conf = "Linux / embedded device", "low"
    os_name = "Windows" if "windows" in tags else "macOS" if "mac" in tags else "Linux" if "linux" in tags else ""
    if kind == "Phone / tablet":
        os_name = phone_os or os_name
    if kind in ("Computer", "Laptop", "Server", "Media server") and not os_name and nb:
        os_name = "Windows"
    # put the evidence that decided the type first
    keys = {"Media server": ("Name contains", "Web page", "Port 53000", "Port 3040", "NDI"),
            "Phone / tablet": ("dashboard", "phone", "Model", "Bonjour", "Private Wi-Fi"),
            "Laptop": ("laptop", "Model"), "Server": ("Network card made by", "Name"),
            "Server management (BMC)": ("IPMI", "Web page"), "Computer": ("Computer name", "Remote Desktop", "UPnP", "Mac")}.get(kind, ())
    ev.sort(key=lambda e: 0 if any(k.lower() in e.lower() for k in keys) else 1)
    item.update({"kind": kind, "os": os_name, "software": sw, "evidence": ev[:8], "confidence": conf})
    return item


def identify_devices(items, nets, pool, cancelled=lambda: False, cache=None):
    """Probe every reachable found device and label it. Re-uses recent results from 'cache'."""
    from concurrent.futures import wait
    cache = cache if cache is not None else {}
    now = time.time()
    reach = [it for it in items if (it.get("latency") is not None or ip_in_networks(it["ip"], nets))
             and not it.get("is_self")]
    todo = []
    for it in reach:
        hit = cache.get(it["ip"])
        if hit and now - hit["at"] < 1800 and (not it.get("mac") or hit.get("mac") in ("", it.get("mac"))):
            for k in ("kind", "os", "software", "evidence", "confidence", "netbios", "vendor", "upnp_name", "mdns_name", "model"):
                if k in hit["data"]:
                    it[k] = hit["data"][k]
            if hit["data"].get("mac") and not it.get("mac"):
                it["mac"] = hit["data"]["mac"]
        else:
            todo.append(it)
    ips = [it["ip"] for it in todo][:128]
    results = {"nb": {}, "ssdp": {}, "bmc": {}}
    iface_ips = [n["ip"] for n in nets if n.get("kind") != "virtual"]

    def run_nb():
        results["nb"] = netbios_sweep(ips)

    def run_ssdp():
        results["ssdp"] = ssdp_sweep(iface_ips, ips)

    def run_bmc():
        results["bmc"] = rmcp_sweep(ips)

    def run_rev():
        results["rev"] = mdns_reverse([it["ip"] for it in todo if not it.get("name")], iface_ips)
    results["rev"] = {}
    threads = [threading.Thread(target=f, daemon=True) for f in (run_nb, run_ssdp, run_bmc, run_rev)] if ips else []
    for t in threads:
        t.start()
    open_ports = {ip: set() for ip in ips}

    def probe(ip, port):
        if cancelled():
            return
        if tcp_once(ip, port, 350) is not None:
            open_ports[ip].add(port)
    futures = [pool.submit(probe, ip, port) for ip in ips for port in ID_PORTS]
    wait(futures, timeout=12)
    webs, banners = {ip: [] for ip in ips}, {ip: {} for ip in ips}

    def fp(ip, port):
        res = web_fingerprint(ip, port)
        if res:
            webs[ip].append(res)

    def bn(ip, port):
        banners[ip][port] = grab_banner(ip, port)
    futures = []
    for ip in ips:
        for port in [p for p in WEB_PORTS if p in open_ports[ip]][:3]:
            futures.append(pool.submit(fp, ip, port))
        for port in (22, 9990, 9993):
            if port in open_ports[ip]:
                futures.append(pool.submit(bn, ip, port))
    if futures and not cancelled():
        wait(futures, timeout=8)
    for t in threads:
        t.join(4)
    ssdp = results["ssdp"]
    describe = [(ip, info["location"]) for ip, info in ssdp.items() if info.get("location")][:40]
    desc_futures = {ip: pool.submit(ssdp_describe, loc) for ip, loc in describe}
    if desc_futures:
        wait(list(desc_futures.values()), timeout=4)
    for ip, fut in desc_futures.items():
        if fut.done():
            try:
                ssdp[ip]["desc"] = fut.result()
            except Exception:
                pass
    for it in todo:
        ip = it["ip"]
        if results["rev"].get(ip):
            it["mdns_name"] = results["rev"][ip]
        classify_device(it, open_ports.get(ip, set()), results["nb"].get(ip), ssdp.get(ip),
                        webs.get(ip, []), banners.get(ip, {}), bool(results["bmc"].get(ip)))
        cache[ip] = {"at": now, "mac": it.get("mac", ""),
                     "data": {k: it.get(k) for k in ("kind", "os", "software", "evidence", "confidence",
                                                      "netbios", "vendor", "upnp_name", "mac", "mdns_name", "model")}}
    for it in items:   # devices only heard by announcement (other IP range): classify from what we have
        if "kind" not in it:
            classify_device(it, set(), None, None, [], {}, False)
    return items


# ---------- scanner ----------

class Scanner(object):
    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.pool = ThreadPoolExecutor(max_workers=64)  # separate from monitoring
        self.probe_pool = ThreadPoolExecutor(max_workers=128)
        self.job = None
        self.id_cache = {}
        self.new_devices = {}     # ip -> what auto-detect found that isn't in the device list
        threading.Thread(target=self._watch_loop, name="auto-detect", daemon=True).start()

    def _watch_loop(self):
        """Auto-detect: scan + identify every network in the background, so new laptops, media
        servers etc. show up on the dashboard by themselves."""
        time.sleep(8)
        last = 0
        while not self.monitor.stop_flag.is_set():
            settings = self.monitor.settings
            if settings.get("watch_new", True) and time.time() - last >= settings.get("watch_minutes", 5) * 60:
                with self.lock:
                    busy = bool(self.job and self.job["running"])
                if not busy:
                    try:
                        self.start(mode="auto", listen=True, identify=True, background=True)
                        last = time.time()
                    except ValidationError:
                        pass
            time.sleep(5)

    def _update_new_devices(self, job):
        with self.monitor.lock:
            hosts = set(d["host"] for d in self.monitor.devices)
            ignored = set(self.monitor.ignored_ips)
        own = set(n["ip"] for n in job.get("networks") or [])
        t = now_ts()
        with self.lock:
            for f in job["found"]:
                ip = f["ip"]
                if ip in own or ip in hosts or ip in ignored:
                    self.new_devices.pop(ip, None)
                    continue
                entry = self.new_devices.setdefault(ip, {"ip": ip, "first_seen": t})
                entry.update({"last_seen": t, "name": f.get("name") or f.get("hostname") or f.get("netbios") or "",
                              "kind": f.get("kind", ""), "os": f.get("os", ""), "software": f.get("software", []),
                              "reachable": f.get("latency") is not None or ip_in_networks(ip, job.get("networks") or [])})

    def new_devices_list(self):
        with self.monitor.lock:
            hosts = set(d["host"] for d in self.monitor.devices)
            ignored = set(self.monitor.ignored_ips)
        order = ["Media server", "Server", "Laptop", "Computer", "Server management (BMC)", "Projector / display"]
        with self.lock:
            items = [dict(v) for ip, v in self.new_devices.items() if ip not in hosts and ip not in ignored]
        items.sort(key=lambda x: (order.index(x["kind"]) if x["kind"] in order else 99, x["ip"]))
        return items[:100]

    def dismiss(self, ips=None):
        with self.lock:
            ips = list(self.new_devices) if not ips else [str(i) for i in ips]
            for ip in ips:
                self.new_devices.pop(ip, None)
        with self.monitor.lock:
            self.monitor.ignored_ips |= set(ips)
            self.monitor.save()
        return len(ips)

    def start(self, target=None, timeout_ms=500, mode="range", listen=True, identify=True, background=False):
        try:
            timeout_ms = min(3000, max(100, int(timeout_ms)))
        except (TypeError, ValueError):
            timeout_ms = 500
        hosts = None
        if mode != "auto":
            hosts = parse_scan_target(target)  # validate before starting
        if not background:   # a scan you ask for wins over a background auto-detect
            with self.lock:
                bg = self.job if (self.job and self.job["running"] and self.job.get("background")) else None
                if bg:
                    bg["cancelled"] = True
            for _ in range(40):
                if not bg or not bg["running"]:
                    break
                time.sleep(0.1)
        with self.lock:
            if self.job and self.job["running"]:
                raise ValidationError("A scan is already running - results in a few seconds.")
            self.job = {"mode": mode, "target": target if mode != "auto" else "all networks", "ranges": [],
                        "total": len(hosts or []), "done": 0, "found": [], "running": True, "cancelled": False,
                        "started": now_ts(), "finished": None, "stage": "preparing",
                        "listen": bool(listen), "listen_status": "", "networks": [],
                        "identify": bool(identify), "background": bool(background)}
            job = self.job
        threading.Thread(target=self._run, args=(job, hosts, timeout_ms), daemon=True).start()
        return self.status()

    def cancel(self):
        with self.lock:
            if self.job and self.job["running"]:
                self.job["cancelled"] = True

    def _item(self, job, index, ip):
        item = index.get(ip)
        if item is None:
            item = {"ip": ip, "latency": None, "hostname": "", "name": "", "mac": "", "services": [], "via": []}
            index[ip] = item
            job["found"].append(item)
        return item

    def _run(self, job, hosts, timeout_ms):
        index = {}
        try:
            nets = local_networks()
            with self.lock:
                job["networks"] = nets
            if job["mode"] == "auto":
                plan, seen = [], set()
                for n in nets:
                    if n["scan"] and n["scan"] not in seen:
                        seen.add(n["scan"])
                        plan.append(n["scan"])
                hosts, uniq = [], set()
                for cidr in plan:
                    for h in ipaddress.IPv4Network(cidr).hosts():
                        h = str(h)
                        if h not in uniq:
                            uniq.add(h)
                            hosts.append(h)
                hosts = hosts[:MAX_SCAN_HOSTS * 4]
                with self.lock:
                    job["ranges"] = plan
                    job["total"] = len(hosts)
            else:
                with self.lock:
                    job["ranges"] = [job["target"]]

            # listen for announcements while the ping sweep runs
            listen_result = {}
            listener = None
            if job["listen"]:
                iface_ips = [n["ip"] for n in nets if n["kind"] != "virtual"]

                def do_listen():
                    found, status = mdns_discover(iface_ips, duration=4.0, cancelled=lambda: job["cancelled"])
                    listen_result["found"], listen_result["status"] = found, status
                listener = threading.Thread(target=do_listen, daemon=True)
                listener.start()
                with self.lock:
                    job["listen_status"] = "listening"

            with self.lock:
                job["stage"] = "ping"

            def probe(ip):
                if job["cancelled"]:
                    return ip, (None, None)
                return ip, ping_once(ip, timeout_ms, want_ttl=True)

            for ip, (latency, ttl) in self.pool.map(probe, hosts or []):
                with self.lock:
                    job["done"] += 1
                    if latency is not None:
                        item = self._item(job, index, ip)
                        item["latency"] = round(latency, 2)
                        item["ttl"] = ttl
                        item["via"].append("ping")

            if listener:
                listener.join(6)
                with self.lock:
                    job["listen_status"] = listen_result.get("status", "no answer")
                    own = set(n["ip"] for n in nets)
                    for ip, info in (listen_result.get("found") or {}).items():
                        if ip in own:
                            continue
                        item = self._item(job, index, ip)
                        if "mdns" not in item["via"]:
                            item["via"].append("mdns")
                        item["services"] = sorted(info["services"])
                        instances = sorted(info.get("instances") or [], key=len)
                        names = sorted(info["names"], key=len)
                        item["name"] = info["dante"] or (instances[0] if instances else "") or (names[0] if names else "")
                        if info.get("model"):
                            item["model"] = info["model"]

            if index and not job["cancelled"]:
                with self.lock:
                    job["stage"] = "names"
                items = list(index.values())

                def lookup(item):
                    if item["name"]:
                        return
                    try:
                        name = socket.gethostbyaddr(item["ip"])[0]
                        if name and name != item["ip"]:
                            item["hostname"] = name[:-6] if name.endswith(".local") else name.split(".")[0]
                    except (OSError, UnicodeError):
                        pass
                def probe_pj(item):
                    found = pjlink_probe(item["ip"])
                    if found:
                        item["pjlink"] = True
                        if "Projector (PJLink)" not in item["services"]:
                            item["services"] = item["services"] + ["Projector (PJLink)"]
                        if found.get("name") and not item["name"]:
                            item["name"] = found["name"]
                futures = [self.pool.submit(lookup, it) for it in items]
                futures += [self.pool.submit(probe_pj, it) for it in items if it.get("latency") is not None]
                from concurrent.futures import wait
                wait(futures, timeout=6)  # don't let slow reverse-DNS hold the result
                arp = read_arp_table()
                own = set(n["ip"] for n in nets)
                with self.lock:
                    for it in items:
                        it["mac"] = arp.get(it["ip"], "")
                        it["is_self"] = it["ip"] in own
                if job.get("identify") and not job["cancelled"]:
                    with self.lock:
                        job["stage"] = "identify"
                    identify_devices(items, nets, self.probe_pool, cancelled=lambda: job["cancelled"], cache=self.id_cache)
        except Exception as exc:  # never crash the server because of a scan
            safe_print("! scan error:", exc)
        finally:
            if not job["cancelled"]:
                try:
                    self._update_new_devices(job)
                except Exception as exc:
                    safe_print("! auto-detect error:", exc)
            with self.lock:
                job["running"] = False
                job["stage"] = "done"
                job["finished"] = now_ts()

    def status(self):
        job = None
        with self.lock:
            if self.job:
                job = dict(self.job)
                job["found"] = [dict(f) for f in self.job["found"]]
        if job is None:
            return {"running": False, "total": 0, "done": 0, "found": [], "networks": local_networks(), "ranges": []}
        nets = job.get("networks") or local_networks()
        job["networks"] = nets
        own = set(n["ip"] for n in nets)
        with self.monitor.lock:
            for f in job["found"]:
                match = next((d for d in self.monitor.devices if d["host"] == f["ip"]), None)
                f["monitored_as"] = match["name"] if match else ""
                f["reachable"] = f.get("latency") is not None or ip_in_networks(f["ip"], nets)
                f["is_self"] = f["ip"] in own
                f["display"] = f.get("name") or f.get("hostname") or f.get("netbios") or f.get("upnp_name") or f.get("mdns_name") or ""
        job["found"].sort(key=lambda f: tuple(int(p) for p in f["ip"].split(".")))
        return job


# --------------------------------------------------------------------------- #
#  HTTP server
# --------------------------------------------------------------------------- #

_ip_cache = {"at": 0, "ips": []}
VIEWERS = {}   # ip -> {"ua": browser string, "seen": time} for devices that open the dashboard


def describe_user_agent(ua):
    """Browser string -> ('iPhone', 'iOS') / ('Android phone SM-S918B', 'Android') / ('', '')"""
    ua = ua or ""
    if "iPhone" in ua:
        return "iPhone", "iOS"
    if "iPad" in ua:
        return "iPad", "iOS"
    if "Android" in ua:
        m = re.search(r"Android [\d.]+; (?:[a-z]{2}-[a-z]{2}; )?([^;)]+?)(?: Build|\))", ua)
        model = m.group(1).strip() if m else ""
        if model.upper() == "K":      # newer Chrome hides the model
            model = ""
        kind = "Android tablet" if "Mobile" not in ua else "Android phone"
        return (kind + (" " + model if model else "")), "Android"
    if "Macintosh" in ua:
        return "Mac", "macOS"
    if "Windows" in ua:
        return "Windows PC", "Windows"
    return "", ""


def local_ipv4_addresses():
    """All IPv4 addresses of this machine (cached for 15 s)."""
    if time.time() - _ip_cache["at"] < 15:
        return list(_ip_cache["ips"])
    ips = _local_ipv4_addresses()
    _ip_cache.update(at=time.time(), ips=ips)
    return list(ips)


def _local_ipv4_addresses():
    found = set()
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            found.add(info[4][0])
    except OSError:
        pass
    for probe in ("10.255.255.255", "192.168.255.255", "172.31.255.255"):
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect((probe, 1))
            found.add(s.getsockname()[0])
            s.close()
        except OSError:
            pass
    result = []
    for ip in found:
        try:
            addr = ipaddress.ip_address(ip)
        except ValueError:
            continue
        if not addr.is_loopback and not addr.is_link_local and not addr.is_unspecified:
            result.append(ip)
    return sorted(result, key=lambda x: tuple(int(p) for p in x.split(".")))



# --------------------------------------------------------------------------- #
#  Remote site: alerts (Telegram / email), daily report, watchdog heartbeat,
#  power schedule. Everything here goes OUT over the venue's internet, so it
#  works without the VPN.
# --------------------------------------------------------------------------- #

TELEGRAM_API = os.environ.get("SHOWMON_TELEGRAM_API", "https://api.telegram.org")
ALERT_DEFAULTS = {
    "enabled": False,
    "telegram_token": "", "telegram_chats": "",
    "ntfy_server": "https://ntfy.sh", "ntfy_topic": "", "ntfy_token": "",
    "email_enabled": False, "smtp_host": "", "smtp_port": 587, "smtp_security": "starttls",
    "smtp_user": "", "smtp_password": "", "email_from": "", "email_to": "",
    "critical_only": False, "send_recovery": True, "send_signal": True, "send_info": True, "send_schedule": True,
    "batch_seconds": 20, "mute_until": 0, "alert_after_s": 0,
    "report_enabled": False, "report_times": "09:00",
    "showreport_enabled": False, "showreport_time": "18:00", "showreport_hours": 24,
    "heartbeat_url": "", "heartbeat_minutes": 5,
}
ALERT_SECRETS = ("telegram_token", "smtp_password", "ntfy_token")
WEEKDAYS = ("Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun")


def clean_alerts(data, current):
    out = dict(current)
    for key, default in ALERT_DEFAULTS.items():
        if key not in data or key in ("mute_until",):
            continue
        value = data[key]
        if key in ALERT_SECRETS:
            if value not in (None, ""):
                out[key] = str(value).strip()[:300]
            continue
        if isinstance(default, bool):
            out[key] = bool(value)
        elif isinstance(default, int):
            try:
                out[key] = int(value)
            except (TypeError, ValueError):
                raise ValidationError("Invalid value for %s." % key)
        else:
            out[key] = str(value or "").strip()[:500]
    for key in ALERT_SECRETS:
        if data.get("clear_" + key):
            out[key] = ""
    out["smtp_port"] = min(65535, max(1, out["smtp_port"]))
    out["batch_seconds"] = min(300, max(5, out["batch_seconds"]))
    out["alert_after_s"] = min(900, max(0, out["alert_after_s"]))
    out["heartbeat_minutes"] = min(60, max(1, out["heartbeat_minutes"]))
    if out["smtp_security"] not in ("starttls", "ssl", "none"):
        out["smtp_security"] = "starttls"
    chats = [c.strip() for c in re.split(r"[,\s]+", out["telegram_chats"]) if c.strip()]
    for c in chats:
        if not re.fullmatch(r"-?\d{3,20}|@[A-Za-z0-9_]{4,40}", c):
            raise ValidationError("Telegram chat ID \"%s\" doesn't look right (numbers, e.g. 123456789 or -100123...)." % c)
    out["telegram_chats"] = ", ".join(chats)
    if out["telegram_token"] and not re.fullmatch(r"\d{5,15}:[\w-]{20,80}", out["telegram_token"]):
        raise ValidationError("That doesn't look like a Telegram bot token (it looks like 123456789:ABC-def...).")
    parse_times(out["report_times"])     # raises if bad
    try:
        one = len(parse_times(out["showreport_time"])) == 1
    except ValidationError:
        one = False
    if not one:
        raise ValidationError("Show report: one time, like 18:00 (24-hour).")
    out["showreport_time"] = parse_times(out["showreport_time"])[0]
    out["showreport_hours"] = min(72, max(1, out["showreport_hours"]))
    out["ntfy_server"] = (out["ntfy_server"] or "https://ntfy.sh").rstrip("/")
    if not re.match(r"^https?://[^\s/]+", out["ntfy_server"]):
        raise ValidationError("The ntfy server must look like https://ntfy.sh")
    if out["ntfy_topic"]:
        if not re.fullmatch(r"[A-Za-z0-9_-]{1,64}", out["ntfy_topic"]):
            raise ValidationError("ntfy topic: only letters, numbers, - and _ (max 64).")
        if len(out["ntfy_topic"]) < 10 and "ntfy.sh" in out["ntfy_server"]:
            raise ValidationError("Use a longer ntfy topic (10+ characters, press Random): on ntfy.sh the topic name is the password.")
    if out["heartbeat_url"] and not re.match(r"^https?://", out["heartbeat_url"]):
        raise ValidationError("The watchdog URL must start with https://")
    return out


def parse_times(text):
    out = []
    for part in re.split(r"[,\s]+", text or ""):
        if not part:
            continue
        m = re.fullmatch(r"(\d{1,2})[:.](\d{2})", part)
        if not m or int(m.group(1)) > 23 or int(m.group(2)) > 59:
            raise ValidationError("Times must look like 09:00 (24-hour), separated by commas.")
        out.append("%02d:%02d" % (int(m.group(1)), int(m.group(2))))
    return sorted(set(out))


def clean_schedule(entries):
    out = []
    for raw in entries or []:
        if not isinstance(raw, dict):
            continue
        t = parse_times(str(raw.get("time") or ""))
        if len(t) != 1:
            raise ValidationError("Each schedule line needs one time, like 09:30.")
        days = sorted(set(int(d) for d in (raw.get("days") or []) if str(d).isdigit() and 0 <= int(d) <= 6))
        if not days:
            raise ValidationError("Pick at least one day for the %s line." % t[0])
        action = raw.get("action") if raw.get("action") in ("on", "off") else "on"
        target = str(raw.get("target") or "all")[:4000]
        if target.startswith("devices:"):          # chosen devices: "devices:id1,id2,..."
            ids = [i for i in target[8:].split(",") if re.fullmatch(r"[\w-]{1,40}", i)]
            if not ids:
                raise ValidationError("The %s line is set to chosen devices, but none are ticked." % t[0])
            target = "devices:" + ",".join(dict.fromkeys(ids))
        elif not (target in ("all", "critical") or target.startswith("group:")):
            target = "all"
        else:
            target = target[:60]
        out.append({"id": str(raw.get("id") or uuid.uuid4().hex[:8])[:16], "time": t[0], "days": days, "action": action,
                    "target": target, "enabled": bool(raw.get("enabled", True)), "label": str(raw.get("label") or "")[:60]})
    if len(out) > 50:
        raise ValidationError("50 schedule lines max.")
    return sorted(out, key=lambda e: e["time"])


def _h(text):
    return str(text).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def http_json(url, payload=None, timeout=15, raw=None, ctype="application/json"):
    data = raw if raw is not None else json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(url, data=data, headers={"Content-Type": ctype, "User-Agent": "ShowMonitor/" + APP_VERSION})
    opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ssl.create_default_context()))
    try:
        with opener.open(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8") or "{}")
    except urllib.error.HTTPError as exc:
        try:
            body = json.loads(exc.read().decode("utf-8") or "{}")
        except ValueError:
            body = {}
        raise ValueError(body.get("description") or "HTTP %d" % exc.code)
    except urllib.error.URLError as exc:
        raise ValueError("no internet connection to %s (%s)" % (urlparse(url).hostname, getattr(exc, "reason", exc)))


def telegram_call(token, method, payload=None, timeout=15):
    if not token:
        raise ValueError("no Telegram bot token set")
    reply = http_json("%s/bot%s/%s" % (TELEGRAM_API, token, method), payload or {}, timeout)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the request")
    return reply.get("result")


def telegram_document(token, chat, filename, data, caption=""):
    """Upload a file to a Telegram chat (multipart form, like a browser would)."""
    if not token:
        raise ValueError("no Telegram bot token set")
    boundary = "----showmonitor" + uuid.uuid4().hex
    parts = []
    for key, value in (("chat_id", chat), ("caption", caption), ("parse_mode", "HTML")):
        parts.append(("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n" % (boundary, key, value)).encode("utf-8"))
    parts.append(("--%s\r\nContent-Disposition: form-data; name=\"document\"; filename=\"%s\"\r\nContent-Type: text/html\r\n\r\n"
                  % (boundary, filename.replace('"', "'"))).encode("utf-8") + data + b"\r\n")
    body = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
    reply = http_json("%s/bot%s/sendDocument" % (TELEGRAM_API, token), timeout=60, raw=body,
                      ctype="multipart/form-data; boundary=" + boundary)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the file")
    return reply.get("result")


def send_email(cfg, subject, body, attachments=None):
    import smtplib
    from email.message import EmailMessage
    to = [a.strip() for a in re.split(r"[,;\s]+", cfg.get("email_to") or "") if a.strip()]
    if not cfg.get("smtp_host") or not to:
        raise ValueError("set the SMTP server and who to send to")
    msg = EmailMessage()
    msg["Subject"], msg["From"], msg["To"] = subject, cfg.get("email_from") or cfg.get("smtp_user") or "show-monitor@localhost", ", ".join(to)
    msg.set_content(body)
    for fname, data, mime in attachments or []:
        main, _, sub = mime.partition("/")
        msg.add_attachment(data, maintype=main, subtype=sub, filename=fname)
    host, port, sec = cfg["smtp_host"], int(cfg.get("smtp_port") or 587), cfg.get("smtp_security") or "starttls"
    try:
        if sec == "ssl":
            server = smtplib.SMTP_SSL(host, port, timeout=20, context=ssl.create_default_context())
        else:
            server = smtplib.SMTP(host, port, timeout=20)
            if sec == "starttls":
                server.starttls(context=ssl.create_default_context())
        try:
            if cfg.get("smtp_user"):
                server.login(cfg["smtp_user"], cfg.get("smtp_password") or "")
            server.send_message(msg)
        finally:
            try:
                server.quit()
            except Exception:
                pass
    except smtplib.SMTPAuthenticationError:
        raise ValueError("the mail server rejected the login (Gmail: use an App Password, not your normal password)")
    except (smtplib.SMTPException, OSError, ssl.SSLError) as exc:
        raise ValueError("email failed: %s" % exc)


def _plain(html_text):
    return re.sub(r"<[^>]+>", "", html_text).replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&")


STUCK_LIMIT = int(os.environ.get("SHOWMON_STUCK_LIMIT", "300"))   # s without a finished check round = frozen


def stuck_marker(monitor):
    return os.path.join(os.path.dirname(os.path.abspath(monitor.config_path)), ".stuck")


def stuck_guard(monitor, quit=None):
    """Running as a service (systemd sets INVOCATION_ID, e.g. on the Raspberry Pi): if no check round has finished
    for 5 min, something inside is frozen (a stuck lock froze Osaka's copy on 9 Oct 2026: no checks, no alerts,
    process still alive). Note when, and quit: systemd (Restart=always) starts Show Monitor again 5 s later and the
    new start reports it. A copy started by hand has no one to restart it, so there the guard stays off."""
    if not os.environ.get("INVOCATION_ID"):
        return None

    def check():
        late = time.time() - monitor.round_done
        if late <= max(STUCK_LIMIT, 20 * float(monitor.settings.get("interval", 2) or 2)):
            return False
        try:
            with open(stuck_marker(monitor), "w") as fh:
                fh.write(str(int(monitor.round_done)))
        except OSError:
            pass
        safe_print("! Show Monitor has been stuck for %d s - quitting so the service starts it again" % late)
        (quit or os._exit)(1)
        return True

    def run():
        while not check():
            time.sleep(15)
    threading.Thread(target=run, name="stuck-guard", daemon=True).start()
    return check


def report_stuck(monitor):
    """On start: if the last run quit because it was frozen, say so (an INFO with "failed" goes to the alerts)."""
    path = stuck_marker(monitor)
    try:
        with open(path) as fh:
            since = float(fh.read().strip() or 0)
    except (OSError, ValueError):
        return False
    try:
        os.remove(path)
    except OSError:
        pass
    when = datetime.fromtimestamp(since).strftime("%d %b %H:%M") if since else "?"
    with monitor.lock:
        monitor.add_event("INFO", None, "Show Monitor froze and restarted itself: monitoring failed from %s for %s"
                          % (when, fmt_duration(max(0, now_ts() - since)) if since else "a while"))
    return True


class Notifier(object):
    """Sends alerts, the daily report, the watchdog heartbeat, and runs the power schedule."""
    ICONS = {"DOWN": "🔴", "UP": "🟢", "NOSIG": "🟣", "SIGOK": "🟢", "INFO": "🔸"}

    def __init__(self, monitor, port=8765):
        self.m, self.port = monitor, port
        self.lock = threading.Lock()
        self.pending, self.first_at = [], 0.0
        self.chats_seen = {}            # chat id -> name (people who messaged the bot)
        self.status = {"telegram": "", "email": "", "heartbeat": "", "last_alert": 0}
        self.started = time.time()
        self.next_heartbeat = 0.0
        self.done = set()               # report / schedule slots already handled ("2026-10-05 09:30 id")
        self.startup_sent = False
        self.offset, self.poll_token = 0, ""
        self.held = {}                  # (device id, DOWN|NOSIG) -> (due, event): waiting to see if it's only a short drop
        self.retries = []               # failed sends to try again: {due, tries, channel, fn, first}

    # ----- settings -----
    def cfg(self):
        with self.m.lock:
            return dict(self.m.alerts)

    def muted(self, cfg=None):
        return (cfg or self.cfg()).get("mute_until", 0) > time.time()

    def mute(self, minutes):
        with self.m.lock:
            self.m.alerts["mute_until"] = time.time() + minutes * 60 if minutes > 0 else 0
        self.m.save()
        if minutes <= 0:
            problems = self.problem_lines()
            self.notify("🔔 Alerts are back on." + ("\n\nRight now:\n" + "\n".join(problems) if problems else "\nNo problems right now."),
                        "alerts back on", force=True)

    def start(self):
        for target, name in ((self._loop, "notifier"), (self._telegram_poll, "telegram"), (self._ntfy_listen, "ntfy")):
            threading.Thread(target=target, name=name, daemon=True).start()

    # ----- events from the monitor (called with the monitor lock held: no network here) -----
    def on_event(self, ev):
        cfg = self.m.alerts
        if not cfg.get("enabled") or self.muted(cfg):
            return
        kind, detail = ev["kind"], ev.get("detail") or ""
        if ev.get("maint") or ev.get("net"):
            return                     # the device is in maintenance, or the whole network went: no alert per device
        delay = int(cfg.get("alert_after_s") or 0)
        dev_id = ev.get("device_id")
        if dev_id and delay > 0:       # only alert when it stays down: a drop that's back within `delay` s sends nothing
            pair = {"UP": "DOWN", "SIGOK": "NOSIG"}.get(kind)
            with self.lock:
                if kind in ("DOWN", "NOSIG"):
                    self.held[(dev_id, kind)] = (time.time() + delay, ev)
                    return
                if pair and (dev_id, pair) in self.held:
                    self.held.pop((dev_id, pair))
                    self.status["short_drops"] = self.status.get("short_drops", 0) + 1
                    return
        self._accept(ev, cfg)

    def _accept(self, ev, cfg):
        """The rest of the filters, then into the next message (call with the monitor lock held)."""
        kind, detail = ev["kind"], ev.get("detail") or ""
        is_maint_note = (kind == "INFO" and not ev.get("device_id") and detail.startswith("Maintenance")) or \
            (not ev.get("device_id") and kind in ("DOWN", "UP") and detail.startswith(("NO DEVICE ANSWERS", "Network back")))
        if cfg.get("critical_only") and not ev.get("critical") and not is_maint_note:
            return
        if kind == "UP" and not is_maint_note and not (cfg.get("send_recovery") and detail.startswith("back online")):
            return
        if kind == "NOSIG" and not cfg.get("send_signal"):
            return
        if (kind == "NOSIG" and detail.startswith(("PROGRAM STOPPED", "SCREEN MISSING"))) or \
                (kind == "SIGOK" and detail.startswith("programs and screens OK")):
            dev = self.m._find(ev.get("device_id")) if ev.get("device_id") else None
            if not (dev and dev.get("watch_notify", True)):
                return
        if (kind == "NOSIG" and detail.startswith("NO AUDIO")) or (kind == "SIGOK" and detail.startswith("audio back")):
            dev = self.m._find(ev.get("device_id")) if ev.get("device_id") else None
            if not (dev and dev.get("audio_notify")):
                return
        if kind == "SIGOK" and not (cfg.get("send_signal") and cfg.get("send_recovery")):
            return
        if kind == "INFO" and not is_maint_note and not (cfg.get("send_info") and re.search(r"projector reports|failed|running hot|almost full", detail)
                                   and not detail.startswith("schedule")):
            return
        with self.lock:
            if not self.pending:
                self.first_at = time.time()
            self.pending.append(ev)

    def _release_held(self):
        """Drops that lasted longer than alert_after_s: alert now."""
        now = time.time()
        with self.lock:
            due = [k for k, (t, ev) in self.held.items() if t <= now]
            evs = [self.held.pop(k)[1] for k in due]
        if evs:
            cfg = self.cfg()
            with self.m.lock:
                for ev in evs:
                    if cfg.get("enabled") and not self.muted(cfg):
                        self._accept(ev, cfg)

    RETRY_DELAYS = tuple(int(x) for x in os.environ.get("SHOWMON_RETRY_DELAYS", "60,300,900").split(","))   # 1, 5, 15 min (tests: shorter)

    def _retry_later(self, channel, fn):
        """fn(first_try_time) sends again (raises ValueError when it fails again)."""
        with self.lock:
            self.retries.append({"due": time.time() + self.RETRY_DELAYS[0], "tries": 0, "channel": channel, "fn": fn,
                                 "first": datetime.now().strftime("%H:%M")})
            self.retries = self.retries[-50:]

    def _run_retries(self):
        now = time.time()
        with self.lock:
            due = [r for r in self.retries if r["due"] <= now]
            self.retries = [r for r in self.retries if r["due"] > now]
        for r in due:
            threading.Thread(target=self._retry_one, args=(r,), daemon=True).start()

    def _retry_one(self, r):
        cfg = self.cfg()
        if not cfg.get("enabled"):
            return
        try:
            r["fn"](r["first"])
            err = ""
        except ValueError as exc:
            err = str(exc)
        except Exception as exc:          # never let a retry kill anything
            err = "failed (%s)" % exc
        stamp = datetime.now().strftime("%H:%M")
        if not err:
            self.status[r["channel"]] = "%s sent on a retry (the try at %s failed)" % (stamp, r["first"])
            return
        r["tries"] += 1
        if r["tries"] < len(self.RETRY_DELAYS):
            r["due"] = time.time() + self.RETRY_DELAYS[r["tries"]]
            with self.lock:
                self.retries.append(r)
            self.status[r["channel"]] = "%s %s (will try again)" % (stamp, err)
        else:
            self.status[r["channel"]] = "%s gave up after 4 tries: %s" % (stamp, err)

    def _flush(self):
        # the monitor lock (cfg) first and never while holding self.lock: a check round holding the monitor lock calls
        # add_event -> on_event -> _accept -> self.lock. The other order froze Osaka's Show Monitor on 9 Oct 2026.
        cfg = self.cfg()
        with self.lock:
            if not self.pending or time.time() - self.first_at < cfg.get("batch_seconds", 20):
                return
            events, self.pending = self.pending[:60], self.pending[60:]
            if self.pending:
                self.first_at = time.time()
        downs = sum(1 for e in events if e["kind"] in ("DOWN", "NOSIG"))
        ups = sum(1 for e in events if e["kind"] in ("UP", "SIGOK"))
        head = ("⚠️ %d problem%s" % (downs, "" if downs == 1 else "s") if downs else "") + \
               (" · " if downs and ups else "") + ("✅ %d back" % ups if ups else "") or "🔸 %d event%s" % (len(events), "" if len(events) == 1 else "s")
        lines = []
        for e in events:
            label = {"DOWN": "OFFLINE", "UP": "BACK", "NOSIG": "NO SIGNAL", "SIGOK": "SIGNAL OK"}.get(e["kind"], "INFO")
            detail = e.get("detail") or ""
            if e["kind"] == "NOSIG" and detail.startswith("NO AUDIO"):
                label = "NO AUDIO"
            elif e["kind"] == "SIGOK" and detail.startswith("audio back"):
                label = "AUDIO OK"
            if not e.get("name"):          # not about one device (network lost / back, maintenance...)
                label = {"DOWN": "NETWORK", "UP": "NETWORK OK"}.get(e["kind"], label)
                if detail.startswith("NO DEVICE ANSWERS: "):
                    detail = "No device answers: " + detail.split(": ", 1)[1]
                lines.append("%s <b>%s</b> %s" % (self.ICONS.get(e["kind"], "•"), label, _h(detail)))
                continue
            lines.append("%s <b>%s</b> %s%s (%s) · %s" % (self.ICONS.get(e["kind"], "•"), label, "★ " if e.get("critical") else "",
                                                       _h(e["name"]), _h(e["host"]), _h(e.get("detail") or "")))
        self.notify(head + "\n" + "\n".join(lines), head, level="problem" if downs else "ok")

    # ----- sending -----
    def site(self):
        return self.m.show_name or APP_NAME

    def dashboard_line(self):
        ips = local_ipv4_addresses()
        return "Dashboard (via VPN): http://%s:%d" % (ips[0], self.port) if ips else ""

    def notify(self, html_text, subject, force=False, level="info", only=None):
        """Send to every channel that's set up. Returns {"telegram": "ok"/error, "ntfy": ..., "email": ...}.
        level: problem / ok / info / schedule (sets the phone notification priority and icon)."""
        cfg = self.cfg()
        if not force and (not cfg.get("enabled") or self.muted(cfg)):
            return {}
        stamp = datetime.now().strftime("%H:%M")
        text = "<b>%s</b> · %s\n%s" % (_h(self.site()), stamp, html_text)
        results = {}
        want = lambda ch: only is None or ch in only
        if want("telegram") and cfg.get("telegram_token") and cfg.get("telegram_chats"):
            errs = []
            for chat in [c.strip() for c in cfg["telegram_chats"].split(",") if c.strip()]:
                try:
                    telegram_call(cfg["telegram_token"], "sendMessage",
                                  {"chat_id": chat, "text": text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True})
                except ValueError as exc:
                    errs.append("%s: %s" % (chat, exc))
                    if subject != "test":
                        self._retry_later("telegram", lambda first, chat=chat, text=text: telegram_call(
                            self.cfg()["telegram_token"], "sendMessage",
                            {"chat_id": chat, "text": ("(Sent late: the try at %s failed.)\n" % first + text)[:4000], "parse_mode": "HTML",
                             "disable_web_page_preview": True}))
            results["telegram"] = "; ".join(errs) or "ok"
        if want("ntfy") and cfg.get("ntfy_topic"):
            try:
                self.ntfy_publish(cfg, _plain(subject), _plain(html_text), level)
                results["ntfy"] = "ok"
            except ValueError as exc:
                results["ntfy"] = str(exc)
                if subject != "test":
                    self._retry_later("ntfy", lambda first, s=subject, b=html_text, lv=level: self.ntfy_publish(
                        self.cfg(), _plain(s), "(Sent late: the try at %s failed.)\n" % first + _plain(b), lv))
        if want("email") and cfg.get("email_enabled"):
            try:
                subj = " ".join(re.sub(r"[^\w\s:/()+,.'-]", " ", _plain(subject)).split())
                body = _plain(text) + "\n\n" + self.dashboard_line()
                send_email(cfg, "[Show Monitor] %s: %s" % (self.site(), subj), body)
                results["email"] = "ok"
            except ValueError as exc:
                results["email"] = str(exc)
                if subject != "test":
                    self._retry_later("email", lambda first, s="[Show Monitor] %s: %s" % (self.site(), subj), b=body: send_email(
                        self.cfg(), s, "(Sent late: the try at %s failed.)\n\n" % first + b))
        for ch, res in results.items():
            self.status[ch] = "%s %s" % (stamp, res if res != "ok" else "sent")
        if results:
            self.status["last_alert"] = time.time()
        return results

    # ----- ntfy: free phone push (app for iPhone / Android, no account) -----
    def ntfy_publish(self, cfg, title, message, level="info"):
        server, topic = (cfg.get("ntfy_server") or "https://ntfy.sh").rstrip("/"), cfg.get("ntfy_topic")
        prio = {"problem": 5, "schedule": 3, "ok": 3, "info": 3}.get(level, 3)
        if level == "schedule" and "❌" in message:
            prio = 4
        tags = {"problem": ["rotating_light"], "ok": ["white_check_mark"], "schedule": ["alarm_clock"]}.get(level, ["clipboard"])
        cmd_url = "%s/%s-cmd" % (server, topic)
        auth = {"Authorization": "Bearer " + cfg["ntfy_token"]} if cfg.get("ntfy_token") else {}
        def button(label, body):
            b = {"action": "http", "label": label, "url": cmd_url, "method": "POST", "body": body, "clear": False}
            if auth:
                b["headers"] = auth
            return b
        actions = [button("Status", "status"), button("Unmute" if self.muted(cfg) else "Mute 1 h", "unmute" if self.muted(cfg) else "mute 60")]
        lines = message.split("\n")
        if lines and lines[0].strip() == title.strip() and len(lines) > 1:
            message = "\n".join(lines[1:])          # the title already says it
        payload = {"topic": topic, "title": ("%s: %s" % (self.site(), title))[:250], "message": message[:3900],
                   "priority": prio, "tags": tags, "actions": actions}
        ips = local_ipv4_addresses()
        if ips:
            payload["click"] = "http://%s:%d" % (ips[0], self.port)
        req = urllib.request.Request(server + "/", data=json.dumps(payload).encode("utf-8"),
                                     headers=dict({"Content-Type": "application/json", "User-Agent": "ShowMonitor/" + APP_VERSION}, **auth))
        opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        try:
            with opener.open(req, timeout=15) as resp:
                resp.read(500)
        except urllib.error.HTTPError as exc:
            detail = ""
            try:
                detail = json.loads(exc.read().decode("utf-8") or "{}").get("error", "")
            except ValueError:
                pass
            raise ValueError("ntfy refused it (HTTP %d%s)" % (exc.code, ": " + detail if detail else ""))
        except urllib.error.URLError as exc:
            raise ValueError("no internet connection to %s (%s)" % (urlparse(server).hostname, getattr(exc, "reason", exc)))

    def _ntfy_listen(self):
        """Taps on the notification buttons (Status / Mute 1 h) arrive on '<topic>-cmd'."""
        last_id, key = "", None
        while True:
            cfg = self.cfg()
            server, topic = (cfg.get("ntfy_server") or "https://ntfy.sh").rstrip("/"), cfg.get("ntfy_topic")
            if not topic:
                time.sleep(5)
                continue
            if key != (server, topic):
                key, last_id = (server, topic), ""
            url = "%s/%s-cmd/json" % (server, topic) + ("?since=" + last_id if last_id else "")
            headers = {"User-Agent": "ShowMonitor/" + APP_VERSION}
            if cfg.get("ntfy_token"):
                headers["Authorization"] = "Bearer " + cfg["ntfy_token"]
            try:
                opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ssl.create_default_context()))
                with opener.open(urllib.request.Request(url, headers=headers), timeout=120) as resp:
                    self.status["ntfy_cmd"] = "listening"
                    for raw in resp:
                        if self.cfg().get("ntfy_topic") != topic:
                            break
                        try:
                            ev = json.loads(raw.decode("utf-8"))
                        except ValueError:
                            continue
                        if ev.get("event") != "message":
                            continue
                        last_id = ev.get("id") or last_id
                        if ev.get("time") and ev["time"] < time.time() - 120:
                            continue
                        self._ntfy_command((ev.get("message") or "").strip().lower())
            except Exception as exc:
                self.status["ntfy_cmd"] = "reconnecting: %s" % str(exc)[:100]
                time.sleep(10)

    def _ntfy_command(self, text):
        cmd, _, arg = text.lstrip("/").partition(" ")
        if cmd in ("status", "start"):
            self.notify(self.status_text(), "status", force=True, only=("ntfy",))
        elif cmd == "problems":
            p = self.problem_lines()
            self.notify("\n".join(p) if p else "✅ No problems right now.", "problems", force=True, only=("ntfy",))
        elif cmd == "mute":
            minutes = int(arg) if arg.strip().isdigit() else 60
            self.mute(minutes)
            self.notify("🔕 Alerts muted for %d min (until %s)." % (minutes, datetime.fromtimestamp(time.time() + minutes * 60).strftime("%H:%M")),
                        "muted", force=True, only=("ntfy",))
        elif cmd == "unmute":
            self.mute(0)

    # ----- status text (Telegram /status, daily report) -----
    def problem_lines(self, snap=None):
        snap = snap or self.m.snapshot()
        now, out = time.time(), []
        for d in snap["devices"]:
            if d["state"] in ("down", "nosignal", "warn"):
                icon = {"down": "🔴", "nosignal": "🟣", "warn": "🟠"}[d["state"]]
                what = {"down": "offline", "nosignal": "no signal", "warn": "unstable"}[d["state"]]
                aud = d.get("audio") or {}
                if d["state"] == "nosignal" and aud.get("state") == "silent" and not (d.get("signal") or {}).get("state") == "bad":
                    what = aud.get("text") or "no audio"
                elif d["state"] == "warn" and aud.get("state") == "loud":
                    what = aud.get("text") or "too loud"
                out.append("%s %s%s (%s) %s %s" % (icon, "★ " if d.get("critical") else "", _h(d["name"]), _h(d["host"]), what,
                                                   fmt_duration(now - (d.get("since") or now))))
        return out

    def status_text(self, title="Status"):
        snap = self.m.snapshot()
        s = snap["summary"]
        counts = "🟢 %d online · 🔴 %d offline" % (s["up"], s["down"])
        if s.get("signal_devices"):
            counts += " · 🟣 %d no signal" % s.get("nosignal", 0)
        counts += " · ⚪ %d standby/off · ⏸ %d paused" % (s.get("standby", 0) + s.get("off", 0) + s.get("warming", 0) + s.get("starting", 0), s["paused"])
        problems = self.problem_lines(snap)
        tz = time.strftime("%Z") or "venue time"
        lines = ["<b>%s</b> · %s (%s)" % (title, datetime.now().strftime("%a %H:%M"), tz), counts]
        lines += ["", "<b>Problems:</b>"] + problems[:30] if problems else ["✅ No problems."]
        with self.m.lock:
            mt = [v["until"] for k, v in self.m.maint.items() if v["until"] > time.time()]
        if mt:
            lines.append("🔧 Maintenance: %d device%s until %s (no alerts for them)" % (len(mt), "" if len(mt) == 1 else "s",
                                                                                    datetime.fromtimestamp(max(mt)).strftime("%H:%M")))
        if self.muted():
            lines.append("🔕 Alerts muted until %s" % datetime.fromtimestamp(self.cfg()["mute_until"]).strftime("%H:%M"))
        day = time.time() - 86400
        drops = sum(1 for e in list(self.m.events) if e["ts"] >= day and e["kind"] in ("DOWN", "NOSIG"))
        lines.append("Last 24 h: %d drop%s · running %s" % (drops, "" if drops == 1 else "s", fmt_duration(time.time() - self.started)))
        dash = self.dashboard_line()
        if dash:
            lines.append(dash)
        return "\n".join(lines)

    # ----- the post-show report as a file (Telegram document / email attachment) -----
    def report_summary(self, data):
        t0, t1 = data["from"], data["to"]
        multi = datetime.fromtimestamp(t0).date() != datetime.fromtimestamp(t1).date()
        when = lambda ts: datetime.fromtimestamp(ts).strftime("%a %d %b %H:%M" if multi else "%H:%M")
        inc = data["incidents"]
        drops = [i for i in inc if i["kind"] == "offline"]
        sig = [i for i in inc if i["kind"] == "no signal"]
        longest = max(((i["end"] or t1) - i["start"] for i in drops), default=0)
        av = data["availability"]
        lines = ["📋 <b>Show report</b> · %s → %s" % (datetime.fromtimestamp(t0).strftime("%a %d %b %H:%M"), when(t1))]
        if not data["samples"]:
            lines.append("Nothing was recorded in this time (Show Monitor wasn't running).")
            return "\n".join(lines)
        lines.append("Availability <b>%s</b> · %d device%s" % ("%.2f %%" % av if av is not None else "-", len(data["devices"]),
                                                           "" if len(data["devices"]) == 1 else "s"))
        if drops:
            lines.append("🔴 %d drop%s · downtime %s · longest %s" % (len(drops), "" if len(drops) == 1 else "s",
                                                                    _rep_dur(data["downtime"]), _rep_dur(longest)))
        if sig:
            lines.append("🟣 %d signal / audio / program issue%s" % (len(sig), "" if len(sig) == 1 else "s"))
        if inc:
            lines.append("")
            for i in inc[:8]:
                lines.append("• %s %s: %s %s%s" % (when(i["start"]), _h(i["name"]), i["kind"], _rep_dur((i["end"] or t1) - i["start"]),
                                                  "" if i["end"] else " (not back)"))
            if len(inc) > 8:
                lines.append("… +%d more in the file" % (len(inc) - 8))
        else:
            lines.append("✅ Nothing went offline, no signal lost.")
        if data.get("maint"):
            lines.append("🔧 Maintenance: %d note%s in the report" % (len(data["maint"]), "" if len(data["maint"]) == 1 else "s"))
        if data.get("notes"):
            lines.append("⚠️ %d warning%s (hot PCs, port errors...)" % (len(data["notes"]), "" if len(data["notes"]) == 1 else "s"))
        return "\n".join(lines)

    def send_report(self, t0, t1, force=False, chats=None):
        """Summary + the full report file to Telegram and email (ntfy: the summary). Returns {channel: "ok" / error}."""
        hist = self.m.history
        if hist is None:
            raise ValueError("History isn't running.")
        cfg = self.cfg()
        if not force and not cfg.get("enabled"):
            return {}
        data = hist.report_data(t0, t1)
        page = report_html(data).encode("utf-8")
        name = re.sub(r"[^\w -]+", "", self.site()).strip()[:60] or "Show"
        fname = "Show report - %s - %s.html" % (name, datetime.fromtimestamp(t1).strftime("%Y-%m-%d %H%M"))
        text = "<b>%s</b>\n%s" % (_h(self.site()), self.report_summary(data))
        results = {}
        targets = chats if chats is not None else [c.strip() for c in (cfg.get("telegram_chats") or "").split(",") if c.strip()]
        if cfg.get("telegram_token") and targets:
            errs = []
            for chat in targets:
                try:
                    telegram_document(cfg["telegram_token"], chat, fname, page, text[:1000])
                except ValueError as exc:
                    errs.append("%s: %s" % (chat, exc))
                    self._retry_later("telegram", lambda first, chat=chat: telegram_document(
                        self.cfg()["telegram_token"], chat, fname, page, ("(Sent late: the try at %s failed.)\n" % first + text)[:1000]))
            results["telegram"] = "; ".join(errs) or "ok"
        if chats is None and cfg.get("ntfy_topic"):
            try:
                self.ntfy_publish(cfg, "Show report", _plain(text))
                results["ntfy"] = "ok"
            except ValueError as exc:
                results["ntfy"] = str(exc)
        if chats is None and cfg.get("email_enabled"):
            try:
                rsubj = "[Show Monitor] %s: show report" % " ".join(re.sub(r"[^\w\s:/()+,.'-]", " ", self.site()).split())
                rbody = _plain(text) + "\n\nThe full report is attached: open it in a browser, then print it or save it as PDF.\n\n" + self.dashboard_line()
                send_email(cfg, rsubj, rbody, [(fname, page, "text/html")])
                results["email"] = "ok"
            except ValueError as exc:
                results["email"] = str(exc)
                self._retry_later("email", lambda first: send_email(self.cfg(), rsubj, "(Sent late: the try at %s failed.)\n\n" % first + rbody,
                                                                    [(fname, page, "text/html")]))
        stamp = datetime.now().strftime("%H:%M")
        for ch, res in results.items():
            self.status[ch] = "%s %s" % (stamp, "report sent" if res == "ok" else res)
        return results

    # ----- main loop: batches, startup message, heartbeat, report, schedule -----
    def _loop(self):
        while True:
            time.sleep(1)
            try:
                self._release_held()
                self._run_retries()
                self._flush()
                cfg = self.cfg()
                now = time.time()
                if not self.startup_sent and now - self.started > 45:
                    self.startup_sent = True
                    if cfg.get("enabled"):
                        self.notify("▶️ Show Monitor started (after a restart or power cut?)\n\n" + self.status_text("Status"), "started")
                if cfg.get("heartbeat_url") and now >= self.next_heartbeat:
                    self.next_heartbeat = now + cfg.get("heartbeat_minutes", 5) * 60
                    self.heartbeat(cfg)
                self._timed(cfg)
            except Exception as exc:   # never let alerts stop
                safe_print("! notifier:", exc)

    def heartbeat(self, cfg=None):
        cfg = cfg or self.cfg()
        url = cfg.get("heartbeat_url")
        if not url:
            return "no watchdog URL set"
        try:
            opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ssl.create_default_context()))
            with opener.open(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor/" + APP_VERSION}), timeout=15) as resp:
                resp.read(200)
            self.status["heartbeat"] = datetime.now().strftime("%H:%M") + " ok"
            return "ok"
        except Exception as exc:
            self.status["heartbeat"] = datetime.now().strftime("%H:%M") + " failed: %s" % str(exc)[:120]
            return str(exc)[:200]

    def _timed(self, cfg):
        now = datetime.now()
        hhmm, day = now.strftime("%H:%M"), now.strftime("%Y-%m-%d")
        if cfg.get("report_enabled") and cfg.get("enabled"):
            for t in parse_times(cfg.get("report_times") or ""):
                key = "%s %s report" % (day, t)
                if t == hhmm and key not in self.done:
                    self.done.add(key)
                    self.notify(self.status_text("Daily report"), "daily report")
        if cfg.get("showreport_enabled") and cfg.get("enabled") and cfg.get("showreport_time") == hhmm:
            key = "%s %s showreport" % (day, hhmm)
            if key not in self.done:
                self.done.add(key)
                end = time.time()
                threading.Thread(target=self._send_report_quietly, args=(end - cfg.get("showreport_hours", 24) * 3600, end), daemon=True).start()
        with self.m.lock:
            entries = [dict(e) for e in self.m.schedule]
        for e in entries:
            key = "%s %s %s" % (day, e["time"], e["id"])
            if e["enabled"] and e["time"] == hhmm and now.weekday() in e["days"] and key not in self.done:
                self.done.add(key)
                threading.Thread(target=self.run_schedule, args=(e,), daemon=True).start()
        if len(self.done) > 500:
            self.done = set(k for k in self.done if k.startswith(day))

    def _send_report_quietly(self, t0, t1):
        try:
            self.send_report(t0, t1)
        except Exception as exc:     # never let the report stop the notifier
            safe_print("! show report:", exc)

    def schedule_targets(self, target):
        with self.m.lock:
            devs = [d for d in self.m.devices if d.get("enabled", True)]
        if target == "critical":
            devs = [d for d in devs if d.get("critical")]
        elif target.startswith("group:"):
            devs = [d for d in devs if d.get("group") == target[6:]]
        elif target.startswith("devices:"):
            ids = target[8:].split(",")
            devs = sorted((d for d in devs if d["id"] in ids), key=lambda d: ids.index(d["id"]))
        return devs

    def schedule_what(self, target, devs=None):
        if target == "all":
            return "everything"
        if target == "critical":
            return "critical devices"
        if target.startswith("devices:"):
            names = [d["name"] for d in (devs if devs is not None else self.schedule_targets(target))]
            if not names:
                return "the chosen devices"
            return ", ".join(names[:3]) + (" +%d more" % (len(names) - 3) if len(names) > 3 else "")
        return target[6:]

    def run_schedule(self, entry, manual=False):
        devs = self.schedule_targets(entry["target"])
        on = entry["action"] == "on"
        what = self.schedule_what(entry["target"], devs)
        if not devs:
            return {"ok": 0, "failed": [], "message": "no devices in %s" % what}
        results = self.m.bulk_power([d["id"] for d in devs], on)
        failed = [(d, results.get(d["id"]) or {}) for d in devs if not (results.get(d["id"]) or {}).get("ok")]
        msg = "schedule%s: power %s %s - %d ok, %d failed" % (" (run by hand)" if manual else "", "on" if on else "off", what,
                                                             len(devs) - len(failed), len(failed))
        with self.m.lock:
            self.m.add_event("INFO", None, msg)
        cfg = self.cfg()
        if cfg.get("send_schedule") or failed:
            lines = ["⏰ <b>Schedule</b> %s: power %s <b>%s</b> (%d device%s)" % ("run by hand" if manual else entry["time"], "ON" if on else "OFF",
                                                                                _h(what), len(devs), "" if len(devs) == 1 else "s")]
            lines += ["❌ %s (%s): %s" % (_h(d["name"]), _h(d["host"]), _h(r.get("message", ""))) for d, r in failed[:20]]
            if not failed:
                lines.append("✅ all done")
            self.notify("\n".join(lines), "schedule power %s %s" % ("on" if on else "off", what), level="schedule")
        return {"ok": len(devs) - len(failed), "failed": [d["name"] for d, _ in failed], "message": msg}

    # ----- Telegram bot: /status from anywhere, no VPN needed -----
    def _telegram_poll(self):
        backoff = 5
        while True:
            token = self.cfg().get("telegram_token")
            if not token:
                time.sleep(5)
                continue
            if token != self.poll_token:
                self.poll_token, self.offset = token, 0
            try:
                updates = telegram_call(token, "getUpdates", {"offset": self.offset, "timeout": 25,
                                                              "allowed_updates": ["message", "channel_post"]}, timeout=40) or []
                backoff = 5
            except ValueError as exc:
                self.status["telegram_bot"] = str(exc)[:160]
                time.sleep(backoff)
                backoff = min(120, backoff * 2)
                continue
            for upd in updates:
                self.offset = max(self.offset, int(upd.get("update_id", 0)) + 1)
                msg = upd.get("message") or upd.get("channel_post") or {}
                chat = msg.get("chat") or {}
                if not chat.get("id"):
                    continue
                cid = str(chat["id"])
                name = chat.get("title") or " ".join(x for x in (chat.get("first_name"), chat.get("last_name")) if x) or chat.get("username") or cid
                self.chats_seen[cid] = {"id": cid, "name": name, "type": chat.get("type", ""), "at": time.time()}
                if msg.get("date") and msg["date"] < time.time() - 120:
                    continue        # old command that waited while Show Monitor was off: don't replay it
                try:
                    self._command(token, cid, (msg.get("text") or "").strip())
                except ValueError as exc:
                    self.status["telegram_bot"] = str(exc)[:160]

    def _command(self, token, cid, text):
        if not text.startswith("/"):
            return
        cmd, _, arg = text.partition(" ")
        cmd = cmd.split("@")[0].lower()
        allowed = cid in [c.strip() for c in self.cfg().get("telegram_chats", "").split(",")]
        say = lambda t: telegram_call(token, "sendMessage", {"chat_id": cid, "text": t[:4000], "parse_mode": "HTML",
                                                             "disable_web_page_preview": True})
        if not allowed:
            say("👋 This is the Show Monitor bot for <b>%s</b>.\nThis chat isn't on the alert list yet. Chat ID: <code>%s</code>\n"
                "Add it in Show Monitor → 🔔 Alerts, or press <b>Find my chat</b> there." % (_h(self.site()), cid))
            return
        if cmd in ("/status", "/start"):
            say(self.status_text())
        elif cmd == "/problems":
            p = self.problem_lines()
            say("\n".join(p) if p else "✅ No problems right now.")
        elif cmd == "/mute":
            minutes = int(arg) if arg.strip().isdigit() else 60
            self.mute(minutes)
            say("🔕 Alerts muted for %d min (until %s). /unmute to turn them back on." %
                (minutes, datetime.fromtimestamp(time.time() + minutes * 60).strftime("%H:%M")))
        elif cmd == "/unmute":
            self.mute(0)
        elif cmd == "/report":
            hours = min(72, max(1, int(arg))) if arg.strip().isdigit() else 24
            say("📋 Making the report for the last %d hour%s…" % (hours, "" if hours == 1 else "s"))
            res = self.send_report(time.time() - hours * 3600, time.time(), force=True, chats=[cid])
            if res.get("telegram") != "ok":
                say("Couldn't send the report: %s" % _h(res.get("telegram") or "no Telegram bot set"))
        else:
            say("Commands:\n/status - what's online, what's not\n/problems - only the problems\n/report - the show report (file) for the last 24 h, /report 6 = last 6 h\n"
                "/mute 60 - no alerts for 60 minutes (maintenance)\n/unmute - alerts back on")


class QuietServer(ThreadingHTTPServer):
    daemon_threads = True
    request_queue_size = 128     # the default (5) refuses connections when phones, cameras and agents all arrive at once

    def server_bind(self):
        # Windows lets a second program take the same port when SO_REUSEADDR is on (Python's default): a new copy then
        # "starts" fine while the old one keeps answering the browser. Take the port for ourselves only.
        if IS_WINDOWS and hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.allow_reuse_address = False
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        ThreadingHTTPServer.server_bind(self)

    def handle_error(self, request, client_address):
        if isinstance(sys.exc_info()[1], (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, socket.timeout)):
            return   # a browser closed a picture / page early: normal, not worth a traceback
        ThreadingHTTPServer.handle_error(self, request, client_address)


def make_handler(monitor, options, scanner, cams=None, notifier=None, ptz=None, audio=None, stats=None, switches=None, matrix=None,
                 inventory=None, live=None):
    cams = cams or CameraHub(monitor)
    live = live or LiveHub(monitor)
    notifier = notifier or Notifier(monitor, options.port)
    ptz = ptz or PtzHub(monitor)
    audio = audio or AudioHub(monitor)
    stats = stats or StatsHub(monitor)
    switches = switches or SwitchHub(monitor)

    class Handler(BaseHTTPRequestHandler):
        server_version = "ShowMonitor/" + APP_VERSION

        def log_message(self, fmt, *args):  # keep the console clean
            pass

        # ----- helpers -----
        def client_is_local(self):
            try:
                return ipaddress.ip_address(self.client_address[0]).is_loopback
            except ValueError:
                return False

        def phone_token(self):
            for part in (self.headers.get("Cookie") or "").split(";"):
                key, _, value = part.strip().partition("=")
                if key == "sm_phone":
                    return value.strip()
            return ""

        def phone_ok(self):
            if not hasattr(self, "_phone_ok"):
                self._phone_ok = monitor.phone_check(self.phone_token())
            return self._phone_ok

        def can_control(self):
            """Power, inputs, buttons: the laptop, or a phone signed in with the PIN."""
            return options.allow_remote_edit or self.client_is_local() or self.phone_ok()

        def can_edit(self):
            """Adding / changing devices: the laptop, or PIN phones if that's allowed in Settings."""
            return options.allow_remote_edit or self.client_is_local() or (self.phone_ok() and monitor.phone.get("can_edit"))

        def send_body(self, code, body, ctype="application/json; charset=utf-8", extra=None):
            if isinstance(body, str):
                body = body.encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            if "Cache-Control" not in (extra or {}):
                self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            for k, v in (extra or {}).items():
                self.send_header(k, v)
            self.end_headers()
            self.wfile.write(body)

        def send_json(self, code, obj, extra=None):
            self.send_body(code, json.dumps(obj, ensure_ascii=False), extra=extra)

        def read_json(self):
            length = int(self.headers.get("Content-Length") or 0)
            if length > 2 * 1024 * 1024:
                raise ValidationError("Request too large.")
            raw = self.rfile.read(length) if length else b"{}"
            try:
                data = json.loads(raw.decode("utf-8") or "{}")
            except ValueError:
                raise ValidationError("Invalid JSON.")
            if not isinstance(data, dict):
                raise ValidationError("Invalid request.")
            return data

        def forbid_if_cannot_control(self):
            if not self.can_control():
                self.send_json(403, {"error": "View-only: unlock phone control with the PIN first."})
                return True
            return False

        def forbid_if_readonly(self):
            if not self.can_edit():
                self.send_json(403, {"error": "View-only: edit devices on the show laptop."})
                return True
            return False

        def live_video(self, dev_id):
            """The camera's H.264 as one endless fragmented MP4 (Media Source Extensions in the page)."""
            q = "sd" if dict(parse_qsl(urlparse(self.path).query)).get("q") == "sd" else "hd"
            f, err = live.feed(dev_id, q)
            if f is None:
                self.send_json(err[0], {"error": err[1]})
                return
            with f.cond:
                f.viewers += 1      # counts while waiting for the first video too (the idle clean-up must not stop it)
            try:
                with f.cond:
                    f.cond.wait_for(lambda: f.init is not None or f.closed, 18)    # ffmpeg gives up after 15 s: say why
                    init, codec = f.init, f.codec
                if f.unsupported:
                    live.refuse(dev_id, f.quality, f)
                    self.send_json(415, {"error": f.error})
                    return
                if init is None:
                    self.send_json(503, {"error": f.error or "no video from the camera yet"})
                    return
                self.send_response(200)
                self.send_header("Content-Type", "video/mp4")
                self.send_header("X-Codec", codec)
                self.send_header("X-Size", f.size)
                self.send_header("X-Quality", f.quality)
                self.send_header("Cache-Control", "no-store")
                self.send_header("Connection", "close")
                self.end_headers()
                try:
                    self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)   # send each 0.1 s piece at once
                except OSError:
                    pass
                self.wfile.write(init)
                with f.cond:     # start at the last keyframe; if the camera went quiet, wait for new video instead
                    seq = f.seq if time.time() - f.last_data > 3 else 0
                while True:
                    with f.cond:
                        f.cond.wait_for(lambda: f.seq > seq or f.closed, 5)
                        # a screen that fell behind (slow link) skips to the newest keyframe group by itself
                        new = [x for x in f.frags if x[0] > seq]
                        closed = f.closed
                        f.last_view = time.time()
                    if new:
                        self.wfile.write(b"".join(x[1] for x in new))
                        seq = new[-1][0]
                    elif closed:
                        break
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
                pass
            finally:
                with f.cond:
                    f.viewers -= 1
                f.last_view = time.time()

        def camera(self, dev_id, what):
            if what == "status":
                self.send_json(200, cams.status(dev_id))
                return
            query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
            feed = cams.feed(dev_id, "sd" if query.get("q") == "sd" else "hd")
            if feed is None:
                self.send_json(404, {"error": "No camera view set up for this device."})
                return
            if what == "frame.jpg":
                # ?after=N waits (up to 5 s) for a picture newer than N, so a viewer gets each new frame once
                try:
                    after = int(query.get("after", "-1"))
                except ValueError:
                    after = -1
                deadline = time.time() + 5
                with feed.cond:
                    while not feed.closed and time.time() < deadline and (feed.frame is None or feed.seq <= after
                                                                          or time.time() - feed.frame_at > 6):
                        if feed.error and feed.frame is None and time.time() > deadline - 3:
                            break
                        feed.cond.wait(0.5)
                        feed.last_view = time.time()
                    frame, seq, fresh = feed.frame, feed.seq, feed.frame_at and time.time() - feed.frame_at <= 6
                if frame is None or (after >= 0 and (seq <= after or not fresh)):
                    self.send_json(503, {"error": feed.error or "waiting for the first picture…", "seq": seq})
                    return
                self.send_body(200, frame, "image/jpeg", {"X-Seq": str(seq), "X-Fresh": "1" if fresh else "0"})
                return
            # what == "stream": plain MJPEG, e.g. for VLC, OBS (browser/media source) or a second screen
            try:
                self.send_response(200)
                self.send_header("Content-Type", "multipart/x-mixed-replace; boundary=smframe")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Connection", "close")
                self.end_headers()
                seq = -1
                while True:
                    if feed.closed:       # camera settings changed: carry on with the new feed
                        feed, seq = cams.feed(dev_id), -1
                        if feed is None:
                            break
                    feed.touch()
                    with feed.cond:
                        if feed.seq <= seq and not feed.closed:
                            feed.cond.wait(5)
                        frame, new_seq = feed.frame, feed.seq
                    if frame is None or new_seq <= seq:
                        continue
                    seq = new_seq
                    self.wfile.write(b"--smframe\r\nContent-Type: image/jpeg\r\nContent-Length: %d\r\n\r\n" % len(frame))
                    self.wfile.write(frame)
                    self.wfile.write(b"\r\n")
                    self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
                pass

        def control(self, path):
            data = self.read_json()
            if path == "/api/devices/bulk-power":
                self.send_json(200, {"ok": True, "results": monitor.bulk_power(data.get("ids") or [], bool(data.get("on")))})
                return
            dev_id, action = path.split("/")[3], path.split("/")[4]
            try:
                if action == "power":
                    ok, msg = monitor.power(dev_id, bool(data.get("on")))
                elif action == "input":
                    ok, msg = monitor.set_input(dev_id, data.get("code"))
                elif action == "avmute":
                    ok, msg = monitor.set_mute(dev_id, bool(data.get("on")))
                elif action == "ptz":
                    if data.get("action") == "preset" and data.get("store") and not self.can_edit():
                        self.send_json(403, {"error": "Presets are stored from the show laptop."})
                        return
                    ok, msg = ptz.command(dev_id, data)
                elif action == "matrix":
                    ok, msg = matrix.command(dev_id, data, self.can_edit())
                else:
                    ok, msg = monitor.press_button(dev_id, data.get("index"))
                self.send_json(200, {"ok": ok, "message": msg})
            except KeyError:
                self.send_json(404, {"error": "Device not found"})

        # ----- routes -----
        def do_GET(self):
            path = urlparse(self.path).path
            if path in ("/", "/index.html"):
                html, source = load_dashboard()
                if html is None:
                    self.send_body(500, "Show Monitor: dashboard page %s" % source, "text/plain; charset=utf-8")
                else:
                    self.send_body(200, html, "text/html; charset=utf-8")
                return
            m = re.match(r"^/(?:icon-(180|192|512)\.png|apple-touch-icon(?:-precomposed)?\.png)$", path)
            if m:
                self.send_body(200, base64.b64decode("".join(ICONS_B64[int(m.group(1) or 180)])), "image/png",
                               {"Cache-Control": "max-age=86400"})
                return
            if path == "/manifest.webmanifest":
                self.send_body(200, web_manifest(monitor.show_name), "application/manifest+json")
                return
            if path == "/api/state":
                if not self.client_is_local():
                    VIEWERS[self.client_address[0]] = {"ua": (self.headers.get("User-Agent") or "")[:300], "seen": now_ts()}
                snap = monitor.snapshot()
                snap["can_edit"] = self.can_edit()
                snap["can_control"] = self.can_control()
                local = self.client_is_local() or options.allow_remote_edit
                snap["phone"] = {"pin_set": bool(monitor.phone["pin_hash"]), "signed_in": self.phone_ok() and not self.client_is_local(),
                                 "pin_can_edit": bool(monitor.phone.get("can_edit")), "is_laptop": local,
                                 "phones": len(monitor.phone["tokens"]) if local else None}
                ips = local_ipv4_addresses()
                snap["lan_urls"] = ["http://%s:%d" % (ip, options.port) for ip in ips] \
                    if options.host not in ("127.0.0.1", "localhost") else []
                snap["new_devices"] = scanner.new_devices_list()
                for d in snap["devices"]:
                    if d.get("cam_mode", "none") != "none":
                        d["cam"] = cams.status(d["id"])
                    if d.get("snmp", "off") != "off":
                        d["switch"] = switches.summary(d["id"])
                    if d.get("matrix", "none") != "none" and matrix is not None:
                        d["matrix_info"] = matrix.summary(d)
                    d["switch_port"] = switches.where(d["id"])
                if inventory is not None:
                    tags = inventory.asset_tags(snap["devices"])
                    for d in snap["devices"]:
                        d["asset"] = tags.get(d["id"])
                snap["ffmpeg"] = ffmpeg_available()
                with monitor.lock:
                    al = dict(monitor.alerts)
                    snap["schedule"] = [dict(e) for e in monitor.schedule]
                for key in ALERT_SECRETS:
                    al["has_" + key] = bool(al.pop(key, ""))
                al["muted"] = al.get("mute_until", 0) > time.time()
                al["status"] = dict(notifier.status)
                snap["alerts"] = al if self.can_edit() else {"enabled": al["enabled"], "muted": al["muted"], "mute_until": al["mute_until"]}
                offset = -(time.altzone if time.localtime().tm_isdst > 0 else time.timezone)
                snap["clock"] = {"time": datetime.now().strftime("%H:%M"), "day": datetime.now().weekday(),
                                 "tz": time.strftime("%Z"), "utc_offset_min": offset // 60}
                if local:      # where updates come from is set on the show laptop only
                    with monitor.lock:
                        upd = dict(monitor.updates)
                    snap["update"] = {"auto": upd["auto"], "repo": upd["repo"], "built_in": UPDATE_REPO, "has_token": bool(upd["token"]),
                                      "status": UPDATE_STATUS["text"], "at": UPDATE_STATUS["at"], "exe": FROZEN}
                snap["show"] = {"file": monitor.current_show}
                snap["local_subnets"] = [n["scan"] for n in cached_networks() if n["scan"]] or \
                    [ip.rsplit(".", 1)[0] + ".0/24" for ip in ips]
                self.send_json(200, snap)
                return
            if path in ("/api/inventory", "/api/inventory.csv", "/inventory/packing") and inventory is not None:
                if not self.can_control():   # serials, MACs, where the gear is: laptop or a PIN phone only
                    if path == "/api/inventory":
                        self.send_json(403, {"error": "View-only: unlock with the phone PIN to see the inventory."})
                    else:
                        self.send_body(403, "View-only: unlock with the phone PIN to see the inventory.", "text/plain; charset=utf-8")
                    return
                if path == "/api/inventory":
                    st = inventory.state()
                    st["can_edit"], st["can_control"] = self.can_edit(), self.can_control()
                    self.send_json(200, st)
                elif path == "/api/inventory.csv":
                    self.send_body(200, "\ufeff" + inventory.export_csv(), "text/csv; charset=utf-8",
                                   {"Content-Disposition": 'attachment; filename="inventory.csv"'})
                else:
                    q = dict(parse_qsl(urlparse(self.path).query))
                    self.send_body(200, packing_html(inventory, q.get("show")), "text/html; charset=utf-8")
                return
            if path in ("/api/history", "/report"):   # graphs and the post-show report (viewing is fine from any screen)
                q = dict(parse_qsl(urlparse(self.path).query))
                hist = monitor.history
                if hist is None:
                    self.send_json(503, {"error": "History isn't running."})
                    return
                try:
                    if path == "/report":
                        t0, t1 = hist._range(q)
                        self.send_body(200, report_html(hist.report_data(t0, t1, q.get("all") != "1")), "text/html; charset=utf-8")
                    elif q.get("id"):
                        self.send_json(200, hist.device(q["id"], q))
                    else:
                        self.send_json(200, hist.overview(q))
                except ValidationError as exc:
                    if path == "/report":
                        self.send_body(400, "Show Monitor report: %s" % exc, "text/plain; charset=utf-8")
                    else:
                        self.send_json(400, {"error": str(exc)})
                return
            m = re.match(r"^/api/matrix/([^/]+)$", path)
            if m:   # routing of a video matrix (viewing is fine from any screen)
                with monitor.lock:
                    dev = monitor._find(m.group(1))
                    dev = dict(dev) if dev else None
                if dev is None or dev.get("matrix", "none") == "none" or matrix is None:
                    self.send_json(404, {"error": "This device isn't set up as a video matrix."})
                else:
                    self.send_json(200, matrix.detail(dev))
                return
            m = re.match(r"^/api/switch/([^/]+)$", path)
            if m:   # all ports of a switch for the Ports view (viewing is fine from any screen)
                det = switches.detail(m.group(1))
                if det is None:
                    self.send_json(404, {"error": "No port readings for this device yet (is SNMP on for it?)."})
                else:
                    self.send_json(200, det)
                return
            m = re.match(r"^/agent/(windows|python)$", path)
            if m:   # signed agent for agents that update themselves (they verify the signature, so no login needed)
                bundle = agent_bundle()
                if not bundle or m.group(1) not in bundle:
                    self.send_json(404, {"error": "No signed agents in this Show Monitor."})
                else:
                    self.send_json(200, bundle[m.group(1)])
                return
            m = re.match(r"^/api/audio/([^/]+)$", path)
            if m:   # live levels for the audio big view (viewing is fine from any screen)
                with monitor.lock:
                    dev = monitor._find(m.group(1))
                    dev = dict(dev) if dev else None
                if not dev or (dev.get("audio_src") or "none") == "none":
                    self.send_json(404, {"error": "No audio levels set up for this device."})
                    return
                rdr = audio.reader(dev.get("audio_host") or dev["host"], dev.get("audio_port"), create=False)
                rt = monitor.runtime.get(dev["id"])
                self.send_json(200, {"live": bool(rdr and rdr.live()), "points": audio.points(dev, rdr),
                                     "states": {p["key"]: p.get("state") for p in (rt.aud_points if rt else [])},
                                     "silence_db": dev.get("audio_silence_db"), "loud_db": dev.get("audio_loud_db"),
                                     "error": (rdr.error if rdr else "") or ""})
                return
            if path in ("/api/shows", "/api/shows/export"):
                if self.forbid_if_readonly():
                    return
                if path == "/api/shows":
                    with monitor.lock:
                        self.send_json(200, {"current": monitor.current_show, "show_name": monitor.show_name,
                                             "devices": len(monitor.devices), "shows": monitor.list_shows()})
                    return
                from urllib.parse import unquote
                query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
                try:
                    data = monitor.export_show(unquote(query.get("file", "")) or None)
                except ValidationError as exc:
                    self.send_json(400, {"error": str(exc)})
                    return
                fname = re.sub(r"[^\w-]+", "-", data.get("show_name") or "show").strip("-") or "show"
                self.send_body(200, json.dumps(data, indent=2, ensure_ascii=False), "application/json; charset=utf-8",
                               {"Content-Disposition": 'attachment; filename="%s.showmonitor.json"' % fname})
                return
            if path == "/api/agent-check":
                if self.forbid_if_readonly():
                    return
                from urllib.parse import unquote
                query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
                host = unquote(query.get("host", "")).strip()
                if not host or " " in host:
                    self.send_json(400, {"error": "Enter the computer's IP address first."})
                    return
                self.send_json(200, stats.probe_now(host, query.get("port") or AGENT_PORT))
                return
            if path == "/api/audio-scan":
                if self.forbid_if_readonly():
                    return
                from urllib.parse import unquote
                query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
                host = unquote(query.get("host", "")).strip()
                if not host or " " in host:
                    self.send_json(400, {"error": "Enter the mixer's IP address first."})
                    return
                try:
                    port = int(query.get("port") or X32_PORT)
                except ValueError:
                    port = X32_PORT
                self.send_json(200, audio.scan(host, port))
                return
            m = re.match(r"^/api/cam/([^/]+)/live\.mp4$", path)
            if m:   # live video: like the pictures, any screen may watch
                self.live_video(m.group(1))
                return
            m = re.match(r"^/api/cam/([^/]+)/(frame\.jpg|stream|status)$", path)
            if m:   # camera pictures: viewing is fine from any screen (read-only)
                self.camera(m.group(1), m.group(2))
                return
            if path == "/api/alerts/chats":
                if self.forbid_if_readonly():
                    return
                self.send_json(200, {"chats": sorted(notifier.chats_seen.values(), key=lambda c: -c["at"]),
                                     "bot": notifier.status.get("telegram_bot", "")})
                return
            if path == "/api/ndi/sources":
                query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
                with monitor.lock:
                    hosts = [d["host"] for d in monitor.devices if d.get("cam_mode") == "ndi"]
                from urllib.parse import unquote
                hosts.append(unquote(query.get("host", "")))
                found = Ndi.sources(",".join(h for h in hosts if h), wait_ms=900)
                self.send_json(200, {"ok": found is not None, "error": Ndi.error if found is None else "",
                                     "version": Ndi.version, "sources": found or [], "ffmpeg": ffmpeg_available()})
                return
            if path == "/api/scan":
                self.send_json(200, scanner.status())
                return
            if path in ("/api/devices.csv", "/api/events.csv") and not self.can_control():
                # the device list (names, IPs, MACs, commands) and the log only for the laptop or a PIN phone
                self.send_body(403, "View-only: unlock with the phone PIN to download this.", "text/plain; charset=utf-8")
                return
            if path == "/api/devices.csv":
                name = "devices-%s.csv" % datetime.now().strftime("%Y%m%d-%H%M")
                self.send_body(200, "﻿" + monitor.export_devices_csv(), "text/csv; charset=utf-8",
                               {"Content-Disposition": 'attachment; filename="%s"' % name})
                return
            if path == "/api/events.csv":
                name = "show-log-%s.csv" % datetime.now().strftime("%Y%m%d-%H%M")
                self.send_body(200, "﻿" + monitor.export_events_csv(), "text/csv; charset=utf-8",
                               {"Content-Disposition": 'attachment; filename="%s"' % name})
                return
            self.send_json(404, {"error": "Not found"})

        def do_POST(self):
            path = urlparse(self.path).path
            try:
                # Acknowledging silences the alarm for everyone, so it needs control (laptop or a PIN phone):
                # people who only look can't quiet the show laptop
                if path == "/api/ack":
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    monitor.ack(data.get("id"))
                    self.send_json(200, {"ok": True})
                    return
                if path == "/api/check-now":
                    monitor.wake.set()
                    self.send_json(200, {"ok": True})
                    return
                if path == "/api/phone/login":
                    token, why = monitor.phone_login(self.read_json().get("pin"), self.client_address[0],
                                                     self.headers.get("User-Agent") or "")
                    if not token:
                        self.send_json(403, {"error": why})
                    else:
                        self.send_json(200, {"ok": True}, {"Set-Cookie": "sm_phone=%s; Max-Age=31536000; Path=/; HttpOnly; SameSite=Strict" % token})
                    return
                if path == "/api/phone/logout":
                    monitor.phone_logout(self.phone_token())
                    self.send_json(200, {"ok": True}, {"Set-Cookie": "sm_phone=; Max-Age=0; Path=/; HttpOnly; SameSite=Strict"})
                    return
                if path == "/api/phone/settings":
                    if not (self.client_is_local() or options.allow_remote_edit):
                        self.send_json(403, {"error": "Phone control is set up on the show laptop."})
                        return
                    monitor.phone_settings(self.read_json())
                    self.send_json(200, {"ok": True})
                    return
                if path == "/api/inventory/move" and inventory is not None:     # crew with the PIN can check gear in / out
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    self.send_json(200, {"ok": True, "moved": inventory.move(data.get("ids") or [], data.get("status"), data.get("show"))})
                    return
                if path in ("/api/maintenance", "/api/maintenance/end"):
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    ids = data.get("ids") if isinstance(data.get("ids"), list) else None
                    if path.endswith("/end"):
                        self.send_json(200, {"ok": True, "count": monitor.end_maint(ids)})
                    else:
                        self.send_json(200, dict(monitor.start_maint(ids, data.get("minutes"), data.get("until"), data.get("note")), ok=True))
                    return
                if path == "/api/report/send":
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    try:
                        t0, t1 = History._range({k: data.get(k) for k in ("from", "to") if data.get(k) is not None})
                        res = notifier.send_report(t0, t1, force=True)
                    except (ValueError, ValidationError) as exc:
                        self.send_json(400, {"error": str(exc)})
                        return
                    if not res:
                        self.send_json(400, {"error": "Set up Telegram or email first (🔔 Alerts on the show laptop)."})
                    else:
                        self.send_json(200, {"ok": all(v == "ok" for v in res.values()), "results": res})
                    return
                if path == "/api/alerts/mute":
                    if self.forbid_if_cannot_control():
                        return
                    minutes = int(self.read_json().get("minutes") or 0)
                    notifier.mute(max(0, min(minutes, 7 * 24 * 60)))
                    self.send_json(200, {"ok": True})
                    return
                if path == "/api/devices/bulk-power" or (path.startswith("/api/devices/") and len(path.split("/")) == 5 and
                                                         path.split("/")[4] in ("power", "input", "avmute", "button", "ptz", "matrix")):
                    if self.forbid_if_cannot_control():
                        return
                    self.control(path)
                    return
                if self.forbid_if_readonly():
                    return
                if path == "/api/devices":
                    dev = monitor.add_device(self.read_json())
                    self.send_json(200, {"ok": True, "device": public_device(dev)})
                elif path == "/api/devices/bulk":
                    added, errors = monitor.add_devices(self.read_json().get("devices"))
                    if errors:
                        self.send_json(400, {"error": "Fix the highlighted rows - nothing was added yet.", "errors": errors})
                    else:
                        self.send_json(200, {"ok": True, "added": len(added)})
                elif path == "/api/devices/bulk-update":
                    data = self.read_json()
                    n = monitor.bulk_update(data.get("ids") or [], data.get("changes") or {})
                    self.send_json(200, {"ok": True, "updated": n})
                elif path == "/api/devices/bulk-delete":
                    n = monitor.bulk_delete(self.read_json().get("ids") or [])
                    self.send_json(200, {"ok": True, "removed": n})
                elif path == "/api/scan":
                    data = self.read_json()
                    self.send_json(200, scanner.start(data.get("target"), data.get("timeout_ms", 500),
                                                      mode=data.get("mode") or "range", listen=data.get("listen", True),
                                                      identify=data.get("identify", True)))
                elif path == "/api/groups":
                    monitor.set_groups(self.read_json().get("groups") or [])
                    self.send_json(200, {"ok": True})
                elif path == "/api/move":
                    data = self.read_json()
                    try:
                        monitor.move_device(str(data.get("id") or ""), data.get("group"), data.get("before"))
                        self.send_json(200, {"ok": True})
                    except KeyError:
                        self.send_json(404, {"error": "Device not found"})
                elif path == "/api/new-devices/dismiss":
                    n = scanner.dismiss(self.read_json().get("ips"))
                    self.send_json(200, {"ok": True, "dismissed": n})
                elif path == "/api/test-check":
                    self.send_json(200, monitor.test_check(self.read_json()))
                elif path == "/api/alerts":
                    data = self.read_json()
                    with monitor.lock:
                        monitor.alerts = clean_alerts(data, monitor.alerts)
                    monitor.save()
                    self.send_json(200, {"ok": True})
                elif path == "/api/alerts/test":
                    data = self.read_json()
                    channel = data.get("channel")
                    if channel == "heartbeat":
                        res = notifier.heartbeat()
                        self.send_json(200, {"ok": res == "ok", "message": "watchdog pinged" if res == "ok" else res})
                    elif channel == "telegram":
                        cfg = notifier.cfg()
                        try:
                            bot = telegram_call(cfg["telegram_token"], "getMe")
                        except ValueError as exc:
                            self.send_json(200, {"ok": False, "message": "Telegram: %s" % exc})
                            return
                        if not cfg.get("telegram_chats"):
                            self.send_json(200, {"ok": False, "message": "Bot @%s works. Now send it a message from Telegram, then press Find my chat."
                                                 % bot.get("username", "?")})
                            return
                        res = notifier.notify("✅ Test from Show Monitor. Alerts will arrive here.\n\n" + notifier.status_text(), "test", force=True)
                        r = res.get("telegram", "")
                        self.send_json(200, {"ok": r == "ok", "message": ("Sent via @%s" % bot.get("username", "?")) if r == "ok" else r})
                    elif channel == "ntfy":
                        cfg = notifier.cfg()
                        if not cfg.get("ntfy_topic"):
                            self.send_json(200, {"ok": False, "message": "Set a topic first (press Random)."})
                            return
                        try:
                            notifier.ntfy_publish(cfg, "test", "✅ Test from Show Monitor. Alerts will arrive here.\n\n" +
                                                  _plain(notifier.status_text()), "ok")
                            self.send_json(200, {"ok": True, "message": "Sent to topic %s" % cfg["ntfy_topic"]})
                        except ValueError as exc:
                            self.send_json(200, {"ok": False, "message": str(exc)})
                    elif channel == "email":
                        try:
                            send_email(notifier.cfg(), "[Show Monitor] %s: test" % notifier.site(),
                                       "Test from Show Monitor. Alerts will arrive here.\n\n" + _plain(notifier.status_text()))
                            self.send_json(200, {"ok": True, "message": "Email sent"})
                        except ValueError as exc:
                            self.send_json(200, {"ok": False, "message": str(exc)})
                    else:
                        self.send_json(400, {"error": "Unknown channel"})
                elif path == "/api/schedule":
                    entries = clean_schedule(self.read_json().get("entries"))
                    with monitor.lock:
                        monitor.schedule = entries
                    monitor.save()
                    self.send_json(200, {"ok": True, "entries": entries})
                elif path == "/api/schedule/run":
                    data = self.read_json()
                    with monitor.lock:
                        entry = next((dict(e) for e in monitor.schedule if e["id"] == data.get("id")), None)
                    if entry is None:
                        entry = (clean_schedule([data.get("entry")]) or [None])[0] if data.get("entry") else None
                    if entry is None:
                        self.send_json(404, {"error": "Schedule line not found - save it first."})
                    else:
                        self.send_json(200, dict(notifier.run_schedule(entry, manual=True), ok=True))
                elif path == "/api/cam-test":
                    self.send_json(200, monitor.test_camera(self.read_json()))
                elif path.startswith("/api/shows/"):
                    data, action = self.read_json(), path.rsplit("/", 1)[-1]
                    if action == "save-as":
                        self.send_json(200, {"ok": True, "file": monitor.save_show_as(data.get("name"))})
                    elif action == "open":
                        self.send_json(200, dict(monitor.open_show(str(data.get("file") or "")), ok=True))
                    elif action == "new":
                        self.send_json(200, dict(monitor.new_show(data.get("name"), str(data.get("from") or "")), ok=True))
                    elif action == "delete":
                        monitor.delete_show(str(data.get("file") or ""))
                        self.send_json(200, {"ok": True})
                    elif action == "rename":
                        monitor.rename_show(str(data.get("file") or ""), data.get("name"))
                        self.send_json(200, {"ok": True})
                    elif action == "import":
                        self.send_json(200, dict(monitor.import_show(data.get("data"), data.get("name") or ""), ok=True))
                    else:
                        self.send_json(404, {"error": "Not found"})
                elif path == "/api/updates":
                    if not (self.client_is_local() or options.allow_remote_edit):
                        self.send_json(403, {"error": "Updates are set up on the show laptop."})
                        return
                    data = self.read_json()
                    with monitor.lock:
                        monitor.updates = clean_updates(data, monitor.updates)
                    monitor.save()
                    self.send_json(200, {"ok": True})
                elif path == "/api/inventory" and inventory is not None:
                    self.send_json(200, {"ok": True, "item": inventory.save_item(self.read_json())})
                elif path == "/api/inventory/delete" and inventory is not None:
                    self.send_json(200, {"ok": True, "deleted": inventory.delete(self.read_json().get("ids"))})
                elif path == "/api/inventory/import" and inventory is not None:
                    self.send_json(200, dict(inventory.import_csv(self.read_json().get("csv")), ok=True))
                elif path == "/api/inventory/from-devices" and inventory is not None:
                    self.send_json(200, dict(inventory.from_devices(self.read_json().get("ids")), ok=True))
                elif path == "/api/matrix-test":
                    self.send_json(200, monitor.test_matrix(self.read_json()))
                elif path == "/api/snmp-test":
                    self.send_json(200, monitor.test_snmp(self.read_json()))
                elif path == "/api/ptz-test":
                    self.send_json(200, monitor.test_ptz(self.read_json()))
                elif path == "/api/scan/cancel":
                    scanner.cancel()
                    self.send_json(200, {"ok": True})
                elif path == "/api/settings":
                    monitor.update_settings(self.read_json())
                    self.send_json(200, {"ok": True})
                elif path == "/api/reorder":
                    ids = self.read_json().get("ids") or []
                    monitor.reorder([str(i) for i in ids])
                    self.send_json(200, {"ok": True})
                elif path == "/api/import":
                    text = str(self.read_json().get("csv") or "")
                    added, errors = monitor.import_devices_csv(text)
                    self.send_json(200, {"ok": True, "added": added, "errors": errors})
                elif path == "/api/events/clear":
                    with monitor.lock:
                        monitor.events.clear()
                    self.send_json(200, {"ok": True})
                else:
                    self.send_json(404, {"error": "Not found"})
            except ValidationError as exc:
                self.send_json(400, {"error": str(exc)})

        def do_PUT(self):
            path = urlparse(self.path).path
            if not path.startswith("/api/devices/"):
                self.send_json(404, {"error": "Not found"})
                return
            if self.forbid_if_readonly():
                return
            dev_id = path.rsplit("/", 1)[-1]
            try:
                dev = monitor.update_device(dev_id, self.read_json())
                self.send_json(200, {"ok": True, "device": public_device(dev)})
            except KeyError:
                self.send_json(404, {"error": "Device not found"})
            except ValidationError as exc:
                self.send_json(400, {"error": str(exc)})

        def do_DELETE(self):
            path = urlparse(self.path).path
            if not path.startswith("/api/devices/"):
                self.send_json(404, {"error": "Not found"})
                return
            if self.forbid_if_readonly():
                return
            try:
                monitor.delete_device(path.rsplit("/", 1)[-1])
                self.send_json(200, {"ok": True})
            except KeyError:
                self.send_json(404, {"error": "Device not found"})

    return Handler


# --------------------------------------------------------------------------- #
#  Signed agent updates: RSA (PKCS#1 v1.5, SHA-256) in plain Python
# --------------------------------------------------------------------------- #

_SHA256_INFO = bytes.fromhex("3031300d060960864801650304020105000420")
AGENT_FILES = {"windows": ("ShowMonitorAgent.ps1", r'\$AgentVersion = "([\d.]+)"'),
               "python": ("show_monitor_agent.py", r'AGENT_VERSION = "([\d.]+)"')}


def _emsa(digest, k):
    t = _SHA256_INFO + digest
    return b"\x00\x01" + b"\xff" * (k - len(t) - 3) + b"\x00" + t


def rsa_sign(data, key):
    n, d = int(key["n"], 16), int(key["d"], 16)
    k = (n.bit_length() + 7) // 8
    m = int.from_bytes(_emsa(hashlib.sha256(data).digest(), k), "big")
    return pow(m, d, n).to_bytes(k, "big")


def rsa_verify(data, sig, n, e=65537):
    k = (n.bit_length() + 7) // 8
    if len(sig) != k:
        return False
    return pow(int.from_bytes(sig, "big"), e, n).to_bytes(k, "big") == _emsa(hashlib.sha256(data).digest(), k)


def load_signing_key(path=SIGNING_KEY_PATH):
    try:
        with open(path, encoding="utf-8") as fh:
            key = json.load(fh)
        int(key["n"], 16), int(key["d"], 16)
        return key
    except (OSError, ValueError, KeyError, TypeError):
        return None


def sign_agents(folder, key):
    """{kind: {version, file, code (base64), sig (base64)}} for the agent files in folder."""
    out = {}
    for kind, (name, pattern) in AGENT_FILES.items():
        with open(os.path.join(folder, name), "rb") as fh:
            code = fh.read().replace(b"\r\n", b"\n")
        m = re.search(pattern.encode(), code)
        out[kind] = {"version": m.group(1).decode() if m else "0", "file": name,
                     "code": base64.b64encode(code).decode(), "sig": base64.b64encode(rsa_sign(code, key)).decode()}
    return out


_AGENT_CACHE = {"key": None, "bundle": None}


def agent_bundle():
    """The signed agents this Show Monitor hands out: built in (release), or signed on the fly (working copy with the key)."""
    if AGENT_BUNDLE:
        if _AGENT_CACHE["bundle"] is None:
            import gzip
            _AGENT_CACHE["bundle"] = json.loads(gzip.decompress(base64.b64decode("".join(AGENT_BUNDLE))).decode("utf-8"))
        return _AGENT_CACHE["bundle"]
    folder = os.path.join(BASE_DIR, "agent")
    key = load_signing_key()
    if not key or not os.path.isdir(folder):
        return None
    try:
        stamp = tuple(os.path.getmtime(os.path.join(folder, f)) for f, _p in AGENT_FILES.values())
    except OSError:
        return None
    if _AGENT_CACHE["key"] != stamp:
        _AGENT_CACHE["key"], _AGENT_CACHE["bundle"] = stamp, sign_agents(folder, key)
    return _AGENT_CACHE["bundle"]


# --------------------------------------------------------------------------- #
#  Self-update from GitHub, when Show Monitor opens
# --------------------------------------------------------------------------- #

def clean_updates(data, current):
    out = dict(current)
    if not isinstance(data, dict):
        return out
    if "auto" in data:
        out["auto"] = bool(data.get("auto"))
    if "repo" in data:
        out["repo"] = ", ".join(update_sources(str(data.get("repo") or "")))[:400]
    if data.get("clear_token"):
        out["token"] = ""
    elif data.get("token") not in (None, ""):
        out["token"] = str(data.get("token")).strip()[:200]
    return out


def update_sources(text):
    """'owner/repo, https://site/folder/' -> ['owner/repo', 'https://site/folder'] (GitHub repos and / or web addresses)."""
    out = []
    for s in re.split(r"[,\s]+", text or ""):
        s = s.strip().rstrip("/")
        if not s:
            continue
        m = re.match(r"^(?:https?://)?(?:www\.)?github\.com/([\w.-]+/[\w.-]+?)(?:\.git)?$", s)
        if m:
            s = m.group(1)
        elif re.fullmatch(r"[\w.-]+/[\w.-]+\.git", s):
            s = s[:-4]                     # "owner/name.git" copied from GitHub's clone address (seen on the Osaka Pi)
        if not (re.match(r"^https?://[^\s/]+", s) or re.fullmatch(r"[\w.-]+/[\w.-]+", s)):
            raise ValidationError("Update sources are a GitHub repo (owner/name) or a web address (https://...), separated by commas.")
        if s not in out:
            out.append(s)
    return out[:5]


def source_file(source, path, token="", limit=20 * 1024 * 1024, timeout=10):
    """One release file from a source: a GitHub repo, or a web folder (<address>/<file>)."""
    if not source.startswith(("http://", "https://")):
        return github_file(source, path, token, limit, timeout)
    url = source.rstrip("/") + "/" + path
    headers = {"User-Agent": "ShowMonitor/" + APP_VERSION}
    if token:
        headers.update({"Authorization": "Bearer " + token, "PRIVATE-TOKEN": token})    # GitHub-style / GitLab-style keys
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=timeout) as r:
            data = r.read(limit + 1)
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            raise ValueError("no %s at %s" % (path, source))
        if exc.code in (401, 403):
            raise ValueError(("%s refused the key (HTTP %d)" if token else "%s needs a login / key (HTTP %d)") % (source, exc.code))
        raise ValueError("%s answered HTTP %d" % (source, exc.code))
    except (urllib.error.URLError, OSError) as exc:
        raise ValueError("couldn't reach %s (%s)" % (urlparse(url).netloc, getattr(exc, "reason", exc)))
    if len(data) > limit:
        raise ValueError("the file at %s is too big" % source)
    return data


def latest_release(sources, token=""):
    """-> (source, latest.json) from the first source that answers."""
    problems = []
    for src in sources:
        try:
            info = json.loads(source_file(src, "latest.json", token, limit=64 * 1024, timeout=6).decode("utf-8"))
            if isinstance(info, dict) and info.get("version"):
                return src, info
            problems.append("%s: latest.json doesn't say a version" % src)
        except (ValueError, UnicodeDecodeError) as exc:
            problems.append(str(exc))
    raise ValueError("; ".join(problems) or "no update source set")


def version_tuple(v):
    return tuple(int(x) for x in re.findall(r"\d+", str(v or "")))[:4]


def github_file(repo, path, token="", limit=20 * 1024 * 1024, timeout=10):
    """One file from the repo's default branch (public repos, or private ones with a read-only key)."""
    url = "%s/repos/%s/contents/%s" % (UPDATE_API.rstrip("/"), repo, path)
    headers = {"Accept": "application/vnd.github.raw", "User-Agent": "ShowMonitor/" + APP_VERSION}
    if token:
        headers["Authorization"] = "Bearer " + token
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=timeout) as r:
            data = r.read(limit + 1)
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            raise ValueError("no release files at github.com/%s (is the repo name right? a private repo needs a key)" % repo)
        if exc.code == 401:
            raise ValueError("GitHub didn't accept the key (wrong or expired)")
        if exc.code in (403, 429):
            # 403 is also "this key may not read this repo" (a fine-grained key without Contents: Read-only):
            # only GitHub's own words / counter tell a real limit apart (Osaka, 16 Oct 2026, said "too many checks")
            try:
                why = str(json.loads(exc.read(4096).decode("utf-8", "replace")).get("message") or "").strip()
            except (ValueError, OSError, AttributeError):
                why = ""
            left = (exc.headers.get("X-RateLimit-Remaining") if exc.headers else None) or ""
            if exc.code == 429 or left.strip() == "0" or "rate limit" in why.lower():
                raise ValueError("GitHub says too many checks from this network - try again later")
            raise ValueError("GitHub refused %s for github.com/%s%s" % (
                "the key" if token else "the check", repo, (" (%s)" % why[:150]) if why else "") +
                (" - the key needs Contents: Read-only on that repo" if token else " - a private repo needs a read-only key"))
        raise ValueError("GitHub answered HTTP %d" % exc.code)
    except (urllib.error.URLError, OSError) as exc:
        raise ValueError("couldn't reach GitHub, no internet? (%s)" % getattr(exc, "reason", exc))
    if len(data) > limit:
        raise ValueError("the file on GitHub is too big")
    return data


def _update_config(config_path):
    cfg = {"auto": True, "repo": "", "token": ""}
    try:
        with open(config_path, encoding="utf-8") as fh:
            cfg = clean_updates(json.load(fh).get("updates") or {}, cfg)
    except (OSError, ValueError, AttributeError, ValidationError):
        pass
    cfg["repo"] = cfg["repo"] or UPDATE_REPO
    return cfg


def _skipped():
    try:
        with open(os.path.join(BACKUP_DIR, "skip.json"), encoding="utf-8") as fh:
            return [str(v) for v in json.load(fh)]
    except (OSError, ValueError, TypeError):
        return []


def _skip(version):
    with open(os.path.join(BACKUP_DIR, "skip.json"), "w", encoding="utf-8") as fh:
        json.dump(sorted(set(_skipped() + [version])), fh)


def _prune_backups(keep=5):
    import shutil
    try:
        olds = sorted((d for d in os.listdir(BACKUP_DIR) if re.fullmatch(r"v[\d.]+", d)), key=version_tuple)
    except OSError:
        return
    for d in olds[:-keep]:
        shutil.rmtree(os.path.join(BACKUP_DIR, d), ignore_errors=True)


def _wait(proc):
    while True:
        try:
            return proc.wait()
        except KeyboardInterrupt:
            continue      # Ctrl+C reaches the running version too: wait until it has stopped


def check_for_update(options):
    """When Show Monitor opens: if GitHub has a newer version, keep this one in backup/vX.Y.Z, put the new one in
    its place and run it. If the new one crashes while starting, put the old one back. Returns if there's nothing to do."""
    import shutil
    if os.environ.get("SHOWMON_NO_UPDATE") or options.no_update:
        return
    if os.path.exists(os.path.join(BASE_DIR, "make_release.py")):
        UPDATE_STATUS.update(at=now_ts(), text="this is the working copy (development folder): it never updates itself")
        return                                        # never overwrite the source we develop in, whatever Settings say
    cfg = _update_config(options.config)
    if not cfg["repo"]:
        return                                        # no update source built in or set
    if FROZEN:
        UPDATE_STATUS.update(at=now_ts(), text="the .exe version doesn't update itself - use show_monitor.py for automatic updates")
        return
    if not cfg["auto"]:
        UPDATE_STATUS.update(at=now_ts(), text="automatic updates are off")
        return
    script = os.path.abspath(__file__)
    print("Checking for a new version...", end=" ", flush=True)
    try:
        try:
            sources = update_sources(cfg["repo"])
        except ValidationError as exc:
            raise ValueError(str(exc))
        src, info = latest_release(sources, cfg["token"])
        new = str(info.get("version") or "")
        if not version_tuple(new) or version_tuple(new) <= version_tuple(APP_VERSION):
            print("up to date (v%s)." % APP_VERSION)
            UPDATE_STATUS.update(at=now_ts(), text="up to date")
            return
        if new in _skipped():
            print("v%s is out, but it didn't start here last time - staying on v%s." % (new, APP_VERSION))
            UPDATE_STATUS.update(at=now_ts(), text="v%s is out but didn't start here last time - staying on v%s" % (new, APP_VERSION))
            return
        print("v%s found, downloading..." % new, end=" ", flush=True)
        data = source_file(src, "show_monitor.py", cfg["token"], timeout=30)
        if hashlib.sha256(data).hexdigest() != str(info.get("sha256") or "").lower():
            raise ValueError("the download doesn't match its fingerprint (damaged on the way?)")
        text = data.decode("utf-8")
        if ('APP_VERSION = "%s"' % new) not in text:
            raise ValueError("the downloaded file isn't version %s" % new)
        compile(text, "show_monitor.py", "exec")      # it must at least be valid Python
    except (ValueError, SyntaxError, UnicodeDecodeError, KeyError) as exc:
        print("couldn't update: %s. Carrying on with v%s." % (exc, APP_VERSION))
        UPDATE_STATUS.update(at=now_ts(), text="couldn't update: %s" % exc)
        return
    backup = os.path.join(BACKUP_DIR, "v" + APP_VERSION)
    try:
        os.makedirs(backup, exist_ok=True)
        shutil.copy2(script, os.path.join(backup, "show_monitor.py"))
        tmp = script + ".new"
        with open(tmp, "wb") as fh:
            fh.write(data)
        os.replace(tmp, script)
    except OSError as exc:
        print("couldn't install it (%s). Carrying on with v%s." % (exc, APP_VERSION))
        UPDATE_STATUS.update(at=now_ts(), text="couldn't install v%s: %s" % (new, exc))
        return
    _prune_backups()
    print("installed (from %s). The old version is kept in %s" % (src, backup))
    sys.exit(_run_updated(script, APP_VERSION, new, backup))


def _run_updated(script, old, new, backup):
    import shutil
    flag = os.path.join(BACKUP_DIR, ".started-" + new)
    try:
        os.remove(flag)
    except OSError:
        pass
    print("Starting v%s..." % new, flush=True)
    started = time.time()
    code = _wait(subprocess.Popen([sys.executable, script] + sys.argv[1:],
                                  env=dict(os.environ, SHOWMON_NO_UPDATE="1", SHOWMON_UPDATED_FROM=old)))
    if code in (0, PORT_BUSY_EXIT) or os.path.exists(flag) or time.time() - started > 120:
        return code
    print("! v%s didn't start (exit code %s). Going back to v%s - it won't try v%s again." % (new, code, old, new))
    try:
        shutil.copy2(os.path.join(backup, "show_monitor.py"), script)
        _skip(new)
    except OSError as exc:
        print("! Couldn't put v%s back (%s). It's in %s: copy it over show_monitor.py." % (old, exc, backup))
        return code
    return _wait(subprocess.Popen([sys.executable, script] + sys.argv[1:],
                                  env=dict(os.environ, SHOWMON_NO_UPDATE="1", SHOWMON_ROLLED_BACK=new)))


def main():
    parser = argparse.ArgumentParser(description="%s - live device monitor for show networks" % APP_NAME)
    parser.add_argument("--port", type=int, default=8765, help="dashboard port (default 8765)")
    parser.add_argument("--local-only", action="store_true",
                        help="only allow this computer to open the dashboard")
    parser.add_argument("--allow-remote-edit", action="store_true",
                        help="let other devices on the network add/edit devices (default: view + ack only)")
    parser.add_argument("--no-browser", action="store_true", help="don't open the browser on start")
    parser.add_argument("--config", default=CONFIG_PATH, help="path to devices.json")
    parser.add_argument("--no-update", action="store_true", help="don't check GitHub for a new version this time")
    options = parser.parse_args()
    options.host = "127.0.0.1" if options.local_only else "0.0.0.0"

    check_for_update(options)          # may install a new version and run that instead (never returns then)
    SM_PORT[0] = options.port
    monitor = Monitor(options.config)
    updated_from, rolled_back = os.environ.get("SHOWMON_UPDATED_FROM"), os.environ.get("SHOWMON_ROLLED_BACK")
    if updated_from:
        UPDATE_STATUS.update(at=now_ts(), text="updated from v%s to v%s when it opened" % (updated_from, APP_VERSION))
        monitor.add_event("INFO", None, "Show Monitor updated from v%s to v%s (old version kept in the backup folder)"
                          % (updated_from, APP_VERSION))
    if rolled_back:
        UPDATE_STATUS.update(at=now_ts(), text="v%s didn't start here, so it went back to v%s" % (rolled_back, APP_VERSION))
        monitor.add_event("INFO", None, "update to v%s failed to start - went back to v%s" % (rolled_back, APP_VERSION))
    try:
        notifier = Notifier(monitor, options.port)
        monitor.notifier = notifier
        History(monitor)
        server = QuietServer((options.host, options.port),
                             make_handler(monitor, options, Scanner(monitor), CameraHub(monitor), notifier, PtzHub(monitor),
                                          AudioHub(monitor), StatsHub(monitor), SwitchHub(monitor), MatrixHub(monitor),
                                          Inventory(monitor), LiveHub(monitor)))
    except OSError as exc:
        print("! Could not start on port %d (%s)." % (options.port, exc))
        print("  Show Monitor is probably already running in another window.")
        print("  Close ALL other Show Monitor windows, then start it again.")
        print("  (Or run on another port: py show_monitor.py --port 8766)")
        if IS_WINDOWS and not sys.stdin.closed:
            try:
                input("Press Enter to close...")
            except EOFError:
                pass
        sys.exit(PORT_BUSY_EXIT)
    server.daemon_threads = True

    worker = threading.Thread(target=monitor.loop, name="checker", daemon=True)
    worker.start()
    notifier.start()
    report_stuck(monitor)                 # the last run froze and quit? say so (alerts too)
    stuck_guard(monitor)                  # as a service: quit (and get restarted) if the checks ever freeze
    threading.Thread(target=local_networks, daemon=True).start()  # warm up network detection

    # 127.0.0.1, not "localhost": on Windows "localhost" tries IPv6 first and every request waits ~0.3 s for it
    local_url = "http://127.0.0.1:%d" % options.port
    print("=" * 60)
    print("  %s %s" % (APP_NAME, APP_VERSION))
    print("  Devices : %d   (config: %s)" % (len(monitor.devices), options.config))
    print("  Open    : %s" % local_url)
    if not options.local_only:
        for ip in local_ipv4_addresses():
            print("  Phones  : http://%s:%d" % (ip, options.port))
        if not options.allow_remote_edit:
            print("  (Other devices can view; acknowledging / control need the phone PIN; editing is laptop-only)")
    print("  Logs    : %s" % LOG_DIR)
    print("  Page    : %s" % load_dashboard()[1])
    print("  Python  : %s" % sys.version.split()[0])
    print("  Stop    : close this window or press Ctrl+C")
    print("=" * 60)

    if updated_from:     # tell the copy that installed us that we started fine (so it doesn't roll back)
        try:
            open(os.path.join(BACKUP_DIR, ".started-" + APP_VERSION), "w").close()
        except OSError:
            pass
    if not options.no_browser:
        threading.Timer(1.0, lambda: webbrowser.open(local_url)).start()

    try:
        server.serve_forever(poll_interval=0.5)
    except KeyboardInterrupt:
        pass
    finally:
        monitor.stop_flag.set()
        monitor.wake.set()
        server.server_close()
        print("Stopped.")


if __name__ == "__main__":
    main()
