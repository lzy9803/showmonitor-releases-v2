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
import hmac
import io
import ipaddress
import json
import math
import os
import platform
import re
import shutil
import signal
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
APP_VERSION = "2.1.16"

IS_WINDOWS = platform.system() == "Windows"
IS_MAC = platform.system() == "Darwin"
# True for the old one-file .exe (PyInstaller with the program inside). The company .exe (tools/exe/launcher.py) only runs
# show_monitor.py next to it (SHOWMON_LAUNCHER): that's a normal script that keeps updating itself.
FROZEN = getattr(sys, "frozen", False) and not os.environ.get("SHOWMON_LAUNCHER")

# Where user data lives (next to the script / exe) and where bundled files live
BASE_DIR = os.path.dirname(sys.executable if FROZEN else os.path.abspath(__file__))
RES_DIR = getattr(sys, "_MEIPASS", BASE_DIR)
CONFIG_PATH = os.path.join(BASE_DIR, "devices.json")
LOG_DIR = os.path.join(BASE_DIR, "logs")
DASHBOARD_FILE = "dashboard.html"  # optional override; the dashboard is built into this file

# The dashboard page, built in (gzip + base64) so the program works as a single file.
DASHBOARD_B64 = (
    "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"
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


def photo_grab(dev, timeout=20, light=False):
    """📷 One sharp picture for a slot message, light on the computer (Boss 21 Oct 2026: the Osaka Pi also runs Companion).
    RTSP / ffmpeg cameras: ffmpeg decodes only key frames of the main stream (-skip_frame nokey) and stops after the first,
    2 decoder threads, at the lowest CPU priority (nice 19 / below normal). The live-view pipeline that camera_grab uses
    decodes every frame (and several at once) until a picture comes out. Other modes (snapshot / MJPEG / NDI) cost little:
    the normal grab. light = the sub stream (Sub stream URL; the main one when there is none): smaller, almost no CPU.
    -> (ok, label or why, jpg)."""
    if dev.get("cam_mode") != "ffmpeg":
        return camera_grab(dev)
    exe = find_ffmpeg()
    if not exe:
        return False, "ffmpeg not found - put ffmpeg.exe next to show_monitor.py (see README)", None
    if not str(dev.get("cam_url") or "").strip():
        return False, "no camera address set", None
    pw = dev.get("cam_password") or ""
    sub = bool(light and dev.get("cam_url_sd"))
    src = live_source(dev, "sd" if sub else "hd")
    cmd = [exe, "-hide_banner", "-loglevel", "error", "-nostdin", "-threads", "2", "-skip_frame", "nokey"]
    if src.lower().startswith("rtsp"):
        cmd += ["-rtsp_transport", "tcp"]
    cmd += ["-i", src, "-an", "-frames:v", "1", "-vf", "scale='min(1920,iw)':-2", "-q:v", "3", "-f", "image2", "-c:v", "mjpeg", "pipe:1"]
    if IS_WINDOWS:
        kwargs = {"creationflags": 0x08000000 | 0x00004000}        # no window, BELOW_NORMAL_PRIORITY_CLASS
    else:
        kwargs = {"preexec_fn": lambda: os.nice(19)}               # the lowest priority: Companion and the checks come first
    try:
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout, **kwargs)
    except subprocess.TimeoutExpired:
        return False, "no picture after %d s - check the camera" % timeout, None
    if r.stdout[:2] == b"\xff\xd8":
        return True, "key frame from the %s stream" % ("sub" if sub else "main"), r.stdout
    return False, ffmpeg_hint(r.stderr.decode("utf-8", "replace"), None, pw) or "no picture from the camera", None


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


SELF_POWER_GRACE = 300      # s after a "Should be on" window opens before an off self-powered device is a problem (boot time)


def self_power_may_be_off(dev, now=None):
    """A device that switches on / off by itself (a timer, the venue: Boss 21 Oct 2026, Osaka's media servers) may be off now:
    no "Should be on" window, outside it, or in its first 5 minutes."""
    if not dev.get("self_power"):
        return False
    hours = str(dev.get("on_hours") or "").strip()
    if not hours:
        return True
    now = now or datetime.now()
    return not audio_hours_now(hours, now) or not audio_hours_now(hours, now - timedelta(seconds=SELF_POWER_GRACE))


def normalize_link(text):
    """Another Show Monitor's address as typed ("192.168.60.151", "192.168.60.151:8765", "http://…") -> "http://host:port/"."""
    t = str(text or "").strip()
    if not t:
        raise ValidationError("Type the other Show Monitor's address, e.g. 192.168.60.151:8765")
    if "://" not in t:
        t = "http://" + t
    u = urlparse(t)
    host = u.hostname or ""
    if u.scheme not in ("http", "https") or not re.fullmatch(r"[A-Za-z0-9.\-]{1,253}|[0-9A-Fa-f:]{2,39}", host):
        raise ValidationError("That isn't an address: type it like 192.168.60.151:8765 (or http://name:8765).")
    try:
        port = u.port or (443 if u.scheme == "https" else 8765)
    except ValueError:
        raise ValidationError("The port after the ':' must be a number (Show Monitor uses 8765).")
    return "%s://%s:%d/" % (u.scheme, "[%s]" % host if ":" in host else host, port)


def clean_connections(items):
    """Other Show Monitors this computer connects to (machine level, like updates): [{name, url, last}] <= 20, newest first."""
    out, seen = [], set()
    for x in (items or [])[:40]:
        if not isinstance(x, dict):
            continue
        try:
            url = normalize_link(x.get("url"))
        except ValidationError:
            continue
        if url in seen:
            continue
        seen.add(url)
        try:
            last = float(x.get("last") or 0)
        except (TypeError, ValueError):
            last = 0.0
        out.append({"name": str(x.get("name") or "").strip()[:60] or urlparse(url).hostname, "url": url, "last": last})
    return sorted(out, key=lambda c: -c["last"])[:20]


def probe_link(url, timeout=4.0):
    """Does a Show Monitor answer there? -> {ok, show_name, version, devices, problems} or {ok: False, error}."""
    try:
        req = urllib.request.Request(url + "api/state", headers={"User-Agent": "ShowMonitor/" + APP_VERSION})
        data = json.loads(urllib.request.urlopen(req, timeout=timeout).read())
        devs = data.get("devices") or []
        return {"ok": True, "show_name": str(data.get("show_name") or ""), "version": str(data.get("version") or ""), "devices": len(devs),
                "problems": len([d for d in devs if d.get("state") in ("down", "nosignal")])}
    except (ValueError, KeyError, AttributeError):
        return {"ok": False, "error": "something answers there, but it isn't a Show Monitor"}
    except Exception as exc:
        why = str(getattr(exc, "reason", "") or exc)
        return {"ok": False, "error": "no answer (%s) - is the VPN on and the address right?" % why[:80]}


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
    tags = "," + "".join("s" if isinstance(a, str) else "f" if isinstance(a, float) else "i" for a in args)
    out = pad(addr.encode()) + pad(tags.encode())
    for a in args:
        out += pad(a.encode()) if isinstance(a, str) else struct.pack(">f", a) if isinstance(a, float) else struct.pack(">i", a)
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


# The virtual mixer (Mixer window): every strip's fader / mute / name, kept in sync with /xremote.
# key -> (OSC base, default name); DCAs have no "/mix" part and no meter.
X32_STRIPS = [("ch", 32, "/ch/%02d", "Ch %d"), ("aux", 8, "/auxin/%02d", "Aux in %d"), ("fx", 8, "/fxrtn/%02d", "FX return %d"),
              ("bus", 16, "/bus/%02d", "Bus %d"), ("mtx", 6, "/mtx/%02d", "Matrix %d"), ("dca", 8, "/dca/%d", "DCA %d")]
X32_MIX_MAINS = [("main", "/main/st", "Main LR"), ("mono", "/main/m", "Mono / Centre")]
X32_SCENES = 100
X32_MIX_ACTIVE_S = 15        # the window asks every second; sync stops this long after the last ask (unless "watch" is on)
X32_MIX_QUIET_S = 2.0        # a fader moved in one go = one log line, written this long after it stopped
X32_ASK_GAP_S = 0.05         # 8 questions per gap: a real M32C dropped answers when ~340 were asked at once (Osaka, 30 Oct 2026)
X32_MIX_RETRY_S = 2.0        # values still missing are asked again this long after the last question went out
X32_SET_HOLD_S = 0.8         # after Show Monitor sets a value, other values for it are the desk's late old answers (a real M32C
                             # answered a question sent right after a mute with "unmuted": MUTE lit only on the 2nd click)
X32_SET_CONFIRM_S = 1.0      # ... and it's asked back this long after the set


def x32_strips():
    """key -> {kind, n, fader path, on path, name path, default name} for every strip the Mixer window shows."""
    out = {}
    for kind, count, base, default in X32_STRIPS:
        for i in range(1, count + 1):
            b = base % i
            mix = b if kind == "dca" else b + "/mix"
            out["%s%d" % (kind, i)] = {"kind": kind, "n": i, "fader": mix + "/fader", "on": mix + "/on",
                                       "name": b + "/config/name", "color": b + "/config/color", "default": default % i}
    for key, base, default in X32_MIX_MAINS:
        out[key] = {"kind": key, "n": 0, "fader": base + "/mix/fader", "on": base + "/mix/on", "name": base + "/config/name",
                    "color": base + "/config/color", "default": default}
    return out


X32_STRIP_INFO = x32_strips()


def x32_fader_db(f):
    """The desk's fader position (0..1) -> dB, the X32 / M32 fader law (0 = -oo, shown as -90)."""
    f = max(0.0, min(1.0, float(f)))
    if f >= 0.5:
        return f * 40 - 30
    if f >= 0.25:
        return f * 80 - 50
    if f >= 0.0625:
        return f * 160 - 70
    return f * 480 - 90


def x32_db_fader(db):
    """dB -> fader position, rounded to the desk's 1024 steps (-90 or less = all the way down, +10 = the top)."""
    db = max(-90.0, min(10.0, float(db)))
    if db < -60:
        f = (db + 90) / 480
    elif db < -30:
        f = (db + 70) / 160
    elif db < -10:
        f = (db + 50) / 80
    else:
        f = (db + 30) / 40
    return round(max(0.0, min(1.0, f)) * 1023) / 1023


def x32_db_text(f):
    db = x32_fader_db(f)
    return "-oo" if db <= -89.9 else "%+.1f dB" % db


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
        # virtual mixer: read only while a Mixer window is open (mix_until) or a device asks to watch the desk (mix_watch)
        self.mix_lock = threading.Lock()
        self.mix, self.mix_until, self.mix_watch, self.mix_queue = {}, 0.0, False, []
        self.mix_paths = {}            # OSC path -> (key, field)
        for key, st in X32_STRIP_INFO.items():
            self.mix_paths[st["fader"]] = (key, "fader")
            self.mix_paths[st["on"]] = (key, "on")
            self.mix_paths[st["color"]] = (key, "color")      # the scribble strip's colour (0-15, 8+ = inverted)
            if st["kind"] == "dca":
                self.mix_paths[st["name"]] = (key, "name")
        for i in range(X32_SCENES):
            self.mix_paths["/-show/showfile/scene/%03d/name" % i] = ("scene", i)
        self.mix_paths["/-show/prepos/current"] = ("scene", "current")
        self.scenes, self.scene_cur, self.scenes_at = {}, None, 0.0
        self.ours = {}                 # (key, field) -> [(value, time)]: what Show Monitor set lately (its echo isn't "changed on the desk";
                                       # a quick drag sends several values, and the desk may answer an older one after the next is sent)
        self.pending = {}              # (key, field) -> {old, new, at, by}: changes waiting to be logged
        self.quiet_until = 0.0         # after a scene recall: the flood of changes isn't logged one by one
        self.sock, self.xremote_at = None, 0.0
        self._name_queue, self.next_ask, self.next_missing, self.missing_tries = [], 0.0, 0.0, 0
        self.held = {}                 # (key, field) -> (value Show Monitor set, until): the desk's other answers ignored till then
        self.confirm = {}              # OSC path -> when to ask it back after a set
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

    # ----- virtual mixer -----
    def mix_active(self):
        return self.mix_watch or time.time() < self.mix_until

    def mix_want(self):
        """A Mixer window is open: keep the faders / mutes in sync for a while."""
        self.mix_until = time.time() + X32_MIX_ACTIVE_S
        self.last_use = time.time()

    def strip_name(self, key):
        st = X32_STRIP_INFO[key]
        n = self.names.get(key, "") if st["kind"] != "dca" else (self.mix.get(key) or {}).get("name", "")
        return n or ""

    def label(self, key):
        """'Ch 1 Main Audio L' (the number always, the desk's name when it has one)."""
        st = X32_STRIP_INFO[key]
        nm = self.strip_name(key)
        return st["default"] + (" " + nm if nm and nm != st["default"] else "")

    def _mix_got(self, key, field, val, by=None):
        """A value from the desk (a reply, an /xremote push) or one Show Monitor just set (by = who)."""
        now = time.time()
        with self.mix_lock:
            h = self.held.get((key, field))
            if by is None and h and now < h[1] and not (abs(h[0] - val) < 0.0006 if field == "fader" else h[0] == val):
                return             # the desk's late answer from before our set (asked again at X32_SET_CONFIRM_S)
            if key == "scene":
                if field == "current":
                    old, self.scene_cur = self.scene_cur, int(val)
                    if old is not None and old != self.scene_cur and by is None:     # a scene recalled on the desk: one line for it,
                        self.quiet_until = now + 5                                  # not one per fader it moved (before or after)
                        for k, p in list(self.pending.items()):
                            if p["by"] == "desk" and now - p["at"] < 1.5:
                                del self.pending[k]
                        self.pending[("scene", "current")] = {"old": old, "new": self.scene_cur, "at": now - X32_MIX_QUIET_S, "by": "desk"}
                else:
                    self.scenes[field] = str(val).strip()
                return
            s = self.mix.setdefault(key, {})
            old = s.get(field)
            s[field], s["at"] = val, now
            same = old is not None and (abs(old - val) < 0.0006 if field == "fader" else old == val)
            if old is None or same or field == "color":
                return
            mine = [v for v, at in self.ours.get((key, field), ()) if now - at < 60]
            if by is None and any((abs(v - val) < 0.0006 if field == "fader" else v == val) for v in mine):
                return             # our own change coming back
            if by is None and now < self.quiet_until:
                return             # part of a scene recall
            p = self.pending.get((key, field))
            if p:
                p.update(new=val, at=now, by=by or "desk")
            else:
                self.pending[(key, field)] = {"old": old, "new": val, "at": now, "by": by or "desk"}

    def drain(self, quiet=X32_MIX_QUIET_S):
        """Changes that settled (nothing new for `quiet` s) -> [(by, words)], for the event log."""
        now, out = time.time(), []
        with self.mix_lock:
            for k, p in list(self.pending.items()):
                if now - p["at"] < quiet:
                    continue
                del self.pending[k]
                key, field = k
                if key == "scene":
                    nm = self.scenes.get(p["new"], "")
                    out.append((p["by"], "scene %02d%s recalled" % (p["new"], ' "%s"' % nm if nm else "")))
                elif field == "fader":
                    if abs(p["old"] - p["new"]) >= 0.0006:
                        out.append((p["by"], "%s fader %s -> %s" % (self.label(key), x32_db_text(p["old"]), x32_db_text(p["new"]))))
                elif field == "on":
                    if p["old"] != p["new"]:
                        out.append((p["by"], "%s %s" % (self.label(key), "unmuted" if p["new"] else "muted")))
                elif field == "name" and p["old"] != p["new"]:
                    out.append((p["by"], '%s renamed "%s" -> "%s"' % (X32_STRIP_INFO[key]["default"], p["old"], p["new"])))
        return out

    def _send(self, *msgs):
        sock = self.sock
        if sock is None:
            raise OSError("not connected to the mixer")
        for m in msgs:
            sock.send(m)

    def set_strip(self, key, field, value, by):
        """Move a fader (value = dB) or mute / unmute (value = True = muted) on the desk. -> (ok, words)."""
        st = X32_STRIP_INFO.get(key)
        if st is None:
            raise ValidationError("Unknown mixer strip: %s" % key)
        if field == "fader":
            try:
                db = float(value)
            except (TypeError, ValueError):
                raise ValidationError("The fader value must be a number of dB.")
            if db != db:
                raise ValidationError("The fader value must be a number of dB.")
            f = x32_db_fader(db)
            msg, val, path = _osc(st["fader"], float(f)), f, st["fader"]
            words = "%s fader to %s" % (self.label(key), x32_db_text(f))
        elif field == "mute":
            on = 0 if value else 1
            msg, val, path, field = _osc(st["on"], on), on, st["on"], "on"
            words = "%s %s" % (self.label(key), "muted" if value else "unmuted")
        else:
            raise ValidationError("Unknown mixer change: %s" % field)
        with self.mix_lock:                       # noted before sending: a quick desk answers before _send returns
            now = time.time()
            self.ours[(key, field)] = [x for x in self.ours.get((key, field), ()) if now - x[1] < 60][-19:] + [(val, now)]
            self.held[(key, field)] = (val, now + X32_SET_HOLD_S)
            self.confirm[path] = now + X32_SET_CONFIRM_S
        self._mix_got(key, field, val, by=by)
        try:
            self._send(msg)                       # set; asked back a second later (asked at once, the desk answers the old value)
        except OSError as exc:
            return False, "Couldn't reach the mixer: %s" % exc
        return True, words

    def recall_scene(self, index, by):
        try:
            i = int(index)
        except (TypeError, ValueError):
            raise ValidationError("Pick a scene.")
        if not 0 <= i < X32_SCENES:
            raise ValidationError("Scenes are numbered 00 to 99.")
        try:
            self._send(_osc("/-action/goscene", i))
        except OSError as exc:
            return False, "Couldn't reach the mixer: %s" % exc
        with self.mix_lock:
            now = time.time()
            self.quiet_until = now + 5             # the desk now sends every value that changed: one line for the scene
            self.scene_cur = i
            self.held[("scene", "current")] = (i, now + X32_SET_HOLD_S)
            self.confirm["/-show/prepos/current"] = now + X32_SET_CONFIRM_S
            self.pending[("scene", "ours")] = {"old": None, "new": i, "at": now - X32_MIX_QUIET_S, "by": by}
            self.next_full = now + X32_SET_CONFIRM_S    # read everything again (once the desk has loaded it)
        nm = self.scenes.get(i, "")
        return True, "scene %02d%s recalled" % (i, ' "%s"' % nm if nm else "")

    def _mix_missing(self):
        """The questions whose answers never came (fader / mute / colour / DCA name / scene name)."""
        with self.mix_lock:
            q = []
            for key, st in X32_STRIP_INFO.items():
                m = self.mix.get(key) or {}
                q += [st[f] for f in ("fader", "on", "color") if m.get(f) is None]
                if st["kind"] == "dca" and m.get("name") is None:
                    q.append(st["name"])
            if self.scene_cur is None:
                q.append("/-show/prepos/current")
            if self.scenes_at:
                q += ["/-show/showfile/scene/%03d/name" % i for i in range(X32_SCENES) if i not in self.scenes]
        return q

    def mixer(self):
        """Everything the Mixer window draws."""
        strips = []
        with self.mix_lock:
            mix = dict((k, dict(v)) for k, v in self.mix.items())
            scenes = sorted((i, n) for i, n in self.scenes.items() if n)
            cur = self.scene_cur
        for key, st in X32_STRIP_INFO.items():
            m = mix.get(key) or {}
            db = self.db(key) if st["kind"] != "dca" else None
            f = m.get("fader")
            strips.append({"key": key, "kind": st["kind"], "n": st["n"], "default": st["default"], "name": self.strip_name(key),
                           "db": None if db is None else round(db, 1), "fader": None if f is None else round(f, 4),
                           "fader_db": None if f is None else round(x32_fader_db(f), 1),
                           "mute": None if m.get("on") is None else not m["on"], "color": m.get("color")})
        have = sum(1 for x in strips if x["fader"] is not None and x["mute"] is not None)
        return {"live": self.live(), "model": self.model.strip(), "error": self.error, "strips": strips,
                "synced": have == len(strips), "read": have, "total": len(strips), "watch": bool(self.mix_watch),
                "scenes": [{"i": i, "name": n} for i, n in scenes], "scene": cur}

    def _run(self):
        sock, next_sub, next_names = None, 0.0, 0.0
        while not self.closed:
            try:
                if sock is None:
                    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                    sock.connect((self.host, self.port))
                    sock.settimeout(0.5)
                    sock.send(_osc("/info"))
                    self.sock, self.next_full = sock, 0.0
                now = time.time()
                if self.mix_active():
                    if now >= self.xremote_at:     # the desk pushes every change for 10 s after this
                        sock.send(_osc("/xremote"))
                        self.xremote_at = now + 8
                    if now >= getattr(self, "next_full", 0.0):     # read everything (again: UDP can lose a push)
                        self.next_full, self.missing_tries = now + 60, 0
                        q = []
                        for st in X32_STRIP_INFO.values():
                            q += [st["fader"], st["on"], st["color"]] + ([st["name"]] if st["kind"] == "dca" else [])
                        q.append("/-show/prepos/current")
                        if now - self.scenes_at > 300:
                            self.scenes_at = now
                            q += ["/-show/showfile/scene/%03d/name" % i for i in range(X32_SCENES)]
                        self.mix_queue = q
                    elif not self.mix_queue and now >= self.next_missing and self.missing_tries < 5:
                        self.next_missing, self.missing_tries = now + X32_MIX_RETRY_S, self.missing_tries + 1
                        self.mix_queue = self._mix_missing()     # the real desk drops answers when asked too fast: ask those again
                else:
                    self.xremote_at, self.next_full, self.mix_queue = 0.0, 0.0, []
                if self.confirm:
                    with self.mix_lock:
                        due = [p for p, t in self.confirm.items() if now >= t]
                        for p in due:
                            del self.confirm[p]
                    for p in due:
                        sock.send(_osc(p))
                if now >= self.next_ask and (self.mix_queue or self._name_queue):
                    self.next_ask = now + X32_ASK_GAP_S          # a few questions at a time, at a steady pace (a burst loses replies)
                    q = self._name_queue or self.mix_queue      # names first: they label the strips
                    for path in q[:8]:
                        sock.send(_osc(path))
                    if q is self._name_queue:
                        self._name_queue = q[8:]
                    else:
                        self.mix_queue = q[8:]
                        if not self.mix_queue:
                            self.next_missing = now + X32_MIX_RETRY_S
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
                sock.settimeout(X32_ASK_GAP_S if self.mix_queue or self._name_queue else 0.5)    # keep the pace without meters too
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
                sock, next_sub, next_names, self.sock = None, 0.0, 0.0, None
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
                old = self.names.get(key)
                self.names[key] = args[0].strip()
                if old is not None and old != self.names[key] and key in X32_STRIP_INFO and self.mix_active():
                    with self.mix_lock:
                        self.pending[(key, "name")] = {"old": old, "new": self.names[key], "at": time.time(), "by": "desk"}
        elif addr in self.mix_paths and args:
            key, field = self.mix_paths[addr]
            v = args[0]
            if field == "fader" and isinstance(v, (int, float)):
                self._mix_got(key, "fader", float(v))
            elif field == "on" and isinstance(v, (int, float)):
                self._mix_got(key, "on", 1 if int(v) else 0)
            elif field == "name" and isinstance(v, str):
                self._mix_got(key, "name", v.strip())
            elif field == "color" and isinstance(v, (int, float)):
                self._mix_got(key, "color", int(v) & 15)
            elif key == "scene" and field == "current" and isinstance(v, (int, float)):
                self._mix_got("scene", "current", int(v))
            elif key == "scene" and isinstance(v, str):
                self._mix_got("scene", field, v)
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
        used, desks = set(), {}
        for d in devs:
            rdr = self.reader(d.get("audio_host") or d["host"], d.get("audio_port"))
            used.add((rdr.host, rdr.port))
            self.evaluate(d, rdr)
            desks.setdefault(rdr, []).append(d)           # every reader here is an X32 / M32 desk
        for rdr, ds in desks.items():
            rdr.mix_watch = any(d.get("x32_watch") for d in ds)
            self.log_mixer(rdr, ds)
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
                rt.aud_acked = self.m._ack_kept(real["id"], "aud")
                self.m.add_event("NOSIG", real, "%s (below %g dB for %d s)" % (text, silence_db, silence_s))
            elif old == "silent":
                self.m.add_event("SIGOK", real, "audio back (after %s)" % fmt_duration(t - (rt.aud_since or t)))
            if new == "loud":
                self.m.add_event("INFO", real, "%s (above %g dB for %d s)" % (text, loud_db, loud_s))
            if new == "na" and old in ("ok", "silent", "loud"):
                self.m.add_event("INFO", real, "audio meters stopped - %s" % text)
            rt.aud_state, rt.aud_since = new, t

    def log_mixer(self, rdr, devs):
        """Mixer changes that settled -> one INFO line each on the desk's own card (else the first card that shows it)."""
        changes = rdr.drain()
        if not changes:
            return
        own = [d for d in devs if not d.get("audio_host")] or devs
        by = {}
        for who, words in changes:
            by.setdefault(who, []).append(words)
        with self.m.lock:
            real = self.m._find(own[0]["id"])
            if real is None:
                return
            for who, items in by.items():
                text = "; ".join(items[:6]) + (" (+%d more)" % (len(items) - 6) if len(items) > 6 else "")
                self.m.add_event("INFO", real, ("mixer: changed on the desk: " if who == "desk" else "mixer: set from Show Monitor (%s): " % who) + text)

    def mixer_reader(self, dev):
        if (dev.get("audio_src") or "none") != "x32":
            raise ValidationError("The Mixer window is for a Behringer X32 / Midas M32: set this device's Audio levels to X32 / M32.")
        return self.reader(dev.get("audio_host") or dev["host"], dev.get("audio_port"))

    def mixer_allowed(self, dev):
        """Look-only unless a card on this desk has "Allow control from the Mixer window" ticked (Boss, 30 Oct 2026)."""
        key = (dev.get("audio_host") or dev["host"], int(dev.get("audio_port") or X32_PORT))
        with self.m.lock:
            return any(d.get("x32_control") and (d.get("audio_src") or "none") == "x32"
                       and (d.get("audio_host") or d["host"], int(d.get("audio_port") or X32_PORT)) == key
                       for d in self.m.devices)

    def mixer_detail(self, dev):
        rdr = self.mixer_reader(dev)
        rdr.mix_want()
        out = rdr.mixer()
        out["host"] = rdr.host
        out["control"] = self.mixer_allowed(dev)
        return out

    def mixer_command(self, dev, data, who):
        """{action: set, key, fader (dB) | mute (bool)} or {action: scene, index} -> (ok, words)."""
        rdr = self.mixer_reader(dev)
        if not self.mixer_allowed(dev):
            raise ValidationError(MIXER_LOOK_ONLY)
        rdr.mix_want()
        act = data.get("action")
        if act == "set":
            if "fader" in data:
                return rdr.set_strip(str(data.get("key") or ""), "fader", data.get("fader"), who)
            return rdr.set_strip(str(data.get("key") or ""), "mute", bool(data.get("mute")), who)
        if act == "scene":
            return rdr.recall_scene(data.get("index"), who)
        raise ValidationError("Unknown mixer action.")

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


MIXER_LOOK_ONLY = ("This desk's Mixer window is look-only. To change faders, mutes or scenes from Show Monitor, "
                   "tick \"Allow control from the Mixer window\" in the desk's Audio levels (on the show laptop).")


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
        "iVBORw0KGgoAAAANSUhEUgAAAMAAAADACAIAAADdvvtQAAAVLUlEQVR42u2daWxc13XHz7n3vvdm43BIkaIkyqJoW7ZlLXFied/i"
        "NokTN2iKuNnauEHioEiDNkiBdEGQD0GTBgjSoE2LommzFEESJE7roqndFEmbRZbt2JEUL5S8SZYoW6REUSRn4SzvvXvv6YehJFrL"
        "bOTMkDPnj/mghaL47vu9c8//nnvPw9TaEWCxGpXgIWAxQCwGiMUAsRggFosBYjFALAaIxQCxWAwQiwFiMUAsBojFYoBYDBCLAWIx"
        "QCwWA8RigFgMEIsBYjFALBYDxGKAWAwQiwFisRggFgPEWuFSPASr52FHwNf/CZU/xACxqnFjiIqaQgt2ES5SoCvQFSAQbHtIYoBW"
        "NjoElA8ptCLpOlt6ndGkc3kSDIFA0jZ8KR0ey+mJPBU1RiRGFVgCYoBYACCR8hoQvOsHo3dsiNy6Tl2WEHEH5LlpjEJrs0F4KFPc"
        "M1l67ETwUhojEj0JpnUQITeYWnFCBACb9r1da3s/vi1y4xB6knxDvjk/wCCAEuhJdITNBIWfvJb5pwN6Mi9SLmhigLp02qLQQmCS"
        "H9uW/MhWEVE2FwABIIDAi3x9OYkmAIki6eqJfPpvnsk/PC763IW/bXagjMRTfNdWED0lIxJO/+duSv7BNVTUVDIgEQSWw9LFIgAA"
        "Ypktyoci6cbu2QQK/adOoRAtWKVhgFbOzAWgScSdwX+8I/rmYXu6eJaMOpJubSG00d+8TPS6xZ8dR0cyQF2U+lBJr/ncTdE3D9vp"
        "IjgCsJFvAoiUCyK3rLOZoPTUSYyppk5kDNBK8Vw2E6Q+vqPn/qvsTAmcpc09Aqmgo3cNBwfn9OEMerJ5DHEpY2WkPgXtbu3r+fA1"
        "NhOAXKabYin1yTdgVL5u7ZEB6kwR9f7JDoxIMNTIzHUpKK/t6/ng1TYXLF49YoA6LPwAFbW7tT9y8xDl9XLeaYG2pGP3jsher3nL"
        "QgzQCsidfRO7Z5OIO8s81yBA0ThX9no3DVFB12foGKBVI0Oix43cPGRLTbnHiBC9Yz1ZC82ZxFTHP9+IopxkAACgALJEduWkz1DU"
        "zlUpNZKAoAn3WKANjLt9jUy61JwCWScDhEJa7esgDyiEkEREJkTpKi9BQO3dRnMue9Ykh6IYdWg+aMoso0ms8USvZ06XwMFl9/Oq"
        "g+kJi3OR3k1Db3hPauSWSHLYaJM78ev0kd1z448L6QrpEZl2/5RAxjpbUiixKTwjgLYy5alNCX0ij66z7I9NZwKEKMPC7NDO9295"
        "+2cj/UNggQgAYXDrnXTXJ6cO/PDl//5LXUxLJ9Z+hgCwsUXnuiZKiU1aS1SdSU9pbvjGP9z6O180GsK8BjizGZQIANe/8V3R1Oiz"
        "332/8bMoXVg5KdGqXIXoOHq0nxm4+h1b3/VF7RurLQqFQiJKRFn+tZ8LU5t3Xnvf14gsQvszIQptc38KS8u2PtnxABEZ6caveMtf"
        "WQKysGDBzrtm6fjz4eA1tw3tfE9YnEPRvjBMgFKEh9LUpBtMAEqYtK9fnUdHNsM3iA4LPyYs9AxfHx+63AQWhbx0ii2soXU73y9U"
        "FNqaBqFCM1WkYtikhT5QaGd8m/FBNSXadlYEQrTaX3PV26XCypkNgjAhJoffFOkbsdq/5HatZssSeDIcz+lj8+CK5b/BloQrgwMz"
        "JtuscpjoLHpK0b7N63bcpwNClJW/mIxxYl5q5FYTFqt8cVMl0eaC0pNTIqKaUTYnguKeEyhEk9Is0UH8SBPMD1z9jmj/GqttDUGF"
        "ACE1chsgQhtTaSL0ZOHHr9r8cs9iBBCV4eGM/9QUxlSTNnV0DkBktfSSG3Y9YELAGqYkRGlCSI3c7sYHyYTtm8UAoyp4Ybb05BTG"
        "1XKeyLEkIqrwo2OmnACxja8afvpG7+hZf6UJLaCo5d9YYyOpgfjQdqNL2N6hQMz8w9jCFnpaHnowpoLn53LfeUn0uM07KdZBEYjs"
        "hl0fRVHPfGStdGXf6B3tzKPP3uwX5nL/+qLodcEs08KmwPTfPUtF0yx/1zkAoTBhPjn8pv7RW7RPiKL2595q6Nt8p3QTYNta0zAk"
        "km7mqwcKjxwTA1EIl8aQtmJNJP3lZ4q7J7DH4S2tVTEQJiwM7XyfE4+QNVDzkhyCMBriQ1sjqcusaWsQAgAgdOXsX+/3958Sg1HQ"
        "DS1PWwJLYm0s952Xc99+SSS9Zh9zFh2Aj9WlaN/o0LZ3a5/qM+SIZIwbj6Y2t9vMl02TI+x8OP3He/KPjIuBaLkpR12BBz2JcSf9"
        "t8/MfWE/RlQL3KVY/fxIE+QHrrm3Zvd+MTO/qd1m/mwyFJG2oGf+7In0V54tn1ZeqGRdahqiM6UuANEfMbP+zJ//MvOVMYxIEHy0"
        "uaZpiADoynu+6CXXWVtPArTwz5EAnciaqbEfkPZBtPuJIkAp0JGl3ZP+vmm5LupsToqEA4gLGNmzfaUAAEAJjCoRd6hk8g+Pz3z6"
        "Sf/padHvQat2GKjVHn60n+nf8tbeTTt0YBuZg86Z+W3p8T3KTRK0e4cQlcOJF4zNTH/8Ue+NA+fau/S4F7Z3CQ7MLm7vInpb15pj"
        "1QMECGTtup0fEEqYQAM2FD+slVHVd/lds4d/Ct5K2N+x4MvKp5L9/dOlJ6dE0lWbEpUbTIle9+x0xgDV5t6DfGLd9sFr7tElqlB7"
        "ryEIQe+GG4TyVtbmMksAgHEHEcBQeCgTPD930RZ3GPHAQovRWfUAIQqr/bXb73NiXlAwDQOEIGwIiQ07on2b/cwEKneF7LdfjBEA"
        "YFRh7IIMutwfyLTtBxarFx8ygZtYu/6639chIIqlfCtrjNfT07PhOqOLuGLHpDw9Lf7Y9p8tEas3/OhgfnDrb0f7B6w2S10DRAKE"
        "/iveAkSAwOqCCEQkpLv+jfcvyxOIIKyG5MYbVLSPrGaGOhwgRKn9bN8Vdycv2659uwwryCiMpvjgSGJomwmLCJLJ6OgItMi9L5tv"
        "skY6onfkVjJBu4tiDNCqcO8XptIW+kfvRunwSbFOBmixeydra6q91wDEgplff220b7TN24MYoJXm3oVT4wZF4/UkV7qZZ4Ba7N6t"
        "CSZ+9e2aWrqwme/8CFSPeycy0oX8ybEjP/2sDfIoqrzPhs18hwPUgHtHhKmxH5Qyx7MTvxYOUOVdDmzmOzwC1eXeiYSSxdnT0y88"
        "jNKdO/qoEDW8UYvNfMcCVKd7J7LKgRPPfNfPTTmR3vT47rAYoqjWcpvNfKcCVKd7JxQiLPinDjwkpCukUzh9uHD6VaEQwLKZ7z6A"
        "yu69Z6hG907WqAhOv/jj+ZMHpBsDlGFxLj2+WzpQxY6xme9IgBCl9nNrttwT7R+wYQ3uHYXV9uRz31toKkAkhEofe8xqqr5rkc18"
        "B0YgskJ563Z+oNzqsKp7V57IvnZg7pWfKy9JZAiscKLZ4/v8XE5IwWa+uwAqh5/kppv6rri5dvd+4ulv27NOikhI18+dzB7fx2a+"
        "GyMQkV1/3f1C1uDDz7n3/1Ju4lzGg8JqP33sMTbzHQEQIqJEIQEFAJZfk3aJj7CmFO0fHdz6WzqofuzrrHsP5k+hPLe7mchKJ5oe"
        "f7QNZr6Oi63zAwgoyi1E2wW6ajk5AgCsCYz2gQilQuFUOEGJQoWlzMgdn3IT0bD6znlCIYJC6dSBh4SKvN5wWaG8splPrLvChrbC"
        "w7PYzC9lm329F9vA/0A2JKMBUShPSLf8qHQsQCik9ueBrNc7HB+4SijpZ6f93IlKfVKJVDS1dvt9VldvG0VknYg89fwv56cOOpHU"
        "65qIE6Bwgvx0enx372VXmMBWCmaLzHxh5rCjIg2cNmzkYuu2FtrrWe8lB602+dMv+5kJQKG8BLWw04hqJT1hcS41ctvIHZ/o2bDL"
        "TfShAO1bU8qCuJQzQgBCIaWXsBpqODeIZGly39cvjtoZM3/ZLR+u3cxPPfdvUP+p+YYutu74BtbKSFJ5giwE83O5yX3H9vx9+tjj"
        "TrSvZQypVtGjgsL0xhs/dvU7vyCUNCHY0BIAonBqOJxfU1QmKx2RO3Fo7uge6SYufIfBYjPvxJJkqELecIGZr+PE6hIvts4gBNq3"
        "CODE+ga3vnXNlt946ZFPH//VV93YIFndgjvbiuYKKGRYmB2+/oFr3/0lo8EEdiH7KzfEWNwt4KKfhVBU3ak5EXH0Z1/KHHtcuomL"
        "QieECouzqU23JtaNWl1tFrPkJXpnDv20ODcuZaTGKLTUi633g4AoABGITGgBcWjb2/z06cyrT0g33oJTY6IFwceEhcS6HVvu/bwJ"
        "LVlAIRcBUZvXqAEfoURxZub0y/9z0fCzFDNvazfzS7/YBozYuZRdkgUT2i33fj6xbocJC4Bi1QOEKExQ2HD9h9x4tMpDv6SFIqM8"
        "nDr4H8XZo0JFLgVHI2b+8ruFrPXMPKIwYbHZF1v5B7DauvHohus/ZIICdgBAZLWKJJMbbzIhNe2BIBQyzJemnntQOrGKPvacma+p"
        "Mq8hPniN1zNUaxAiI51YcvhGo6ltK5AoTEjJjTepSLIFaZBo9hNBVjvRNZHUJrKIzSksEVnl4ezRX2Ynfi2deKVoQYDCqacyb73e"
        "VHLjDTasoTKPwoTFxNC2xPqrbQjtqoEgIFmMpDY50TUL6X8HrkQv96CRocl936gpYi+Y+cetqWFdgKyQkBq5zdZwJxCFCUsbdj2g"
        "Ii5Z0yVV2CYDRIRChcWZUvpVFETNaN5EVjqYO/nK3NFHK6XP55v5vX4mXb0yj8KEkNp8lxPtIxtWYqLc63PN6MBVbzMBtbFfJwGh"
        "oFL61bA4g0I124g1P4kWSpey2eNPSQebsUnUkpUOTuz9Z+PnalrkXajMT+WnXxSqWmUehNUUG9gUG7jSar9S9QOl9rND23832t+/"
        "DN1ClvxEZY8/pUvZFrwKrflJNFnpxib3fyvIF4USy1upIaOdqEofe/7ksw+qSG+tOSMKa/zZIz+vbuYRyBon6qQ232nCYoUpkmzo"
        "xAeHdrzPhNR687V4tIUSQb44uf9b0o21oC4mWvJAxOZPjh360WekI1AAWbMMBUUiMqH0VJjPvPjwJ0j7dcwaREK6mWNPmNBC1aP1"
        "iNZCauT2Cg3wyjuW+i+/Kzlc85s6mgKPQQHSEYd+9Jn5k2PSibXgXEArShlkjRNbM7H/6yjV1e/8gnClCYFM4w34ERAVKtcpzZ0a"
        "+/6H5yeeXig41JolGOlE56cO5qePxdeO2oq3vFyZT27c5fWsCwuzKC/65mxC4Wy4/gGqNeEgWtbUBAFQCuVJq80L//kXE/u/3rJS"
        "RotqYWS1GxuY2Pu1/KnnF+qLPX3Y6GhZDX5mYu7I7vFffLmUfa0ues6YeRUWZrPH9/ZsGDWhrWTRy2a+pye5cdf0wR8q6Z1fmUdh"
        "wkLP+jf0jd5sAqgpECIqdznbwRJAkJubPVNMdWMDraEHWlmNJ2ucaF/mtV89993fK+9wQCFr2eN8wb0H4+fz0y8G86elE1VuTyOD"
        "RQCIs6/83/AN7wWqtj5FViiVGrl9auyhC6uqiMLo0oZdH5GeDAu6St5KhBKD+dmDj/ypNT7gkrvJEyAC2XPbOVpZiocW7wcia5Qb"
        "B4Awf3o2c7zxx00IoSJOrI/IUkOvzCWwUkVzk8/4uazykmQrVubPN/OLGCq79/5a3TuRUa6aPfSTk89+z4n20fK971eoiPJ6yoPc"
        "ynva6h2JZV+A0lHSW1oKTUsaKSKhvOLc0fkTz/dvuVn7tuLC8TkzP3/ygHBiZ2sgiDL0Zzbe/EfR/v4gr6vaZhTS+GZi3zed+Brp"
        "JsAuW5JLYKkdR2nbZDiJiMwSPnYZfBwKMuHs0SWZ+brce7lbyNzRJ3MnnpUqSiZc2iC87tOufr9dfPKSCJdm5htw74g4uf8bZEPo"
        "lEpH9wK02MzX8p75s2Z+UWW+HvdOVjoiO3F49shu5fUsY/bDALWNIBRKF+eyx/dWr2ksMvMLlfk63TuRlQ5OjT0Y5qdROB0zit3d"
        "POCMmQcCoKpHpq1QmBq5vVyZX+zeq6fzC8cdZ6cO/Hv5tDUD1Bn8nDPzQsp6KvOmXvcuXTz98k8qb5hkgFZfHn3WzFc/M7/IzJMN"
        "jT9fe+297N4n931Tnn/ckQFa7WrIzGs/5/asbcS9t6TAyQCtaDPfN3qn1aXU6F3J4StN0KXunQFagpkfvj7Se9n66z5ItXSg6lD3"
        "zgA1aObJgvTiI3d+KrX5VhNi17p3BqhRMw8AIDbe/DEUqno1pXPdOwPUoJk/x1xNp62N8nDm5f8tznSae2eAGjbzdXzf8nHH43v/"
        "RTqd5t4ZoEbNfB1YLhx3zE0+Ld04MEBs5uul8kyzIgHUsSPHANVt5mv7juVmRYcv1ayIAepiM19TRCPpwOS+bxi/Faf7GKDVaOYr"
        "Z+U1NCtigDrUzOdqNfMV3XvVZkUMUEea+fH5ybGlmfnamxUxQB1n5q32M5N7a2qJX829V29WxAB1YhBy547sNoEB0fDILHLvXSAG"
        "6Pw0KD91sJQ+XbV1UJe7dwbo4hEIpRPkp9PHHpMONHD7u8e9M0CXnICAKP3q4zWWS7vWvTNAl3Tg0ommx58I8kWs08x3lXtngC4d"
        "RaRXSr+Wn3pB1rck3V3unQGqMCTSBPNz448KVYeZ7zb3zgBVTmW8uaN76jTz3eXeGaDKZj6SnzpQh5nvPvfOAC2nme9C984A1WLm"
        "n1j4Nbt3BqjOIGSFdArTL9WSBnWne2eAKqdBJFSkcPqwn52ptkuaUIiwGHSbe2eAakiD5qfmjvxCeWjpkl1grTFOVJwaezhzfF8H"
        "75yvoFa88nK15kFCZE88vfba9zrRhA01XjCXkdHKU3529uBDHwWrAbvxaeQIdOnUWEb8zMTY9+/XpayKKbKa7JmmltaQ1SqmdCk7"
        "9v37/eyEkF63ZT8cgapDJJ1ocebw7Ct7etbvjA1skI4QUgglpCukI7KvPXPgwY/mju9V572jvqvidGrtCJNScSJT2s9KJ95/5d2p"
        "zbfFB7cCQH76hfT447OHf27CvPKSLXuvAAO0OscIJZHW/jyQRekAAJkQUCgvgai6NvaUpZiPGtIhAyCcaKr8mzJTAEDWdjk9DFA9"
        "FC1uxUo8IOzCWAwQiwFiMUAsBojFYoBYDBCLAWIxQCwWA8RigFgMEIsBYrEYIBYDxGKAWAwQi8UAsRggFgPEYoBYDBCLxQCxGCAW"
        "A8RigFgsBojFALEYIBYDxGIxQCwGiMUAsRggFosBYjFALAaIxQCxWAwQiwFiMUAsBojFALFY9ev/AchdOde+JzQ9AAAAAElFTkSu"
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
    # spare / backup gear (Boss 21 Oct 2026): no alarm while it's away; it joins its group again when it answers
    if "spare" in data or not existing:
        dev["spare"] = bool(data.get("spare"))
    dev.setdefault("spare", False)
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
    if "self_power" in data or not existing:       # switches on / off by itself (+ the window it should be on)
        dev["self_power"] = bool(data.get("self_power"))
    dev.setdefault("self_power", False)
    if "on_hours" in data or not existing:
        oh = str(data.get("on_hours") or "").strip()[:120]
        try:
            parse_audio_hours(oh)
        except ValidationError:
            raise ValidationError("'Should be on' looks like 16:00-22:30 or Tue-Sun 16:00-22:30 (several separated by ;).")
        dev["on_hours"] = oh
    dev.setdefault("on_hours", "")
    if "audio_hours" in data or not existing:
        hours = str(data.get("audio_hours") or "").strip()[:120]
        parse_audio_hours(hours)
        dev["audio_hours"] = hours
    dev.setdefault("audio_hours", "")
    if "x32_watch" in data or not existing:        # Mixer: keep the faders / mutes in sync and log changes on the desk all the time
        dev["x32_watch"] = bool(data.get("x32_watch", False))
    dev.setdefault("x32_watch", False)
    if "x32_control" in data or not existing:      # Mixer: look-only unless ticked (faders, mutes, scenes from Show Monitor)
        dev["x32_control"] = bool(data.get("x32_control", False))
    dev.setdefault("x32_control", False)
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
        self.on_at = None              # projector: when it last went Standby -> Warming up / On (slots + the client's messages)
        self.off_at = None             # projector: when it last went On -> Standby / Cooling down
        self.pj_last_on = None         # the last clear power reading was "on" (None: no reading yet, so no time to report)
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
        self.phone = {"pin_hash": "", "salt": "", "can_edit": False, "tokens": {}, "pin_actions": True}   # phone control (PIN); pin_actions = ask it before power / input / buttons
        self.alerts = dict(ALERT_DEFAULTS)   # Telegram / email / report / watchdog
        self.schedule = []                   # power schedule lines
        self.slots = []                      # show slots: projectors on / audio on / show start / show end / system off (checks + client messages)
        self.client = {"title": "", "emails": "", "telegram": ""}   # who gets the client's simple messages (times only): email and / or Telegram
        self.slot_plans = json.loads(json.dumps(SLOT_PLAN_DEFAULT))   # day plans: which slots run on which weekday / date
        self.updates = {"auto": True, "repo": "", "token": ""}   # self-update (repo "" = the one built in)
        self.admin = {"salt": "", "hash": ""}   # the restart passkey (restart / update from the page), not the phone PIN
        self.admin_fails = {}
        self.connections = []          # other Show Monitors this computer connects to (start screen: Osaka's Pi...), machine level
        self.maint = {}                # device id -> {until, note}: maintenance / rehearsal, no alarms or alerts
        self.net_lost = None           # {since, rounds, announced}: no device answers at all (our own network?)
        self.net_last_ok = None
        self.net_quiet_until = 0
        self.current_show = ""         # file in shows/ that mirrors the open show ("" = not saved as a show yet)
        self.notifier = None
        self.round_done = time.time()  # when the last check round finished (the stuck guard watches it)
        self.ack_saved = {}            # {device id: ["down" | "sig" | "aud"]}: acknowledgements kept over a restart (Boss 20 Oct 2026)
        self.round_count = 0           # finished check rounds (the page's Refresh waits for a round that started after its click)
        self.round_busy = False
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
        for k, v in (data.get("acked") or {}).items() if isinstance(data.get("acked"), dict) else []:
            kinds = [x for x in (v if isinstance(v, list) else []) if x in ("down", "sig", "aud")]
            if kinds:
                self.ack_saved[str(k)] = kinds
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
        self.connections = clean_connections(data.get("connections"))
        ak = data.get("admin_key") or {}
        if isinstance(ak, dict) and re.fullmatch(r"[0-9a-f]{32}", str(ak.get("salt") or "")) and re.fullmatch(r"[0-9a-f]{64}", str(ak.get("hash") or "")):
            self.admin = {"salt": ak["salt"], "hash": ak["hash"]}
        if not self.slots and self.alerts.get("opencheck_enabled"):    # Legion's opening check time became the "Show start" slot (2.0.7)
            days = [int(x) for x in str(self.alerts.get("opencheck_days") or "").split(",") if x.strip().isdigit() and 0 <= int(x) <= 6]
            try:
                self.slots = clean_slots([{"kind": "show_start", "time": self.alerts.get("opencheck_time") or "09:00", "days": days or list(range(7))}])
            except ValidationError:
                pass
            self.alerts["opencheck_enabled"] = False
        phone = data.get("phone") or {}
        if isinstance(phone, dict):
            self.phone["pin_hash"] = str(phone.get("pin_hash") or "")
            self.phone["salt"] = str(phone.get("salt") or "")
            self.phone["can_edit"] = bool(phone.get("can_edit"))
            self.phone["pin_actions"] = bool(phone.get("pin_actions", True))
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
        try:
            self.slots = clean_slots(data.get("slots") or [])
        except ValidationError:
            self.slots = []
        try:
            self.slot_plans = clean_slot_plans(data.get("slot_plans") or {})
        except ValidationError:
            self.slot_plans = json.loads(json.dumps(SLOT_PLAN_DEFAULT))
        fit_slots_to_plans(self.slots, self.slot_plans)
        try:
            self.client = clean_client(data.get("client") or {})
        except ValidationError:
            self.client = {"title": "", "emails": "", "telegram": ""}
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
    SHOW_KEYS = ("show_name", "settings", "devices", "groups", "ignored_ips", "schedule", "slots", "slot_plans", "client")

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
                "ignored_ips": sorted(self.ignored_ips), "schedule": self.schedule, "slots": self.slots, "slot_plans": self.slot_plans, "client": self.client}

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
            old = self.current_show
            self.show_name = name
            self.current_show = self._new_show_file(name)
            floorplans_follow(self.config_path, old, self.current_show, move=not old)   # first save: move, "save as": copy
            self.save()
            self.add_event("INFO", None, "show saved as \"%s\"" % name)
        return self.current_show

    def open_show(self, file):
        data = self._read_show(file)
        with self.lock:
            if not self.current_show and self.devices:      # never lose a list that wasn't saved as a show
                self.current_show = self._new_show_file(self.show_name or "Show")
                floorplans_follow(self.config_path, "", self.current_show, move=True)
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
        if source:
            floorplans_follow(self.config_path, source, file, move=False)   # same devices, same plans
        return self.open_show(file)

    def delete_show(self, file):
        path = self._show_path(file)
        if file == self.current_show:
            raise ValidationError("That show is open. Open another show first, then delete this one.")
        try:
            os.remove(path)
        except OSError:
            raise ValidationError("Couldn't delete that show file.")
        floorplans_drop(self.config_path, file)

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
                    for e in self.schedule + self.slots:     # schedule lines and slots for the group follow the new name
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
            if "pin_actions" in data:
                self.phone["pin_actions"] = bool(data["pin_actions"])
            if data.get("signout_all"):
                self.phone["tokens"] = {}
        self.save()

    def _pin_try(self, pin, ip):
        """-> "" when the PIN is right, else the reason. 5 wrong PINs lock that address out for a minute (8: 5 minutes)."""
        now = time.time()
        with self.lock:
            fails, until = self.pin_fails.get(ip, [0, 0.0])
            if until > now:
                return "Too many wrong PINs. Try again in %d s." % int(until - now + 1)
            salt, want = self.phone["salt"], self.phone["pin_hash"]
        import hmac
        if not hmac.compare_digest(self._pin_hash(salt, str(pin or "").strip()), want):
            with self.lock:
                fails += 1
                self.pin_fails[ip] = [fails, now + (60 if fails >= 5 else 0) * (1 if fails < 8 else 5)]
            return "Wrong PIN." + (" Locked for a minute." if fails >= 5 else "")
        with self.lock:
            self.pin_fails.pop(ip, None)
        return ""

    def action_pin(self, pin, ip, unlock=False):
        """Power / input / buttons / routing from any screen: "" = go ahead, else why not (PIN missing / wrong / locked out).
        Only when a PIN is set and Settings > Phone control > Ask for the PIN is on (the default). unlock = the page's
        "Controls locked" button: the PIN whenever one is set (that setting doesn't matter)."""
        with self.lock:
            if not (self.phone["pin_hash"] and (unlock or self.phone.get("pin_actions", True))):
                return ""
        if not str(pin or "").strip():
            return "Type the PIN to do this."
        return self._pin_try(pin, ip)

    def _admin_try(self, key, ip):
        """The restart passkey (not the phone PIN): "" when right, else why. 5 wrong lock that address out for a minute (8: 5 min)."""
        now = time.time()
        with self.lock:
            fails, until = self.admin_fails.get(ip, [0, 0.0])
            if until > now:
                return "Too many wrong passkeys. Try again in %d s." % int(until - now + 1)
            salt, want = self.admin["salt"], self.admin["hash"]
        if not want:
            return "No restart passkey is set yet."
        if not hmac.compare_digest(self._pin_hash(salt, str(key or "")), want):
            with self.lock:
                fails += 1
                self.admin_fails[ip] = [fails, now + (60 if fails >= 5 else 0) * (1 if fails < 8 else 5)]
            return "Wrong passkey." + (" Locked for a minute." if fails >= 5 else "")
        with self.lock:
            self.admin_fails.pop(ip, None)
        return ""

    def set_admin_key(self, new, current, ip):
        """Set / change the restart passkey (6-64 characters, not the phone PIN). Changing needs the current one."""
        new = str(new or "")
        if self.admin["hash"]:
            why = self._admin_try(current, ip)
            if why:
                raise ValidationError(why if why != "Wrong passkey." else "The current passkey is wrong.")
        if not 6 <= len(new) <= 64 or not new.strip():
            raise ValidationError("The passkey needs 6 to 64 characters (letters, numbers, anything).")
        with self.lock:
            if self.phone["pin_hash"] and hmac.compare_digest(self._pin_hash(self.phone["salt"], new.strip()), self.phone["pin_hash"]):
                raise ValidationError("Use something other than the phone PIN: the passkey is the second lock.")
            self.admin = {"salt": uuid.uuid4().hex, "hash": ""}
            self.admin["hash"] = self._pin_hash(self.admin["salt"], new)
            self.save()
        self.add_event("INFO", None, "restart passkey %s" % ("changed" if current else "set"))

    def phone_login(self, pin, ip, ua):
        """-> (token, "") or (None, reason). 5 wrong PINs lock that phone out for a minute."""
        now = time.time()
        with self.lock:
            if not self.phone["pin_hash"]:
                return None, "No phone PIN is set. Set one on the show laptop: Settings > Phone control."
        why = self._pin_try(pin, ip)
        if why:
            return None, why
        token = uuid.uuid4().hex + uuid.uuid4().hex
        with self.lock:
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
                "slots": self.slots,
                "slot_plans": self.slot_plans,
                "client": self.client,
                "updates": self.updates,
                "connections": self.connections,
                "admin_key": self.admin,
                "current_show": self.current_show,
                "maintenance": self.maint,
                "acked": self.ack_saved,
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
            if self._ack_tidy():
                self.expect_changed = True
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
        pw = info.get("power")
        if dev["check"] == "pjlink" and pw in ("On", "Warming up", "Standby", "Cooling down"):   # real on / off times ("Unknown" in between ignored)
            on_now = pw in ("On", "Warming up")
            if rt.pj_last_on is not None and on_now != rt.pj_last_on:
                if on_now:
                    rt.on_at = t
                else:
                    rt.off_at = t
            rt.pj_last_on = on_now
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
                rt.sig_state, rt.sig_since, rt.sig_acked = "bad", t, self._ack_kept(dev["id"], "sig")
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
            rejoined = False
            if dev.get("self_power") and not dev.get("spare") and not rt.down_logged and                     (rt.status == "down" or (rt.status == "unknown" and rt.checks > 1)):
                rejoined = True        # it switched itself on: one friendly line instead of "online"
                self.add_event("INFO", dev, "switched on by itself - answering, no problems")
            if dev.get("spare") and rt.status != "up":
                # a spare that answers (plugged back in): it's part of its group again, alarms as usual from now on
                dev["spare"] = False
                self.expect_changed = True
                rt.down_logged = False
                rejoined = True        # this line is its only message (no extra "online")
                self.add_event("INFO", dev, "spare is answering again - back in %s" % (dev.get("group") or "its group"))
            if rt.status != "up":
                if rejoined:
                    pass
                elif rt.status == "down" and rt.down_logged:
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
            self_off = self_power_may_be_off(dev)
            quiet = dev.get("power_expect") == "off" or bool(dev.get("spare")) or self_off or bool(rt.power_grace_until and t < rt.power_grace_until)
            if rt.status != "down" and rt.fails >= threshold:
                if self_off and rt.status == "up" and not dev.get("spare"):
                    self.add_event("INFO", dev, "switched off by itself (as planned)")
                rt.status = "down"
                rt.since = t
                rt.down_since = t
                rt.acked = self._ack_kept(dev["id"], "down")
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
            self.round_busy = True
            try:
                self.run_round()
            except Exception as exc:  # keep running no matter what
                print("! check round error:", exc)
            self.round_done = time.time()
            self.round_busy = False
            self.round_count += 1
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
        allowed = {k: changes[k] for k in ("group", "enabled", "critical", "spare", "self_power") if k in changes}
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

    def _ack_kept(self, dev_id, kind):
        """Was this device acknowledged (offline / no signal / no audio) before a restart, and hasn't come back since?"""
        return kind in self.ack_saved.get(dev_id, ())

    def _ack_tidy(self):
        """A device that came back forgets its kept acknowledgement (the next failure alarms as usual). True when changed.
        Not on "unknown" / "na" (right after a start, before the first answer)."""
        changed = False
        ids = {d["id"] for d in self.devices}
        for dev_id, kinds in list(self.ack_saved.items()):
            rt = self.runtime.get(dev_id)
            keep = [] if dev_id not in ids else [k for k in kinds if not rt or not (
                (k == "down" and rt.status == "up") or (k == "sig" and rt.sig_state == "ok") or (k == "aud" and rt.aud_state in ("ok", "loud")))]
            if keep != kinds:
                changed = True
                if keep:
                    self.ack_saved[dev_id] = keep
                else:
                    self.ack_saved.pop(dev_id, None)
        return changed

    def ack(self, dev_id=None):
        with self.lock:
            for d in self.devices:
                if dev_id is None or d["id"] == dev_id:
                    rt = self.runtime.get(d["id"])
                    kinds = set(self.ack_saved.get(d["id"], ()))
                    if rt and rt.status == "down":
                        rt.acked = True
                        kinds.add("down")
                    if rt and rt.sig_state == "bad":
                        rt.sig_acked = True
                        kinds.add("sig")
                    if rt and rt.aud_state == "silent":
                        rt.aud_acked = True
                        kinds.add("aud")
                    if kinds:
                        self.ack_saved[d["id"]] = sorted(kinds)
        self.save()     # kept over a restart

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
                       "signal_devices": 0, "standby": 0, "off": 0, "starting": 0, "warming": 0, "maint": 0, "spare": 0}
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
                elif rt.status == "down" or (rt.status == "unknown" and (expect_off or in_grace or self_power_may_be_off(d))):
                    if expect_off or self_power_may_be_off(d):     # outside its "Should be on" window off is fine (an outage inside it stays in the log)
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
                if d.get("spare") and state != "paused":
                    state = "spare"            # backup gear: shown in Spares, no alarm, joins its group when it answers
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
                    "on_at": rt.on_at,
                    "off_at": rt.off_at,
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
                "rounds": self.round_count,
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


def floorplans_dir(config_path, show_file=""):
    """floorplans/<show file without .json>/ next to the config ("-unsaved" for a list not saved as a show yet)."""
    key = show_file[:-5] if re.fullmatch(r"[\w-]{1,60}\.json", str(show_file or "")) else "-unsaved"
    return os.path.join(os.path.dirname(os.path.abspath(config_path)), "floorplans", key)


def floorplans_follow(config_path, old_file, new_file, move):
    """A show got a new file (saved for the first time = move, "save as" / new from a template = copy): its plans go along."""
    src, dst = floorplans_dir(config_path, old_file), floorplans_dir(config_path, new_file)
    if src == dst or not os.path.isdir(src) or os.path.exists(dst):
        return
    try:
        if move:
            os.replace(src, dst)
        else:
            shutil.copytree(src, dst)
    except OSError as exc:
        print("  floor plans not carried over to %s: %s" % (new_file, exc))


def floorplans_drop(config_path, show_file):
    folder = floorplans_dir(config_path, show_file)
    if show_file and os.path.isdir(folder):
        shutil.rmtree(folder, ignore_errors=True)


class FloorPlans(object):
    """Floor plans every screen sees (Legion, 18 Oct 2026; up to 2.0.6 each browser kept its own in localStorage, so a
    plan made on one computer never showed on another). One set per show, because the dots point at that show's devices:
    floorplans/<show>/plans.json {rev, list: [{id, name, img, look, pos {device id: [x, y] 0..1}, areas [...]}]} and
    the pictures as <sha256 16>.png|jpg next to it (named by content: cached for good by the browsers). `rev` goes up
    on every save (time based, never repeats); /api/state carries "<show>:<rev>" so the screens reload when it changes.
    Saving needs edit rights; a save made from an older rev than the file's is refused (409) so two editors don't
    overwrite each other unseen."""
    MAX_PLANS, MAX_AREAS, MAX_DOTS, MAX_IMG = 20, 60, 3000, 16 * 1024 * 1024
    LOOKS = ("invert", "dim", "normal")
    IMG_RE = re.compile(r"[0-9a-f]{16}\.(?:png|jpg)")

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.cache = {}      # folder -> (mtime_ns, data)

    def folder(self):
        return floorplans_dir(self.m.config_path, self.m.current_show)

    def _load(self, folder):
        path = os.path.join(folder, "plans.json")
        try:
            mt = os.stat(path).st_mtime_ns
        except OSError:
            return {"rev": 0, "list": []}
        hit = self.cache.get(folder)
        if hit and hit[0] == mt:
            return hit[1]
        try:
            with open(path, encoding="utf-8") as fh:
                data = json.load(fh)
            data = {"rev": int(data.get("rev") or 0), "list": [x for x in data.get("list") or [] if isinstance(x, dict)]}
        except (OSError, ValueError, AttributeError, TypeError):
            data = {"rev": 0, "list": []}
        self.cache[folder] = (mt, data)
        return data

    def token(self):
        """Changes whenever the open show or its plans change (the page compares it with what it loaded)."""
        folder = self.folder()
        with self.lock:
            return "%s:%d" % (os.path.basename(folder), self._load(folder)["rev"])

    def get(self):
        folder = self.folder()
        with self.lock:
            data = self._load(folder)
            return {"show": os.path.basename(folder), "rev": data["rev"], "list": json.loads(json.dumps(data["list"]))}

    @staticmethod
    def _num(v):
        try:
            v = float(v)
        except (TypeError, ValueError):
            return 0.0
        return round(min(1.0, max(0.0, v)), 4) if v == v else 0.0

    def _clean(self, plans, folder):
        if not isinstance(plans, list):
            raise ValidationError("Floor plans: a list was expected.")
        if len(plans) > self.MAX_PLANS:
            raise ValidationError("Up to %d floor plans per show." % self.MAX_PLANS)
        out, ids = [], set()
        for p in plans:
            if not isinstance(p, dict):
                raise ValidationError("Floor plans: damaged plan.")
            pid = str(p.get("id") or "")
            if not re.fullmatch(r"[\w-]{1,40}", pid) or pid in ids:
                raise ValidationError("Floor plans: bad plan id.")
            ids.add(pid)
            img = str(p.get("img") or "")
            if not self.IMG_RE.fullmatch(img) or not os.path.isfile(os.path.join(folder, img)):
                raise ValidationError("The picture of plan \"%s\" isn't on Show Monitor (upload it again)." % str(p.get("name") or pid)[:40])
            pos = {}
            for did, xy in list((p.get("pos") or {}).items())[:self.MAX_DOTS] if isinstance(p.get("pos"), dict) else []:
                if isinstance(xy, (list, tuple)) and len(xy) == 2 and 0 < len(str(did)) <= 64:
                    pos[str(did)] = [self._num(xy[0]), self._num(xy[1])]
            areas = []
            for a in (p.get("areas") or [])[:self.MAX_AREAS] if isinstance(p.get("areas"), list) else []:
                if isinstance(a, dict) and re.fullmatch(r"[\w-]{1,40}", str(a.get("id") or "")):
                    areas.append({"id": str(a["id"]), "name": re.sub(r"\s+", " ", str(a.get("name") or "")).strip()[:30] or "Area",
                                  "x": self._num(a.get("x")), "y": self._num(a.get("y")), "w": self._num(a.get("w")), "h": self._num(a.get("h"))})
            out.append({"id": pid, "name": re.sub(r"\s+", " ", str(p.get("name") or "")).strip()[:40] or "Plan", "img": img,
                        "look": p.get("look") if p.get("look") in self.LOOKS else "invert", "pos": pos, "areas": areas})
        return out

    def save(self, plans, base_rev):
        """-> (True, new state) or (False, current state) when someone else saved in between."""
        try:
            base_rev = None if base_rev is None else int(base_rev)
        except (TypeError, ValueError):      # the page always sends a number; anything else is a plain 400, not a dropped connection
            raise ValidationError("Floor plans: bad revision number.")
        folder = self.folder()
        with self.lock:
            cur = self._load(folder)
            if base_rev is not None and base_rev != cur["rev"]:
                return False, {"show": os.path.basename(folder), "rev": cur["rev"], "list": json.loads(json.dumps(cur["list"]))}
            clean = self._clean(plans, folder)
            data = {"format": "showmonitor-floorplans", "saved": now_ts(), "rev": max(cur["rev"] + 1, int(time.time() * 1000)), "list": clean}
            os.makedirs(folder, exist_ok=True)
            tmp = os.path.join(folder, "plans.json.tmp")
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(data, fh, ensure_ascii=False)
            os.replace(tmp, os.path.join(folder, "plans.json"))
            self.cache.pop(folder, None)
            used = set(p["img"] for p in clean)
            for f in os.listdir(folder):      # pictures no plan uses any more (10 min grace: another screen may be mid-upload)
                full = os.path.join(folder, f)
                if self.IMG_RE.fullmatch(f) and f not in used:
                    try:
                        if time.time() - os.path.getmtime(full) > 600:
                            os.remove(full)
                    except OSError:
                        pass
            return True, {"show": os.path.basename(folder), "rev": data["rev"], "list": clean}

    def add_image(self, raw):
        if raw[:8] == b"\x89PNG\r\n\x1a\n":
            ext = "png"
        elif raw[:3] == b"\xff\xd8\xff":
            ext = "jpg"
        else:
            raise ValidationError("The floor plan picture must be a PNG or JPEG.")
        name = hashlib.sha256(raw).hexdigest()[:16] + "." + ext
        folder = self.folder()
        with self.lock:
            os.makedirs(folder, exist_ok=True)
            path = os.path.join(folder, name)
            if os.path.isfile(path):
                os.utime(path, None)
            else:
                with open(path + ".tmp", "wb") as fh:
                    fh.write(raw)
                os.replace(path + ".tmp", path)
        return name

    def image(self, name):
        """(bytes, content type) of a picture of the open show, or None."""
        if not self.IMG_RE.fullmatch(name or ""):
            return None
        try:
            with open(os.path.join(self.folder(), name), "rb") as fh:
                return fh.read(), "image/png" if name.endswith(".png") else "image/jpeg"
        except OSError:
            return None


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
             "warming": "m", "paused": "p", "unknown": "x", "maint": "r", "spare": "p"}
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
        # 240 slots, but never shorter than one sample (1 a minute): 1 hour = 60 slots, 3 hours = 180. Before (20 Oct 2026),
        # a short range still sent 240 slots with only the first 60 / 180 used, so the page drew the hour in the left quarter.
        n = min(240, max(1, int((t1 - t0) // HIST_STEP)))
        step = (t1 - t0) / n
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
@page { size: A4; margin: 12mm 10mm; }
@media print {
  body { background: #fff; } .bar { display: none; } .page { box-shadow: none; margin: 0; max-width: none; padding: 0; border-radius: 0; }
  .notes { border-color: #ccc; } .notes:empty { display: none; } h2 { break-after: avoid; } tr { break-inside: avoid; }
  body { font-size: 12px; } th, td { padding: 4px 5px; } .strip { min-width: 90px; }   /* the device table fits A4 */
  .foot { margin-top: 10px; break-before: avoid; break-inside: avoid; }   /* not alone on a last page */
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


def report_html(data, pdf=False):
    """The post-show report page. pdf=True: for printing to a PDF file (no buttons, no notes box to type in)."""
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
           ("" if pdf else '<div class="bar"><button type="button" onclick="history.length>1?history.back():window.close()">Close</button>'
                           '<button type="button" class="primary" onclick="window.print()">Print / save as PDF</button></div>') + '<div class="page">',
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
    if not pdf:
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
#  The report as a PDF (Boss: a PDF opens straight away on any phone, an HTML file has to be downloaded first).
#  Best: the computer's own Edge / Chrome / Chromium prints the report page (the same look, any language: Windows
#  always has Edge, Raspberry Pi OS with a desktop has Chromium). Else Show Monitor's own simple PDF writer below.
# --------------------------------------------------------------------------- #

_PDF_BROWSER = []


def pdf_browser():
    """A Chromium-family browser that can print a page to PDF without a screen, or "" (env SHOWMON_PDF_BROWSER: a path or "none")."""
    if _PDF_BROWSER:
        return _PDF_BROWSER[0]
    import shutil
    found = ""
    env = os.environ.get("SHOWMON_PDF_BROWSER", "").strip()
    if env:
        found = "" if env.lower() == "none" else env
    elif IS_WINDOWS:
        bases = [os.environ.get(k) for k in ("ProgramFiles(x86)", "ProgramFiles", "LOCALAPPDATA")]
        for rel in (r"Microsoft\Edge\Application\msedge.exe", r"Google\Chrome\Application\chrome.exe"):
            found = next((os.path.join(b, rel) for b in bases if b and os.path.isfile(os.path.join(b, rel))), "")
            if found:
                break
    elif IS_MAC:
        found = next((p for p in ("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
                                  "/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge",
                                  "/Applications/Chromium.app/Contents/MacOS/Chromium") if os.path.isfile(p)), "")
    else:
        found = next((shutil.which(n) for n in ("chromium", "chromium-browser", "google-chrome", "google-chrome-stable",
                                                "microsoft-edge", "microsoft-edge-stable") if shutil.which(n)), "") or ""
    _PDF_BROWSER.append(found)
    return found


def html_to_pdf(html, timeout=60):
    """-> (pdf bytes, "") or (None, why): the page printed by a headless browser (paper size from the page's @page rule)."""
    import shutil
    import tempfile
    exe = pdf_browser()
    if not exe:
        return None, "no Edge / Chrome / Chromium on this computer"
    tmp = tempfile.mkdtemp(prefix="smpdf")
    try:
        page, out = os.path.join(tmp, "report.html"), os.path.join(tmp, "report.pdf")
        with open(page, "w", encoding="utf-8") as fh:
            fh.write(html)
        args = [exe, "--headless", "--disable-gpu", "--no-first-run", "--no-default-browser-check", "--disable-extensions",
                "--disable-background-networking", "--disable-sync", "--user-data-dir=" + os.path.join(tmp, "profile"),
                "--no-pdf-header-footer", "--print-to-pdf-no-header", "--print-to-pdf=" + out,
                "file:///" + page.replace("\\", "/").lstrip("/")]
        if not IS_WINDOWS and hasattr(os, "geteuid") and os.geteuid() == 0:
            args.insert(1, "--no-sandbox")              # the Pi service runs as root: Chromium won't start without this
        kw = {"stdin": subprocess.DEVNULL, "stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
        if IS_WINDOWS:
            kw["creationflags"] = 0x08000000 | 0x00000200   # no console window, own process group
        else:
            kw["start_new_session"] = True
        proc = subprocess.Popen(args, **kw)
        try:
            proc.wait(timeout)
        except subprocess.TimeoutExpired:
            if IS_WINDOWS:
                subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)], capture_output=True, creationflags=0x08000000)
            else:
                try:
                    os.killpg(proc.pid, 9)
                except OSError:
                    proc.kill()
            return None, "the browser took longer than %d s" % timeout
        data = b""
        if os.path.exists(out):
            with open(out, "rb") as fh:
                data = fh.read()
        return (data, "") if data.startswith(b"%PDF") else (None, "the browser made no PDF")
    except OSError as exc:
        return None, "couldn't start the browser (%s)" % exc
    finally:
        for _ in range(20):                              # the browser may hold its profile files for a moment
            try:
                shutil.rmtree(tmp)
                break
            except OSError:
                time.sleep(0.3)


def report_pdf(data):
    """-> (pdf bytes, how): the report page printed by the browser, else the built-in simple PDF."""
    pdf, why = html_to_pdf(report_html(data, pdf=True))
    if pdf:
        return pdf, "browser"
    return report_pdf_basic(data), "built-in (%s)" % why


# Helvetica / Helvetica-Bold widths (1/1000 em) for characters 32-126: the PDF standard fonts, nothing to embed
_HELV_W = ([278, 278, 355, 556, 556, 889, 667, 191, 333, 333, 389, 584, 278, 333, 278, 278] + [556] * 10 +
           [278, 278, 584, 584, 584, 556, 1015, 667, 667, 722, 722, 667, 611, 778, 722, 278, 500, 667, 556, 833, 722, 778, 667, 778,
            722, 667, 611, 722, 667, 944, 667, 667, 611, 278, 278, 278, 469, 556, 333, 556, 556, 500, 556, 556, 278, 556, 556, 222,
            222, 500, 222, 833, 556, 556, 556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500, 334, 260, 334, 584])
_HELVB_W = ([278, 333, 474, 556, 556, 889, 722, 238, 333, 333, 389, 584, 278, 333, 278, 278] + [556] * 10 +
            [333, 333, 584, 584, 584, 611, 975, 722, 722, 722, 722, 667, 611, 778, 722, 278, 556, 722, 611, 833, 722, 778, 667, 778,
             722, 667, 611, 722, 667, 944, 667, 667, 611, 333, 278, 333, 584, 556, 333, 556, 611, 556, 611, 556, 333, 611, 611, 278,
             278, 556, 278, 889, 611, 611, 611, 611, 389, 556, 333, 611, 556, 778, 556, 556, 500, 389, 280, 389, 584])
_PDF_COL = {"u": (0.12, 0.63, 0.33), "w": (0.88, 0.58, 0.0), "d": (0.85, 0.21, 0.21), "n": (0.85, 0.27, 0.55), "s": (0.60, 0.64, 0.69),
            "o": (0.60, 0.64, 0.69), "b": (0.60, 0.64, 0.69), "m": (0.60, 0.64, 0.69), "r": (0.30, 0.49, 0.86), "p": (0.85, 0.87, 0.90),
            "x": (0.85, 0.87, 0.90)}


class _PdfDoc(object):
    """A tiny A4 PDF writer: text in Helvetica (Latin characters; others print as ?), filled boxes, lines, page breaks."""
    W, H, L, R, TOP, BOT = 595.28, 841.89, 36.0, 36.0, 40.0, 46.0

    def __init__(self):
        self.pages, self.ops, self.y = [], None, 0.0
        self.new_page()

    def new_page(self):
        self.ops = []
        self.pages.append(self.ops)
        self.y = self.H - self.TOP

    def need(self, h):
        if self.y - h < self.BOT:
            self.new_page()
            return True
        return False

    @staticmethod
    def width(text, size, bold=False):
        tab = _HELVB_W if bold else _HELV_W
        return sum(tab[ord(c) - 32] if 32 <= ord(c) <= 126 else 556 for c in text) * size / 1000.0

    def fit(self, text, size, w, bold=False):
        text = str(text)
        if self.width(text, size, bold) <= w:
            return text
        while text and self.width(text + "...", size, bold) > w:
            text = text[:-1]
        return text + "..."

    def wrap(self, text, size, w, bold=False):
        lines, cur = [], ""
        for word in str(text).split():
            t = (cur + " " + word) if cur else word
            if self.width(t, size, bold) <= w:
                cur = t
            else:
                if cur:
                    lines.append(cur)
                cur = self.fit(word, size, w, bold)
        return lines + ([cur] if cur else []) or [""]

    def text(self, x, y, text, size=9, bold=False, color=(0.07, 0.09, 0.11), right=None):
        if right is not None:
            x = right - self.width(text, size, bold)
        raw = str(text).encode("cp1252", "replace").replace(b"\\", b"\\\\").replace(b"(", b"\\(").replace(b")", b"\\)")
        self.ops.append("BT %.3f %.3f %.3f rg /%s %.1f Tf 1 0 0 1 %.2f %.2f Tm (%s) Tj ET" % (
            color[0], color[1], color[2], "F2" if bold else "F1", size, x, y, raw.decode("latin-1")))

    def box(self, x, y, w, h, color):
        self.ops.append("%.3f %.3f %.3f rg %.2f %.2f %.2f %.2f re f" % (color[0], color[1], color[2], x, y, w, h))

    def line(self, x1, y1, x2, y2, color=(0.85, 0.87, 0.90), width=0.6):
        self.ops.append("%.3f %.3f %.3f RG %.2f w %.2f %.2f m %.2f %.2f l S" % (color[0], color[1], color[2], width, x1, y1, x2, y2))

    def build(self, title, footer):
        import zlib
        n = len(self.pages)
        for i, ops in enumerate(self.pages, 1):
            self.ops = ops
            self.text(self.L, 24, footer, 7.5, color=(0.36, 0.40, 0.46))
            self.text(0, 24, "page %d of %d" % (i, n), 7.5, color=(0.36, 0.40, 0.46), right=self.W - self.R)
        objs = [None, None, b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>",
                b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>"]
        kids = []
        for ops in self.pages:
            raw = zlib.compress("\n".join(ops).encode("latin-1"))
            objs.append(b"<< /Length %d /Filter /FlateDecode >>\nstream\n" % len(raw) + raw + b"\nendstream")
            objs.append(("<< /Type /Page /Parent 2 0 R /MediaBox [0 0 %.2f %.2f] /Resources << /Font << /F1 3 0 R /F2 4 0 R >> >> "
                         "/Contents %d 0 R >>" % (self.W, self.H, len(objs))).encode())
            kids.append(len(objs))
        info = "(%s)" % title.encode("cp1252", "replace").replace(b"\\", b"\\\\").replace(b"(", b"\\(").replace(b")", b"\\)").decode("latin-1")
        objs.append(("<< /Title %s /Producer (Show Monitor v%s) >>" % (info, APP_VERSION)).encode("latin-1"))
        objs[0] = b"<< /Type /Catalog /Pages 2 0 R >>"
        objs[1] = ("<< /Type /Pages /Kids [%s] /Count %d >>" % (" ".join("%d 0 R" % k for k in kids), len(kids))).encode()
        out, offs = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n"), []
        for i, body in enumerate(objs, 1):
            offs.append(len(out))
            out += b"%d 0 obj\n" % i + body + b"\nendobj\n"
        xref = len(out)
        out += b"xref\n0 %d\n0000000000 65535 f \n" % (len(objs) + 1) + b"".join(b"%010d 00000 n \n" % o for o in offs)
        out += b"trailer\n<< /Size %d /Root 1 0 R /Info %d 0 R >>\nstartxref\n%d\n%%%%EOF\n" % (len(objs) + 1, len(objs), xref)
        return bytes(out)


def report_pdf_basic(data):
    """The report as a simple PDF made by Show Monitor itself (for computers without Edge / Chrome / Chromium)."""
    t0, t1 = data["from"], data["to"]
    multi = datetime.fromtimestamp(t0).date() != datetime.fromtimestamp(t1).date()

    def when(ts, with_day=None):
        return datetime.fromtimestamp(ts).strftime("%a %d %b %H:%M" if (with_day if with_day is not None else multi) else "%H:%M")

    offset = -(time.altzone if time.localtime().tm_isdst > 0 else time.timezone) // 60
    tz = "UTC%+03d:%02d" % (offset // 60, abs(offset) % 60) if offset % 60 else "UTC%+d" % (offset // 60)
    ink, muted, line = (0.07, 0.09, 0.11), (0.36, 0.40, 0.46), (0.85, 0.87, 0.90)
    good, meh, bad = (0.12, 0.63, 0.33), (0.88, 0.58, 0.0), (0.85, 0.21, 0.21)
    colr = (lambda v: good if v is None or v >= 99.9 else meh if v >= 99 else bad)
    devs, inc = data["devices"], data["incidents"]
    longest = max(((i["end"] or t1) - i["start"] for i in inc if i["kind"] == "offline"), default=0)
    pdf = _PdfDoc()
    L, R = pdf.L, pdf.W - pdf.R
    pdf.text(L, pdf.y - 18, pdf.fit(data["show"], 18, R - L, True), 18, True)
    pdf.y -= 34
    pdf.text(L, pdf.y, "Show report  |  %s  ->  %s  (%s, venue time)" % (when(t0, True), when(t1, True), tz), 9.5, color=muted)
    pdf.y -= 26
    av = data["availability"]
    kpis = [("%.2f %%" % av if av is not None else "-", "availability (all devices)", colr(av)), (str(len(devs)), "devices monitored", ink),
            (str(sum(1 for i in inc if i["kind"] == "offline")), "times a device went offline", bad if any(i["kind"] == "offline" for i in inc) else good),
            (_rep_dur(data["downtime"]), "total device downtime", ink), (_rep_dur(longest), "longest outage", ink)]
    kw = (R - L - 4 * 8) / 5.0
    for k, (big, small, c) in enumerate(kpis):
        x = L + k * (kw + 8)
        for x1, y1, x2, y2 in ((x, pdf.y, x + kw, pdf.y), (x, pdf.y - 46, x + kw, pdf.y - 46), (x, pdf.y, x, pdf.y - 46), (x + kw, pdf.y, x + kw, pdf.y - 46)):
            pdf.line(x1, y1, x2, y2, line)
        pdf.text(x + 8, pdf.y - 19, pdf.fit(big, 15, kw - 14, True), 15, True, c)
        for k2, ln in enumerate(pdf.wrap(small, 7, kw - 14)[:2]):        # a long label on two lines
            pdf.text(x + 8, pdf.y - 31 - 8.5 * k2, ln, 7, color=muted)
    pdf.y -= 56
    if not data["samples"]:
        pdf.text(L, pdf.y, "Nothing was recorded in this time: pick a time when Show Monitor was running.", 9.5, color=muted)
        pdf.y -= 16

    def heading(title):
        pdf.need(40)
        pdf.y -= 10
        pdf.text(L, pdf.y, title, 12, True)
        pdf.y -= 5
        pdf.line(L, pdf.y, R, pdf.y, ink, 1.2)
        pdf.y -= 14

    # devices: name, address, available, offline, drops, no signal, ping, hottest, timeline
    heading("Devices")
    cols = [("Device", 118, False), ("Address", 76, False), ("Available", 48, True), ("Offline", 46, True), ("Drops", 28, True),
            ("No signal", 42, True), ("Ping", 36, True), ("Hottest", 34, True)]
    strip_x = L + sum(c[1] for c in cols) + 6
    strip_w = R - strip_x

    def dev_head():
        x = L
        for name, w, right in cols:
            pdf.text(x + 2, pdf.y, name.upper(), 6.5, True, muted, right=(x + w - 2) if right else None)
            x += w
        pdf.text(strip_x, pdf.y, "%s -> %s" % (when(t0), when(t1)), 6.5, True, muted)
        pdf.y -= 5
        pdf.line(L, pdf.y, R, pdf.y)
        pdf.y -= 11
    if devs:
        dev_head()
        group = None
        for d in devs:
            if pdf.need(28):
                dev_head()
            if d["group"] != group:
                group = d["group"]
                pdf.box(L, pdf.y - 4, R - L, 13, (0.96, 0.97, 0.98))
                pdf.text(L + 2, pdf.y, pdf.fit(group or "Other", 8.5, R - L - 4, True), 8.5, True)
                pdf.y -= 14
            hot = max([v for v in (d["cpu_temp_max"], d["gpu_temp_max"]) if v is not None], default=None)
            vals = [d["name"], d["host"], "%.2f %%" % d["availability"] if d["availability"] is not None else "-",
                    _rep_dur(d["down"]) if d["down"] else "-", str(d["drops"] or "-"), _rep_dur(d["nosig"]) if d["nosig"] else "-",
                    "%s ms" % d["ping"] if d["ping"] is not None else "-", "%d C" % round(hot) if hot is not None else "-"]
            x = L
            for k, (name, w, right) in enumerate(cols):
                c = colr(d["availability"]) if k == 2 else ink
                pdf.text(x + 2, pdf.y, pdf.fit(vals[k], 8, w - 4, k == 2), 8, k == 2, c, right=(x + w - 2) if right else None)
                x += w
            strip = d.get("strip") or ""
            pdf.box(strip_x, pdf.y - 1, strip_w, 8, (0.95, 0.96, 0.97))
            i, n = 0, max(1, len(strip))
            while i < len(strip):                    # one box per run of the same state
                j = i
                while j < len(strip) and strip[j] == strip[i]:
                    j += 1
                if strip[i] in _PDF_COL:
                    pdf.box(strip_x + strip_w * i / n, pdf.y - 1, strip_w * (j - i) / n, 8, _PDF_COL[strip[i]])
                i = j
            pdf.y -= 4
            pdf.line(L, pdf.y, R, pdf.y)
            pdf.y -= 10
        pdf.need(30)
        x = L
        for key, label in (("u", "online"), ("w", "unstable"), ("d", "offline"), ("n", "no signal / audio / program"),
                           ("s", "switched off / starting"), ("r", "maintenance"), ("p", "paused")):
            pdf.box(x, pdf.y - 1, 7, 7, _PDF_COL[key])
            pdf.text(x + 10, pdf.y, label, 7, color=muted)
            x += 14 + pdf.width(label, 7)
        pdf.y -= 12
        pdf.text(L, pdf.y, "Available = time online / time it should have been on (switched off, paused, starting and maintenance "
                           "times don't count). Blank = Show Monitor wasn't running.", 7, color=muted)
        pdf.y -= 10
    else:
        pdf.text(L, pdf.y, "No devices recorded in this time.", 9, color=muted)
        pdf.y -= 14

    # incidents
    heading("Incidents")
    icols = [("Started", 74), ("Device", 112), ("What happened", 0), ("Back", 74), ("Lasted", 58)]
    what_w = R - L - sum(c[1] for c in icols)
    if inc:
        def inc_head():
            x = L
            for name, w in icols:
                pdf.text(x + 2, pdf.y, name.upper(), 6.5, True, muted, right=(x + (w or what_w) - 2) if name == "Lasted" else None)
                x += w or what_w
            pdf.y -= 5
            pdf.line(L, pdf.y, R, pdf.y)
            pdf.y -= 11
        inc_head()
        for i in inc:
            what = pdf.wrap("%s: %s" % (i["kind"].upper(), i["detail"] or ""), 8, what_w - 6)
            if pdf.need(12 * len(what) + 8):
                inc_head()
            x = L
            pdf.text(x + 2, pdf.y, when(i["start"]), 8)
            x += icols[0][1]
            pdf.text(x + 2, pdf.y, pdf.fit(i["name"], 8, icols[1][1] - 4), 8)
            x += icols[1][1]
            for k, ln in enumerate(what):
                pdf.text(x + 2, pdf.y - 11 * k, ln, 8)
            x += what_w
            pdf.text(x + 2, pdf.y, when(i["end"]) if i["end"] else "not back by the end", 8, not i["end"], ink if i["end"] else bad)
            x += icols[3][1]
            pdf.text(0, pdf.y, _rep_dur((i["end"] or t1) - i["start"]), 8, right=x + icols[4][1] - 2)
            pdf.y -= 11 * len(what) - 7
            pdf.line(L, pdf.y, R, pdf.y)
            pdf.y -= 11
    else:
        pdf.text(L, pdf.y, "No device went offline and no signal was lost." if data["samples"] else "-", 9, data["samples"] > 0,
                 good if data["samples"] else muted)
        pdf.y -= 14

    def two_col(title, rows):
        heading(title)
        for ts, who, what in rows:
            body = pdf.wrap((who + ": " if who else "") + (what or ""), 8, R - L - 86)
            pdf.need(11 * len(body) + 6)
            pdf.text(L + 2, pdf.y, when(ts), 8, color=muted)
            for k, ln in enumerate(body):
                pdf.text(L + 84, pdf.y - 11 * k, ln, 8)
            pdf.y -= 11 * len(body) - 7
            pdf.line(L, pdf.y, R, pdf.y)
            pdf.y -= 11
    if data["maint"]:
        two_col("Maintenance / rehearsal", [(e["ts"], "", e.get("detail") or "") for e in data["maint"]])
    if data["notes"]:
        two_col("Warnings", [(e["ts"], e.get("name") or "", e.get("detail") or "") for e in data["notes"]])
    return pdf.build("%s - show report" % data["show"],
                     "Made by Show Monitor v%s - checked every few seconds, recorded every minute - printed %s" % (
                         APP_VERSION, datetime.now().strftime("%d %b %Y %H:%M")))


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
    "telegram_token": "", "telegram_chats": "", "telegram_topics": {}, "telegram_welcome_on": True, "telegram_welcome": "",
    "telegram_owner": "", "telegram_people": {},
    "ntfy_server": "https://ntfy.sh", "ntfy_topic": "", "ntfy_token": "",
    "email_enabled": False, "smtp_host": "", "smtp_port": 587, "smtp_security": "starttls",
    "smtp_user": "", "smtp_password": "", "email_from": "", "email_to": "",
    "critical_only": False, "send_recovery": True, "send_signal": True, "send_info": True, "send_schedule": True,
    "batch_seconds": 20, "mute_until": 0, "alert_after_s": 0,
    "report_enabled": False, "report_times": "09:00",
    "showreport_enabled": False, "showreport_time": "18:00", "showreport_hours": 24,
    "opencheck_enabled": False, "opencheck_time": "09:00", "opencheck_days": "0,1,2,3,4,5,6", "opencheck_all_on": True,
    "opencheck_recheck": 15,
    "heartbeat_url": "", "heartbeat_minutes": 5,
}
ALERT_SECRETS = ("telegram_token", "smtp_password", "ntfy_token")
TG_TOPIC_WORDS = {"alerts": "alert", "alert": "alert", "attention": "alert", "show": "show", "reports": "report", "report": "report"}
TG_TOPIC_LABELS = {"alert": "Alerts", "show": "Show day", "report": "Reports"}
TG_ROLE_WORDS = {"tech": "tech", "readonly": "readonly", "read-only": "readonly", "read": "readonly", "viewer": "readonly"}
TG_ROLE_LABELS = {"owner": "Owner", "tech": "Tech", "readonly": "Read only"}
TG_LOCKED = ("/mute", "/unmute")      # + /topic with a word: Owner and Tech only
CLIENT_WARN_S = float(os.environ.get("SHOWMON_CLIENT_WARN_S", 3600))      # a client channel still failing: tell our team again after this long
TG_ADMIN_S = float(os.environ.get("SHOWMON_TG_ADMIN_S", 60))      # how long Steph trusts the group's admin list before asking again
WEEKDAYS = ("Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun")


def clean_alerts(data, current):
    out = dict(current)
    for key, default in ALERT_DEFAULTS.items():
        if key not in data or key in ("mute_until", "telegram_topics", "telegram_people"):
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
            out[key] = str(value or "").strip()[:1500 if key == "telegram_welcome" else 500]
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
    if out["telegram_owner"] and not re.fullmatch(r"\d{1,20}", out["telegram_owner"]):
        raise ValidationError("Pick the Telegram Owner from the list (type /whoami in the group first).")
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
    try:
        one = len(parse_times(out["opencheck_time"])) == 1
    except ValidationError:
        one = False
    if not one:
        raise ValidationError("Opening check: one time, like 09:00 (24-hour).")
    out["opencheck_time"] = parse_times(out["opencheck_time"])[0]
    days = sorted(set(int(x) for x in re.findall(r"\d", str(out["opencheck_days"])) if int(x) < 7))
    if not days:
        raise ValidationError("Opening check: tick at least one day.")
    out["opencheck_days"] = ",".join(str(x) for x in days)
    out["opencheck_recheck"] = min(120, max(0, out["opencheck_recheck"]))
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


SLOT_KINDS = {   # kind: (label, icon, default devices, default "check after" minutes)
    "pj_on": ("Projectors on", "📽", "projectors", 3),
    "audio_on": ("Audio on", "🔊", "audio", 3),
    "show_start": ("Show start", "🎬", "all", 0),
    "show_end": ("Show end", "🏁", "all", 0),
    "system_off": ("System off", "🌙", "projectors", 5),
    "check": ("Check", "🔎", "all", 0),
    "doors_open": ("Doors open", "🚪", "all", 0),
    "break_start": ("Break start", "☕", "all", 0),
    "break_end": ("Break end", "▶️", "all", 0),
    "audio_off": ("Audio off", "🔇", "audio", 5),
    "reminder": ("Reminder", "📝", "all", 0),
}
SLOT_TARGETS = ("all", "projectors", "audio", "critical")
SLOT_DELAYED = ("pj_on", "audio_on", "system_off", "check", "audio_off")     # checked N minutes after the slot time
SLOT_READY = ("show_start", "check", "doors_open", "break_end")             # the READY / NOT READY check
SLOT_NO_RECHECK = ("show_end", "break_start", "reminder")                  # a summary / a note: never checked again
SLOT_PLAN_DEFAULT = {"plans": [{"id": "p1", "name": "Every day"}], "week": ["p1"] * 7, "dates": {}}


def clean_slots(entries):
    """Show slots (Boss, 19 Oct 2026): times in the day when something should have happened. Each one is checked (a message to
    our team every time) and, when "client" is ticked, the client gets a plain line with the time (never problems)."""
    out = []
    for raw in entries or []:
        if not isinstance(raw, dict):
            continue
        kind = raw.get("kind") if raw.get("kind") in SLOT_KINDS else "check"
        label0, _icon, target0, delay0 = SLOT_KINDS[kind]
        t = parse_times(str(raw.get("time") or ""))
        if len(t) != 1:
            raise ValidationError("Each slot needs one time, like 17:00.")
        days = sorted(set(int(d) for d in (raw.get("days") or []) if str(d).isdigit() and 0 <= int(d) <= 6))
        if not days:
            raise ValidationError("Pick at least one day for the %s slot." % t[0])
        target = str(raw.get("target") or target0)[:4000]
        if target.startswith("devices:"):
            ids = [i for i in target[8:].split(",") if re.fullmatch(r"[\w-]{1,40}", i)]
            if not ids:
                raise ValidationError("The %s slot is set to chosen devices, but none are ticked." % t[0])
            target = "devices:" + ",".join(dict.fromkeys(ids))
        elif target.startswith("group:"):
            target = target[:60]
        elif target not in SLOT_TARGETS:
            target = target0
        try:      # "check after": seconds since 20 Oct 2026 (delay_s, up to 1 hour); older saves have minutes (delay)
            delay_s = int(raw["delay_s"]) if raw.get("delay_s") is not None else int(raw.get("delay", delay0)) * 60
        except (TypeError, ValueError):
            delay_s = delay0 * 60
        delay_s = min(3600, max(0, delay_s)) if kind in SLOT_DELAYED else 0
        client_msg = re.sub(r"[ \t]+", " ", str(raw.get("client_msg") or "")).strip()[:300]
        label = re.sub(r"\s+", " ", str(raw.get("label") or "")).strip()[:40] or label0
        note = re.sub(r"[ \t]+", " ", str(raw.get("note") or "")).strip()[:200]
        if kind == "reminder":
            if not note:
                raise ValidationError("The %s reminder needs its message." % t[0])
            target = "all"
        plan = str(raw.get("plan") or "p1")
        # 📷 picture (Boss 20 Oct 2026): N s after the slot runs, a picture from the chosen cameras ([] = every camera) goes with its message
        photo = bool(raw.get("photo")) and kind != "reminder"
        cams = [str(i) for i in (raw.get("photo_cams") or []) if re.fullmatch(r"[\w-]{1,40}", str(i))][:6] if isinstance(raw.get("photo_cams"), list) else []
        try:
            pdelay = min(600, max(0, int(raw.get("photo_delay_s", 30))))
        except (TypeError, ValueError):
            pdelay = 30
        # who gets the picture (Boss 21 Oct 2026): team | client | both; older saves had "to the client too" (photo_client)
        photo_to = raw.get("photo_to") if raw.get("photo_to") in ("team", "client", "both") else ("both" if raw.get("photo_client") else "team")
        out.append({"id": str(raw.get("id") or uuid.uuid4().hex[:8])[:16], "kind": kind, "time": t[0], "days": days, "target": target,
                    "photo": photo, "photo_cams": cams, "photo_delay_s": pdelay, "photo_to": photo_to, "photo_client": photo and photo_to != "team",
                    "photo_q": "light" if raw.get("photo_q") == "light" else "sharp",
                    "delay": delay_s // 60, "delay_s": delay_s, "client_msg": client_msg if kind != "reminder" else "",
                    "label": label, "client": bool(raw.get("client")) and kind != "reminder", "enabled": bool(raw.get("enabled", True)),
                    "plan": plan if re.fullmatch(r"[\w-]{1,16}", plan) else "p1", "note": note if kind == "reminder" else ""})
    if len(out) > 60:
        raise ValidationError("60 slots max.")
    return sorted(out, key=lambda e: e["time"])


def photo_for(slot, who):
    """Does this slot's picture go to "team" / "client"? (photo_to: team | client | both; older saves: photo_client)"""
    to = slot.get("photo_to") or ("both" if slot.get("photo_client") else "team")
    return bool(slot.get("photo")) and to in (who, "both")


def clean_slot_plans(raw):
    """Day plans (Boss, 20 Oct 2026): named sets of slots ("Normal day", "Weekend 2 shows"...), which plan runs on each weekday
    ("" = no slots that day) and special dates that run another plan (or none: closed / holiday)."""
    raw = raw if isinstance(raw, dict) else {}
    plans, ids, names = [], set(), set()
    for pl in raw.get("plans") or []:
        if not isinstance(pl, dict):
            continue
        pid = str(pl.get("id") or "")
        if not re.fullmatch(r"[\w-]{1,16}", pid) or pid in ids:
            raise ValidationError("Day plans: bad plan id.")
        name = re.sub(r"\s+", " ", str(pl.get("name") or "")).strip()[:30] or "Plan"
        if name.lower() in names:
            raise ValidationError("Two day plans are called \u201c%s\u201d." % name)
        ids.add(pid)
        names.add(name.lower())
        plans.append({"id": pid, "name": name})
    if len(plans) > 10:
        raise ValidationError("10 day plans max.")
    if not plans:
        return json.loads(json.dumps(SLOT_PLAN_DEFAULT))
    week = list(raw.get("week") or []) + [plans[0]["id"]] * 7
    week = [("" if w in ("", None) else str(w) if str(w) in ids else plans[0]["id"]) for w in week[:7]]
    dates = {}
    for k, v in (raw.get("dates") or {}).items() if isinstance(raw.get("dates"), dict) else []:
        try:
            datetime.strptime(str(k), "%Y-%m-%d")
        except ValueError:
            raise ValidationError("\u201c%s\u201d isn't a date like 2026-12-25." % str(k)[:20])
        v = "" if v in ("", None) else str(v)
        if v and v not in ids:
            raise ValidationError("The special date %s points at a day plan that doesn't exist." % k)
        dates[str(k)] = v
    if len(dates) > 400:
        raise ValidationError("400 special dates max.")
    return {"plans": plans, "week": week, "dates": dict(sorted(dates.items()))}


def fit_slots_to_plans(slots, plans):
    """Slots of a plan that's gone move to the first plan."""
    ids = [pl["id"] for pl in plans["plans"]]
    for sl in slots:
        if sl.get("plan") not in ids:
            sl["plan"] = ids[0]
    return slots


def clean_client(raw):
    raw = raw if isinstance(raw, dict) else {}
    emails = []
    for a in re.split(r"[,;\s]+", str(raw.get("emails") or "")):
        if not a:
            continue
        if not re.fullmatch(r"[^@\s<>\"']{1,64}@[A-Za-z0-9.-]{1,190}\.[A-Za-z]{2,24}", a):
            raise ValidationError("\u201c%s\u201d doesn't look like an email address." % a[:60])
        if a.lower() not in [e.lower() for e in emails]:
            emails.append(a)
    if len(emails) > 10:
        raise ValidationError("10 client email addresses max.")
    chats = []
    for c in re.split(r"[,;\s]+", str(raw.get("telegram") or "")):
        if not c:
            continue
        if not re.fullmatch(r"-?\d{3,20}|@[A-Za-z][A-Za-z0-9_]{4,31}", c):
            raise ValidationError("\u201c%s\u201d isn't a Telegram chat ID (press Find the client's chat)." % c[:40])
        if c not in chats:
            chats.append(c)
    if len(chats) > 10:
        raise ValidationError("10 client Telegram chats max.")
    return {"title": re.sub(r"\s+", " ", str(raw.get("title") or "")).strip()[:80], "emails": ", ".join(emails), "telegram": ", ".join(chats)}


def client_team_overlap(client, alerts):
    """Client Telegram chats that are also on our team's list (they would get the problem messages too)."""
    team = set(c.strip() for c in str(alerts.get("telegram_chats") or "").split(",") if c.strip())
    return [c.strip() for c in str(client.get("telegram") or "").split(",") if c.strip() in team]


def check_client_team_overlap(client, alerts):
    both = client_team_overlap(client, alerts)
    if both:
        raise ValidationError("Telegram chat %s is on our team's alert list and the client's list: it would get the problem messages too. "
                              "Take it off one of the two." % ", ".join(both))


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


def telegram_text(chat, text, thread=0):
    """sendMessage's fields. thread: the group's topic (0 = its main chat, General)."""
    out = {"chat_id": chat, "text": text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True}
    if thread:
        out["message_thread_id"] = thread
    return out


def telegram_document(token, chat, filename, data, caption="", ctype="text/html", thread=0):
    """Upload a file to a Telegram chat (multipart form, like a browser would)."""
    if not token:
        raise ValueError("no Telegram bot token set")
    boundary = "----showmonitor" + uuid.uuid4().hex
    parts = []
    for key, value in (("chat_id", chat), ("caption", caption), ("parse_mode", "HTML")) + ((("message_thread_id", thread),) if thread else ()):
        parts.append(("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n" % (boundary, key, value)).encode("utf-8"))
    parts.append(("--%s\r\nContent-Disposition: form-data; name=\"document\"; filename=\"%s\"\r\nContent-Type: %s\r\n\r\n"
                  % (boundary, filename.replace('"', "'"), ctype)).encode("utf-8") + data + b"\r\n")
    body = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
    reply = http_json("%s/bot%s/sendDocument" % (TELEGRAM_API, token), timeout=60, raw=body,
                      ctype="multipart/form-data; boundary=" + boundary)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the file")
    return reply.get("result")


def telegram_photos(token, chat, photos, caption="", thread=0):
    """One picture (sendPhoto) or an album (sendMediaGroup, up to 10) with an HTML caption on the first one. photos = [(name, jpeg)]."""
    if not token:
        raise ValueError("no Telegram bot token set")
    photos = photos[:10]
    boundary = "----showmonitor" + uuid.uuid4().hex
    field = lambda k, v: ("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n" % (boundary, k, v)).encode("utf-8")
    file = lambda k, name, data: ("--%s\r\nContent-Disposition: form-data; name=\"%s\"; filename=\"%s\"\r\nContent-Type: image/jpeg\r\n\r\n"
                                  % (boundary, k, name.replace('"', "'"))).encode("utf-8") + data + b"\r\n"
    where = [field("chat_id", chat)] + ([field("message_thread_id", thread)] if thread else [])
    if len(photos) == 1:
        parts, method = where + [field("caption", caption), field("parse_mode", "HTML"), file("photo", photos[0][0], photos[0][1])], "sendPhoto"
    else:
        media = [dict({"type": "photo", "media": "attach://p%d" % i}, **({"caption": caption, "parse_mode": "HTML"} if i == 0 and caption else {}))
                 for i in range(len(photos))]
        parts = where + [field("media", json.dumps(media))] + [file("p%d" % i, n, d) for i, (n, d) in enumerate(photos)]
        method = "sendMediaGroup"
    body = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
    reply = http_json("%s/bot%s/%s" % (TELEGRAM_API, token, method), timeout=60, raw=body, ctype="multipart/form-data; boundary=" + boundary)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the picture")
    return reply.get("result")


def telegram_message(token, chat, text, photos=None, thread=0):
    """A message, or the pictures with the message as their caption (a long message: pictures first, then the text).
    If the pictures can't go, the text still goes (with a note). -> "" or the note about the pictures."""
    if photos:
        try:
            if len(text) <= 1000:
                telegram_photos(token, chat, photos, text, thread)
                return ""
            telegram_photos(token, chat, photos, text.split("\n")[0][:1000], thread)
        except ValueError as exc:
            text += "\n📷 (the picture couldn't be sent: %s)" % _h(str(exc)[:120])
            telegram_call(token, "sendMessage", telegram_text(chat, text, thread))
            return "picture not sent: %s" % exc
    telegram_call(token, "sendMessage", telegram_text(chat, text, thread))
    return ""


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
    if not (os.environ.get("INVOCATION_ID") or os.environ.get("SHOWMON_SUPERVISED")):   # systemd, or the Windows .exe's tray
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


# ---------- why did Show Monitor (re)start? (Boss, 23 Oct 2026: update / restart / reboot / power trip) ----------
ALIVE_EVERY = float(os.environ.get("SHOWMON_ALIVE_EVERY", "60"))
STARTUP_MSG_S = float(os.environ.get("SHOWMON_STARTUP_MSG_S", "45"))  # the start message waits this long (the first checks are in)    # s between "still alive" notes (a power trip is known to this)


def alive_path(monitor):
    return os.path.join(os.path.dirname(os.path.abspath(monitor.config_path)), ".alive")


def boot_info():
    """This boot of the computer: Linux's boot id (new on every boot) and the boot time (wall clock - uptime).
    Windows has no boot id: the boot time from GetTickCount64 (Fast Startup "shut down" keeps the uptime: only a restart counts)."""
    bid, bt = os.environ.get("SHOWMON_BOOT_ID", ""), None
    if not bid:
        try:
            with open("/proc/sys/kernel/random/boot_id") as fh:
                bid = fh.read().strip()
        except OSError:
            pass
    try:
        with open("/proc/uptime") as fh:
            bt = time.time() - float(fh.read().split()[0])
    except (OSError, ValueError, IndexError):
        if IS_WINDOWS:
            try:
                k = ctypes.windll.kernel32
                k.GetTickCount64.restype = ctypes.c_ulonglong
                bt = time.time() - k.GetTickCount64() / 1000.0
            except Exception:
                bt = None
    return bid, bt


def _same_boot(old, bid, bt):
    if old.get("boot_id") and bid:
        return old["boot_id"] == bid
    if old.get("boot_t") and bt:
        return abs(float(old["boot_t"]) - bt) < 120
    return True                                      # can't tell: don't claim a reboot


def write_alive(monitor, stopped=None):
    """The "still alive" note (every ALIVE_EVERY s) and, on a proper stop, how it stopped. Never raises."""
    bid, bt = boot_info()
    data = {"t": time.time(), "boot_id": bid, "boot_t": bt, "version": APP_VERSION, "pid": os.getpid()}
    if stopped:
        data.update(stopped=time.time(), how=stopped)
    try:
        tmp = alive_path(monitor) + ".tmp"
        with open(tmp, "w") as fh:
            json.dump(data, fh)
        os.replace(tmp, alive_path(monitor))
    except OSError:
        pass


def alive_writer(monitor):
    def run():
        while not monitor.stop_flag.is_set():
            write_alive(monitor)
            monitor.stop_flag.wait(ALIVE_EVERY)
    threading.Thread(target=run, name="alive", daemon=True).start()


def restart_reason(monitor, updated_from=None, rolled_back=None):
    """On start, before the first note of this run: what the last run's note says -> monitor.restart_info
    {kind first | update | rollback | restart | reboot | power | crash | frozen, since (stop / last sign of life), how, cause}."""
    info = {"kind": "first", "since": None, "how": "", "cause": "", "mono": time.monotonic(), "old": "", "new": APP_VERSION}
    try:
        with open(alive_path(monitor)) as fh:
            old = json.load(fh)
        if not isinstance(old, dict):
            raise ValueError
    except (OSError, ValueError):
        old = None
    bid, bt = boot_info()
    if old:
        same = _same_boot(old, bid, bt)
        if old.get("stopped"):
            info.update(since=float(old["stopped"]), how=str(old.get("how") or ""), cause="restart" if same else "reboot")
        else:
            info.update(since=float(old.get("t") or 0) or None, cause="crash" if same else "power")
        if os.path.exists(stuck_marker(monitor)):
            info["cause"] = "frozen"
        info["kind"] = info["cause"]
        info["old"] = str(old.get("version") or "")
    if rolled_back:
        info.update(kind="rollback", old=rolled_back)
    elif updated_from:
        info.update(kind="update", old=updated_from)
    elif info["old"] and info["old"] != APP_VERSION:
        info["kind"] = "update"                       # a new file put in by hand (USB / scp) since the last run
    monitor.restart_info = info
    return info


def restart_text(info, now=None):
    """The first line(s) of the "Show Monitor started" message (Telegram HTML)."""
    now = now if now is not None else time.time()
    back = now - (time.monotonic() - info["mono"])          # when this run started, on the clock as it is NOW (a Pi
    since = info.get("since")                               # without a clock battery may start before its time is set)
    hm = lambda ts: datetime.fromtimestamp(ts).strftime("%H:%M")
    off = back - since if since else None
    span = ""
    if off is not None and 0 <= off < 60 * 86400:
        day = "" if datetime.fromtimestamp(since).date() == datetime.fromtimestamp(back).date() else datetime.fromtimestamp(since).strftime("%a %d %b ")
        span = "%s%s → %s, off %s%s" % (day, hm(since), hm(back), "about " if info["cause"] in ("power", "crash", "frozen") else "", fmt_duration(off))
    why = {"restart": "it was stopped properly and started again" + (" (%s)" % info["how"] if info.get("how") else ""),
           "reboot": "the Show Monitor computer was restarted (shut down properly)",
           "power": "the Show Monitor computer went off without shutting down: power trip or sudden reboot",
           "crash": "Show Monitor stopped unexpectedly (the computer stayed on)",
           "frozen": "Show Monitor froze and restarted itself"}.get(info.get("cause"), "")
    k = info["kind"]
    if k == "update":
        lines = ["🔄 <b>Restarted for the new update</b>: v%s → v%s" % (_h(info["old"]), APP_VERSION)]
        if info.get("cause") in ("power", "crash", "frozen", "reboot"):
            lines.append("Why it restarted: " + why)
    elif k == "rollback":
        lines = ["⚠️ <b>The update to v%s failed to start</b>: back on v%s" % (_h(info["old"]), APP_VERSION)]
    elif k == "restart":
        lines = ["🔁 <b>Show Monitor was restarted</b>", why[0].upper() + why[1:]]
    elif k == "reboot":
        lines = ["🔁 <b>The Show Monitor computer was restarted</b> (shut down properly)"]
    elif k == "power":
        lines = ["⚡ <b>Power trip or sudden reboot</b>", "The Show Monitor computer went off without shutting down."]
    elif k == "crash":
        lines = ["⚠️ <b>Show Monitor stopped unexpectedly</b> and started again (the computer stayed on)"]
    elif k == "frozen":
        lines = ["⚠️ <b>Show Monitor froze</b> and restarted itself"]
    else:
        lines = ["▶️ <b>Show Monitor started</b>"]
    if span:
        lines.append(("Last sign of life " if info["cause"] in ("power", "crash") else "") + span)
    return "\n".join(lines)


class Notifier(object):
    """Sends alerts, the daily report, the watchdog heartbeat, and runs the power schedule."""
    ICONS = {"DOWN": "🔴", "UP": "🟢", "NOSIG": "🟣", "SIGOK": "🟢", "INFO": "🔸"}

    def __init__(self, monitor, port=8765):
        self.m, self.port = monitor, port
        self.lock = threading.Lock()
        self.pending, self.first_at = [], 0.0
        self.chats_seen = {}            # chat id -> name (people who messaged the bot)
        self.status = {"telegram": "", "email": "", "heartbeat": "", "last_alert": 0}
        self.tg_admins = {}         # chat -> (when asked, set of admins' numbers, whether the last question failed)
        self.client_failing = {}    # client channel -> when our team was last told it's failing
        self.slot_day = {}             # slot id -> its last result today {d, t, ok, w} (the page's Today strip)
        self.started = time.time()
        self.next_heartbeat = 0.0
        self.done = set()               # report / schedule slots already handled ("2026-10-05 09:30 id")
        self.slot_rechecks = {}         # show slot key -> (when, slot): checked again once when it wasn't OK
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

    @staticmethod
    def topic_of(cfg, chat, kind):
        return int((((cfg.get("telegram_topics") or {}).get(str(chat)) or {}).get(kind) or {}).get("id") or 0)

    def _to_topic(self, cfg, chat, kind, send):
        """send(thread, warning) into the chat's topic for this kind of message. A topic that was deleted or closed must
        never lose an alert: it then goes to the group's main chat, with a line saying so."""
        thread = self.topic_of(cfg, chat, kind)
        try:
            return send(thread, "")
        except ValueError as exc:
            if not thread or not re.search(r"thread|topic", str(exc), re.I):
                raise
            self.status["telegram_topic"] = "%s %s topic: %s" % (datetime.now().strftime("%H:%M"), TG_TOPIC_LABELS[kind], str(exc)[:120])
            return send(0, "⚠️ The %s topic can't be used (%s). Type <code>/topic %s</code> in the right topic.\n"
                        % (TG_TOPIC_LABELS[kind], _h(str(exc)[:80]), TG_TOPIC_LABELS[kind].split()[0].lower()))

    def set_topic(self, chat, kind, thread, name):
        with self.m.lock:
            topics = json.loads(json.dumps(self.m.alerts.get("telegram_topics") or {}))
            topics.setdefault(str(chat), {})[kind] = {"id": int(thread or 0), "name": str(name)[:60]}
            self.m.alerts["telegram_topics"] = topics
            self.m.add_event("INFO", None, "Telegram: %s messages now go to %s" % (TG_TOPIC_LABELS[kind], str(name)[:60]))
        self.m.save()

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
            (kind == "INFO" and detail.startswith(("spare is answering again", "switched on by itself", "switched off by itself"))) or \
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
        calm = all(e["kind"] == "INFO" and (e.get("detail") or "").startswith(
            ("spare is answering again", "switched on by itself", "switched off by itself", "Maintenance")) for e in events)
        self.notify(head + "\n" + "\n".join(lines), head, level="problem" if downs else "ok", topic="report" if calm else "alert")

    # ----- sending -----
    def site(self):
        return self.m.show_name or APP_NAME

    def dashboard_line(self):
        ips = local_ipv4_addresses()
        return "Dashboard (via VPN): http://%s:%d" % (ips[0], self.port) if ips else ""

    def notify(self, html_text, subject, force=False, level="info", only=None, photos=None, topic="alert"):
        """Send to every channel that's set up. Returns {"telegram": "ok"/error, "ntfy": ..., "email": ...}.
        level: problem / ok / info / schedule (sets the phone notification priority and icon).
        photos [(name, jpeg)]: Telegram gets them with the message as caption, the email as attachments (a slot's 📷 picture).
        topic: alert / show / report: which topic of a Telegram group with Topics it goes to (the bot's /topic)."""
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
                    note = self._to_topic(cfg, chat, topic, lambda th, warn, chat=chat: telegram_message(cfg["telegram_token"], chat, warn + text, photos, th))
                    if note:
                        errs.append("%s: %s" % (chat, note))
                except ValueError as exc:
                    errs.append("%s: %s" % (chat, exc))
                    if subject != "test":
                        self._retry_later("telegram", lambda first, chat=chat, text=text: self._to_topic(
                            self.cfg(), chat, topic, lambda th, warn: telegram_call(self.cfg()["telegram_token"], "sendMessage", telegram_text(
                                chat, warn + "(Sent late: the try at %s failed.)\n" % first + text, th))))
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
                send_email(cfg, "[Show Monitor] %s: %s" % (self.site(), subj), body, [(n, d, "image/jpeg") for n, d in photos or []])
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

    # ----- opening check (Legion, 18 Oct 2026): one message before the venue opens -----
    @staticmethod
    def _oc_warn_what(d, warn_ms):
        info = (d.get("signal") or {}).get("info") or {}
        why = list(info.get("errors") or [])
        if info.get("error"):
            why.append(str(info["error"]))
        st = d.get("stats") or {}
        if st.get("warn"):
            why.append(st["warn"])
        aud = d.get("audio") or {}
        if aud.get("state") == "loud" or (aud.get("state") == "na" and aud.get("text")):
            why.append(aud.get("text") or "too loud")
        if d.get("latency") is not None and d["latency"] > warn_ms:
            why.append("slow %d ms" % d["latency"])
        if d.get("fails"):
            why.append("missed %d repl%s" % (d["fails"], "y" if d["fails"] == 1 else "ies"))
        return ", ".join(_h(w) for w in why[:3]) or "unstable"

    @staticmethod
    def _oc_nosig_what(d):
        aud, sig, watch = d.get("audio") or {}, d.get("signal") or {}, d.get("watch") or {}
        if sig.get("state") == "bad":
            return "NO SIGNAL" + (" (%s)" % _h(sig["text"]) if sig.get("text") else "")
        if watch.get("state") == "bad":
            return _h(watch.get("text") or "program stopped / screen missing")
        if aud.get("state") == "silent":
            return _h(aud.get("text") or "no audio")
        return "no signal"

    def opening_check(self, cfg=None, title="Opening check", target="all", icon="🌅"):
        """Everything checked once, as one message: READY / NOT READY, what to fix, what to watch, the night.
        -> {ready, fix, watch, known, text (Telegram HTML)}. Boss: know before the visitors come, without opening the page.
        Same kind of problem = one line ("In standby (10): PJ 1, PJ 2, ..."); 3 or fewer = one line each with details.
        Acknowledged problems are listed as known and don't block READY (Osaka's iPads / MacBook are offline every day)."""
        cfg = cfg or self.cfg()
        all_on = cfg.get("opencheck_all_on", True)
        snap = self.m.snapshot()
        now, warn_ms = time.time(), snap["settings"].get("warn_latency_ms", 50)
        groups = {}           # (section, order, icon, title) -> [(name, detail)]
        maint, paused, ok, total = [], 0, 0, 0
        def add(section, order, icon, label, name, detail=""):
            groups.setdefault((section, order, icon, label), []).append((name, detail))
        for d in self.slot_devices(snap["devices"], target or "all"):
            st = d["state"]
            if st == "paused":
                paused += 1
                continue
            total += 1
            nm = ("★ " if d.get("critical") else "") + _h(d["name"])
            if st == "up":
                ok += 1
            elif st in ("down", "unknown"):
                if d.get("acked"):
                    add("known", 1, "🔴", "Offline", nm, "offline since " + datetime.fromtimestamp(d.get("since") or now).strftime("%a %H:%M"))
                else:
                    add("fix", 1, "🔴", "Offline", nm, "offline for " + fmt_duration(now - (d.get("since") or now)) if st == "down" else "no answer yet")
            elif st == "nosignal":
                what = self._oc_nosig_what(d)
                kind = "No audio" if what.lower().startswith("no audio") else "No signal" if what.startswith("NO SIGNAL") else "Program / screen"
                add("known" if d.get("acked") else "fix", 2, "🟣", kind, nm, what)
            elif st == "maint":
                m = d.get("maint") or {}
                maint.append("%s (until %s%s)" % (nm, datetime.fromtimestamp(m.get("until") or now).strftime("%H:%M"),
                                                 ": " + _h(m["note"]) if m.get("note") else ""))
            elif st == "off" and d.get("self_power"):
                add("off", 3.5, "⚪", "Off as planned (switches on / off by itself)", nm)
            elif st in ("standby", "off"):
                purpose = d.get("power_expect") == "off"
                add("fix" if all_on else "off", 3 if purpose else 2.5, "⚪",
                    "Still switched off (marked off on purpose)" if purpose else "In standby", nm)
            elif st in ("starting", "warming"):
                add("watch", 1, "⏳", "Still starting up", nm)
            else:
                add("watch", 2, "🟠", "Warning", nm, self._oc_warn_what(d, warn_ms))
        def section(name):
            out = []
            for key in sorted((k for k in groups if k[0] == name), key=lambda k: k[1]):
                items = groups[key]
                if len(items) <= 3:
                    out += ["%s %s · %s" % (key[2], n, det or key[3].lower()) for n, det in items]
                else:
                    names = ", ".join(n for n, _ in items[:12]) + (" +%d more" % (len(items) - 12) if len(items) > 12 else "")
                    out.append("%s %s (%d): %s" % (key[2], key[3], len(items), names))
            return out
        count = lambda name: sum(len(v) for k, v in groups.items() if k[0] == name)
        fix, watch, known, off = section("fix"), section("watch"), section("known"), section("off")
        n_fix, n_watch, n_known = count("fix"), count("watch"), count("known")
        net = snap.get("net_lost")
        if net:
            fix.insert(0, "❌ No device answers since %s: Show Monitor's own network or switch may be down" %
                       datetime.fromtimestamp(net["since"]).strftime("%H:%M"))
            n_fix += 1
        ready = not n_fix
        head = ("✅ <b>READY</b> · %d / %d OK" % (ok, total)) if ready else \
            ("⚠️ <b>NOT READY</b> · %d to fix · %d / %d OK" % (n_fix, ok, total))
        if n_known:
            head += " · %d known" % n_known
        lines = ["%s <b>%s</b> · %s" % (icon, title, datetime.now().strftime("%a %d %b")), head]
        if fix:
            lines += ["", "<b>Fix before opening:</b>"] + fix
        if watch:
            lines += ["", "<b>Keep an eye on:</b>"] + watch
        if known:
            lines += ["", "<b>Known (acknowledged):</b>"] + known
        if off:
            lines += ["", "<b>Off as planned:</b>"] + off
        extra = []
        if maint:
            extra.append("🔧 Maintenance: " + "; ".join(maint[:5]) + (" +%d more" % (len(maint) - 5) if len(maint) > 5 else ""))
        if paused:
            extra.append("⏸ %d paused device%s not checked" % (paused, "" if paused == 1 else "s"))
        night = [e for e in list(self.m.events) if e["ts"] >= now - 12 * 3600 and e["kind"] == "DOWN" and e.get("device_id")
                 and not e.get("net") and not e.get("maint") and "since Show Monitor started" not in (e.get("detail") or "")]
        if night:
            extra.append("🌙 Last 12 h: %d drop%s · %s" % (len(night), "" if len(night) == 1 else "s", ", ".join(
                "%s %s" % (_h(e.get("name") or "?"), datetime.fromtimestamp(e["ts"]).strftime("%H:%M")) for e in night[-4:])))
        else:
            extra.append("🌙 Last 12 h: no drops")
        if self.muted(cfg):
            extra.append("🔕 Alerts are muted until %s" % datetime.fromtimestamp(cfg["mute_until"]).strftime("%H:%M"))
        lines += [""] + extra
        dash = self.dashboard_line()
        if dash:
            lines.append(dash)
        return {"ready": ready, "fix": n_fix, "watch": n_watch, "known": n_known, "text": "\n".join(lines)}

    def send_opening_check(self, recheck=False):
        """The scheduled check (and its re-check while NOT READY). Sent even when alerts are muted (like the show report)."""
        cfg = self.cfg()
        r = self.opening_check(cfg, "Opening check again" if recheck else "Opening check")
        if recheck and r["ready"]:
            r["text"] = r["text"].replace("✅ <b>READY</b>", "✅ <b>READY now</b>", 1)
        res = self.notify(r["text"], "opening check: " + ("ready" if r["ready"] else "NOT READY"), force=True,
                          level="ok" if r["ready"] else "problem", topic="show" if r["ready"] and not recheck else "alert")
        self.status["opencheck"] = "%s %s" % (datetime.now().strftime("%H:%M"), "ready" if r["ready"] else "NOT READY")
        return r, res

    # ----- show slots (Boss, 19 Oct 2026): projectors on / audio on / show start / show end / system off -----
    @staticmethod
    def slot_devices(devices, target):
        devices = [d for d in devices if not d.get("spare")]        # spares are never part of a check
        if target == "projectors":
            return [d for d in devices if d.get("check") == "pjlink"]
        if target == "audio":
            return [d for d in devices if (d.get("audio_src") or "none") != "none"]
        if target == "critical":
            return [d for d in devices if d.get("critical")]
        if str(target).startswith("group:"):
            return [d for d in devices if d.get("group") == target[6:]]
        if str(target).startswith("devices:"):
            ids = target[8:].split(",")
            return [d for d in devices if d["id"] in ids]
        return list(devices)

    @staticmethod
    def _slot_lines(cats):
        """[(icon, label, [(name, detail)])] -> lines; more than 3 of a kind = one line with the names."""
        out = []
        for icon, label, items in cats:
            if not items:
                continue
            if len(items) <= 3:
                out += ["%s %s · %s" % (icon, n, det or label.lower()) for n, det in items]
            else:
                names = ", ".join(n for n, _ in items[:12]) + (" +%d more" % (len(items) - 12) if len(items) > 12 else "")
                out.append("%s %s (%d): %s" % (icon, label, len(items), names))
        return out

    @staticmethod
    def _today_ts(values, now):
        """The times from today (since midnight, not in the future)."""
        midnight = datetime(now.year, now.month, now.day).timestamp()
        return [v for v in values if v and midnight <= v <= now.timestamp() + 1]

    def _pj_first_on(self, devices, now):
        """When the projectors came on today (the first one), or None."""
        got = self._today_ts([d.get("on_at") for d in devices if d.get("check") == "pjlink"], now)
        return min(got) if got else None

    @staticmethod
    def plan_for(day, plans):
        """The day plan that runs on a date ("" = no slots that day)."""
        return plans["dates"].get(day.isoformat(), plans["week"][day.weekday()])

    def slot_runs(self, slot, day, plans):
        return bool(slot.get("enabled", True)) and day.weekday() in slot["days"] and slot.get("plan", "p1") == self.plan_for(day, plans)

    def _show_summary(self, slot, devs, peers, now, head, kind, hm):
        """Show end / break start: what dropped since the plan's latest Show start before this slot (else the last 6 h)."""
        end_ts = now.timestamp()
        starts = [x["time"] for x in peers if x["kind"] == "show_start" and x["time"] <= slot["time"]]
        start_hm = max(starts) if starts else None
        start_ts = datetime.combine(now.date(), datetime.strptime(start_hm, "%H:%M").time()).timestamp() if start_hm else end_ts - 6 * 3600
        ids = set(d["id"] for d in devs)
        evs = [e for e in list(self.m.events) if start_ts <= e["ts"] <= end_ts and e.get("device_id") in ids and not e.get("net") and not e.get("maint")]
        probs = []
        for i, e in enumerate(evs):
            if e["kind"] == "DOWN" and "since Show Monitor started" not in (e.get("detail") or "") or e["kind"] == "NOSIG":
                back = next((x for x in evs[i + 1:] if x.get("device_id") == e.get("device_id") and
                             x["kind"] == ("UP" if e["kind"] == "DOWN" else "SIGOK")), None)
                what = "offline" if e["kind"] == "DOWN" else ("no audio" if (e.get("detail") or "").startswith("NO AUDIO") else "no signal")
                probs.append("%s %s %s %s%s" % ("🔴" if e["kind"] == "DOWN" else "🟣", _h(e.get("name") or "?"), what, hm(e["ts"]),
                                               " → back %s" % hm(back["ts"]) if back else " → not back yet"))
        so_far = kind == "break_start"
        span = ("show %s–%s%s" % (start_hm, slot["time"], " so far" if so_far else "")) if start_hm else "the last 6 h"
        okn = sum(1 for d in devs if d["state"] == "up")
        counted = sum(1 for d in devs if d["state"] != "paused")
        lines = [head + " · " + span]
        if probs:
            lines += ["⚠️ <b>%d problem%s %s</b>" % (len(probs), "" if len(probs) == 1 else "s", "so far" if so_far else "during the show")] + probs[:8] + \
                     (["+%d more (History window)" % (len(probs) - 8)] if len(probs) > 8 else [])
        else:
            lines.append("✅ No drops so far" if so_far else "✅ No drops during the show")
        lines.append("Now: %d / %d OK" % (okn, counted))
        return not probs, "\n".join(lines), start_hm

    def slot_check(self, slot, cfg=None, again=False, now=None, client_title=None):
        """-> {ok, text (our team, Telegram HTML), client (plain times or None), client_subject}. Never sends anything.
        A slot's own client message (client_msg, Boss 20 Oct 2026) replaces the default lines under the client's name / date line:
        {name} {date} {time} {label} and, where the slot has them, {on} (first projector on) {start} {end} {off} (last one off)."""
        now = now or datetime.now()
        r = self._slot_check(slot, cfg, again, now, client_title)
        vals = r.pop("vals", {})
        msg = slot.get("client_msg") or ""
        if msg and r.get("client"):
            vals = dict(vals, time=slot["time"], date=now.strftime("%a %d %b"), label=slot["label"])
            body = re.sub(r"\{(name|date|time|label|on|start|end|off)\}", lambda m: str(vals.get(m.group(1)) or ""), msg)
            r["client"] = "%s <b>%s</b> · %s\n%s" % (SLOT_KINDS[slot["kind"]][1], _h(vals.get("name") or ""), vals["date"], _h(body))
        return r

    def _slot_check(self, slot, cfg=None, again=False, now=None, client_title=None):
        cfg = cfg or self.cfg()
        now = now or datetime.now()
        kind = slot["kind"]
        label, icon = slot["label"], SLOT_KINDS[kind][1]
        snap = self.m.snapshot()
        devs = self.slot_devices(snap["devices"], slot["target"])
        hm = lambda ts: datetime.fromtimestamp(ts).strftime("%H:%M")
        title = "%s %s%s" % (slot["time"], label, " (again)" if again else "")
        when = " · checked %s" % now.strftime("%H:%M") if kind in SLOT_DELAYED else ""
        head = "%s <b>%s</b>%s" % (icon, _h(title), when)
        with self.m.lock:
            client = dict(self.m.client)
            slots = [dict(x) for x in self.m.slots]
        # the other slots of the same day plan on this weekday (Show start for a summary, Break end for the break's end...)
        peers = [x for x in slots if x.get("plan", "p1") == slot.get("plan", "p1") and x.get("enabled", True) and now.weekday() in x["days"]]
        site = (client_title if client_title is not None else client.get("title")) or self.site()   # Try: the name typed in the window
        date = now.strftime("%a %d %b")
        # a slot renamed by Boss ("Session 1 Start", "Session 2 End / 15m Break") says that name to the client too (20 Oct 2026);
        # a slot with its standard name keeps the standard words
        named = slot["label"] != SLOT_KINDS[kind][0]
        say = lambda standard: _h(slot["label"]) if named else standard
        r = {"ok": True, "text": "", "client": None, "client_subject": "", "vals": {"name": site}}
        if kind == "reminder":
            r["text"] = "%s <b>%s</b>\n%s" % (icon, _h(title), _h(slot.get("note") or ""))
            return r
        if kind in SLOT_READY:
            oc = self.opening_check(cfg, _h(title), slot["target"], icon)   # the label is typed by people: escaped
            r["ok"] = oc["ready"]
            r["text"] = oc["text"].replace("✅ <b>READY</b>", "✅ <b>READY now</b>", 1) if again and oc["ready"] else oc["text"]
            if kind == "show_start":
                pjs = [d for d in snap["devices"] if d.get("check") == "pjlink"]
                pj_slots = [x for x in peers if x["kind"] == "pj_on"]
                if pj_slots:
                    pjs = [d for x in pj_slots for d in self.slot_devices(snap["devices"], x["target"])]
                first = self._pj_first_on(pjs, now)
                lines = ["🎬 <b>%s</b> · %s" % (_h(site), date)]
                if named:
                    lines.append("🎬 %s · %s" % (_h(slot["label"]), slot["time"]))
                if first:
                    lines.append("📽 Projectors on: %s" % hm(first))
                if not named:
                    lines.append("✅ Show started: %s" % slot["time"])
                elif oc["ready"]:
                    lines.append("✅ All systems ready")
                r["vals"].update(on=hm(first) if first else "", start=slot["time"])
                r["client"], r["client_subject"] = "\n".join(lines), "show started %s" % slot["time"]
            elif kind == "doors_open":
                r["client"], r["client_subject"] = "🚪 <b>%s</b> · %s\n🚪 %s: %s" % (_h(site), date, say("Doors open"), slot["time"]), "doors open %s" % slot["time"]
            elif kind == "break_end":
                r["client"], r["client_subject"] = "▶️ <b>%s</b> · %s\n▶️ %s: %s" % (_h(site), date, say("Show back on"), slot["time"]), "show back on %s" % slot["time"]
            return r
        if kind in ("show_end", "break_start"):
            r["ok"], r["text"], start_hm = self._show_summary(slot, devs, peers, now, head, kind, hm)
            if kind == "show_end":
                cl = ["🏁 <b>%s</b> · %s" % (_h(site), date)]
                if named:        # like our team's line (Boss's picture): "🏁 Session 2 End / 15m Break · show 18:30–19:00" + no drops
                    cl.append("🏁 %s · %s" % (_h(slot["label"]), "show %s–%s" % (start_hm, slot["time"]) if start_hm else slot["time"]))
                    if r["ok"]:
                        cl.append("✅ No drops during the show")
                else:
                    if start_hm:
                        cl.append("🎬 Show: %s – %s" % (start_hm, slot["time"]))
                    cl.append("✅ Show ended: %s" % slot["time"])
                r["vals"].update(start=start_hm or "", end=slot["time"])
                r["client"], r["client_subject"] = "\n".join(cl), "show ended %s" % slot["time"]
            else:
                ends = sorted(x["time"] for x in peers if x["kind"] == "break_end" and x["time"] > slot["time"])
                line = "☕ %s: %s – %s" % (say("Break"), slot["time"], ends[0]) if ends else "☕ %s: %s" % (say("Break started"), slot["time"])
                r["client"], r["client_subject"] = "☕ <b>%s</b> · %s\n%s" % (_h(site), date, line), "break %s" % slot["time"]
            return r
        good, known, maint, cats = [], [], [], []
        if kind == "pj_on":
            offline, standby, warming, offp = [], [], [], []
            for d in devs:
                st, nm = d["state"], _h(d["name"])
                pw = ((d.get("signal") or {}).get("info") or {}).get("power")
                if st == "paused":
                    continue
                if st == "maint":
                    maint.append(nm)
                elif st in ("down", "unknown"):
                    (known if d.get("acked") else offline).append((nm, "offline"))
                elif d.get("check") == "pjlink" and pw and pw != "Unknown":
                    if pw == "On":
                        good.append(d)
                    elif pw == "Warming up":
                        warming.append((nm, "still warming up"))
                    else:
                        (offp if d.get("power_expect") == "off" else standby).append((nm, "in standby" if pw == "Standby" else pw.lower()))
                elif st in ("standby", "off"):
                    (offp if d.get("power_expect") == "off" else standby).append((nm, "switched off"))
                else:
                    good.append(d)
            cats = [("🔴", "Offline", offline), ("⚪", "Still in standby", standby), ("⏳", "Still warming up", warming),
                    ("⚪", "Marked off on purpose", offp)]
            word, first = "on", self._pj_first_on(good, now)
            note = "First one on at %s" % hm(first) if first else ""
            if slot.get("client"):
                r["client"] = "📽 <b>%s</b> · %s\n📽 %s: %s" % (_h(site), date, say("Projectors on"), hm(first)) if first else None
                r["vals"]["on"] = hm(first) if first else ""
                r["client_subject"] = "projectors on %s" % (hm(first) if first else "")
        elif kind == "audio_on":
            offline, silent, nometer = [], [], []
            for d in devs:
                st, nm = d["state"], _h(d["name"])
                if st == "paused" or not d.get("audio"):
                    continue
                a = (d.get("audio") or {}).get("state")
                if st == "maint":
                    maint.append(nm)
                elif st in ("down", "unknown"):
                    (known if d.get("acked") else offline).append((nm, "offline"))
                elif a in ("ok", "loud"):
                    good.append(d)
                elif a == "silent":
                    silent.append((nm, _h((d.get("audio") or {}).get("text") or "no audio")))
                else:
                    nometer.append((nm, _h((d.get("audio") or {}).get("text") or "no meters from the mixer")))
            cats = [("🔴", "Offline", offline), ("🟣", "No audio", silent), ("🟠", "No meters", nometer)]
            word, note = "playing", ""
            if slot.get("client"):
                r["client"], r["client_subject"] = "🔊 <b>%s</b> · %s\n🔊 %s: %s" % (_h(site), date, say("Audio on"), slot["time"]), "audio on %s" % slot["time"]
        elif kind == "audio_off":
            playing, cant = [], []
            for d in devs:
                st, nm = d["state"], _h(d["name"])
                if st == "paused" or not d.get("audio"):
                    continue
                a = (d.get("audio") or {}).get("state")
                if st == "maint":
                    maint.append(nm)
                elif st in ("down", "unknown", "standby", "off") or a == "silent":
                    good.append(d)
                elif a in ("ok", "loud"):
                    playing.append((nm, "still playing"))
                else:
                    cant.append(nm)
            cats = [("🔊", "Still playing", playing)]
            word, note = "off", ""
            if cant:
                maint_note = "No meters (can't tell): " + ", ".join(cant)
                known.append((maint_note, ""))
            if slot.get("client"):
                r["client"], r["client_subject"] = "🔇 <b>%s</b> · %s\n🔇 %s: %s" % (_h(site), date, say("Audio off"), slot["time"]), "audio off %s" % slot["time"]
        else:   # system_off
            still = []
            for d in devs:
                st, nm = d["state"], _h(d["name"])
                pw = ((d.get("signal") or {}).get("info") or {}).get("power")
                if st == "paused":
                    continue
                if st == "maint":
                    maint.append(nm)
                elif d.get("check") == "pjlink" and pw and pw != "Unknown" and st not in ("down", "unknown"):
                    if pw in ("Standby", "Cooling down"):
                        good.append(d)
                    else:
                        still.append((nm, "still %s" % pw.lower()))
                elif st in ("standby", "off", "down", "unknown"):
                    good.append(d)
                else:
                    still.append((nm, "still on"))
            cats = [("🔆", "Still on", still)]
            word = "off"
            offs = self._today_ts([d.get("off_at") for d in good if d.get("check") == "pjlink"], now)
            note = "Last one off at %s" % hm(max(offs)) if offs else ""
            if slot.get("client"):
                r["client"] = "🌙 <b>%s</b> · %s\n🌙 %s: %s" % (_h(site), date, say("System off"), hm(max(offs))) if offs and not still else None
                r["vals"]["off"] = hm(max(offs)) if offs else ""
                r["client_subject"] = "system off %s" % (hm(max(offs)) if offs else "")
        bad = sum(len(c[2]) for c in cats)
        total = len(good) + bad
        lines = [head]
        if not total and not known and not maint:
            lines.append("No devices for this slot (pick a group in the slot).")
        elif bad:
            r["ok"] = False
            lines.append("⚠️ <b>%d / %d %s</b>" % (len(good), total, word))
            lines += self._slot_lines(cats)
        else:
            lines.append(("✅ %s%d / %d %s" % ("now " if again else "", len(good), total, word)) + (" · " + note if note else ""))
        if known and kind == "audio_off":
            lines += [n for n, _dt in known]
        elif known:
            lines.append("Known (acknowledged): " + ", ".join("%s %s" % (n, dt) for n, dt in known))
        if maint:
            lines.append("🔧 In maintenance: " + ", ".join(maint))
        r["text"] = "\n".join(lines)
        return r

    def client_send(self, cfg, subject, html_text, client=None, test=False, photos=None):
        """The client's simple message (times only) to the show's client: Telegram chats and / or email addresses.
        -> {"telegram": "ok" / why, "email": "ok" / why} for the channels the client has ({} when none is set)."""
        if client is None:
            with self.m.lock:
                client = dict(self.m.client)
        out = {}
        chats = [c.strip() for c in str(client.get("telegram") or "").split(",") if c.strip()]
        if chats:
            if not cfg.get("telegram_token"):
                out["telegram"] = "no Telegram bot set up (Telegram section above)"
            else:
                errs = []
                for chat in chats:
                    payload = {"chat_id": chat, "text": html_text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True}
                    try:
                        note = telegram_message(cfg["telegram_token"], chat, html_text, photos)
                        if note:
                            errs.append("%s: %s" % (chat, note))
                    except ValueError as exc:
                        errs.append("%s: %s" % (chat, exc))
                        if not test:
                            self._retry_later("client telegram", lambda first, pl=payload: telegram_call(self.cfg()["telegram_token"], "sendMessage", pl))
                out["telegram"] = "; ".join(errs) or "ok"
        if client.get("emails"):
            if not cfg.get("smtp_host"):
                out["email"] = "the email server (SMTP) isn't set up (Email section above)"
            else:
                subj = "%s: %s" % (client.get("title") or self.site(), subject)
                body = _plain(html_text) + "\n\n(Automatic message.)"
                try:
                    send_email(dict(cfg, email_to=client["emails"]), subj, body, [(n, d, "image/jpeg") for n, d in photos or []])
                    out["email"] = "ok"
                except ValueError as exc:
                    out["email"] = str(exc)
                    if not test:
                        self._retry_later("client email", lambda first, to=client["emails"], su=subj, b=body: send_email(dict(self.cfg(), email_to=to), su, b))
        if out and not test:
            self._client_result(out, html_text)
        return out

    @staticmethod
    def _client_hint(why):
        low = why.lower()
        if "not enough rights" in low or "have no rights" in low:
            return "The bot isn't allowed to post in the client's group: make it an admin there (Telegram: Group, Edit, Administrators)."
        if "upgraded to a supergroup" in low:
            return "The client group's chat ID changed. 🔔 Alerts, Show slots: press Find the client's chat, or type the new ID, then Save."
        if "chat not found" in low or "kicked" in low or "not a member" in low:
            return "The bot can't reach the client's chat: add it to the group again, then check the ID in 🔔 Alerts, Show slots."
        return "Check 🔔 Alerts, Show slots, then press Send a test to the client."

    def _client_result(self, out, html_text):
        """Our team hears when the client didn't get a message, because the client won't tell us (Osaka, 5 Nov 2026: 3 lost in silence).
        Once, then again every CLIENT_WARN_S while it keeps failing, and once when it works again. A lost picture alone doesn't count."""
        now, lines, back = time.time(), [], []
        for channel, why in out.items():
            if why == "ok" or "picture not sent" in why:
                if channel in self.client_failing:
                    del self.client_failing[channel]
                    back.append(channel.capitalize())
                continue
            if now - self.client_failing.get(channel, 0) >= CLIENT_WARN_S:
                self.client_failing[channel] = now
                lines.append("%s: %s\n👉 %s" % (channel.capitalize(), _h(why[:200]), self._client_hint(why)))
        if lines:
            lost = " ".join(_plain(html_text).split())[:160]
            self.notify("⚠️ <b>The client didn't get this message:</b>\n%s\n\n%s" % (_h(lost), "\n".join(lines)), "client message failed",
                        force=True, level="problem", only=("telegram", "ntfy", "email"))
        if back:
            self.notify("✅ Client messages are going through again (%s)." % ", ".join(back), "client messages ok", force=True, level="ok")

    def slot_photos(self, slot):
        """📷 One picture from each chosen camera (every camera when none is chosen), one camera after another so the
        computer never decodes two 4K pictures at once (Boss 21 Oct 2026: keep the Pi cool).
        -> [{"id", "name", "jpg" (bytes or None), "error"}]. The main stream's key frame, up to 1920 wide (photo_grab)."""
        want = set(slot.get("photo_cams") or [])
        with self.m.lock:
            devs = [dict(d) for d in self.m.devices if d.get("enabled", True) and (d.get("cam_mode") or "none") != "none"
                    and (not want or d["id"] in want)]
        out = [{"id": d["id"], "name": d["name"], "jpg": None, "error": ""} for d in devs[:6]]
        for i, d in enumerate(devs[:6]):
            try:
                ok, why, jpg = photo_grab(d, light=slot.get("photo_q") == "light")
                out[i]["jpg"], out[i]["error"] = (jpg, "") if ok else (None, why or "no picture")
            except Exception as exc:          # a camera problem must never stop the slot's message
                out[i]["error"] = str(exc)[:160]
        return out

    @staticmethod
    def _photo_files(shots, slot):
        stamp = datetime.now().strftime("%Y-%m-%d %H%M%S")
        return [("%s - %s - %s.jpg" % (re.sub(r"[^\w -]+", "", slot["label"])[:40] or "slot", re.sub(r"[^\w -]+", "", p["name"])[:40] or "camera", stamp), p["jpg"])
                for p in shots if p["jpg"]]

    def send_slot(self, slot, again=False, team=True, client=True):
        cfg = self.cfg()
        shots = self.slot_photos(slot) if slot.get("photo") and not again else []     # the picture first: the check is then as fresh
        r = self.slot_check(slot, cfg, again)
        files = self._photo_files(shots, slot)
        if shots:
            r["text"] += "".join("\n📷 No picture from %s: %s" % (_h(p["name"]), _h(p["error"])) for p in shots if not p["jpg"])
        elif slot.get("photo") and not again:
            r["text"] += "\n📷 No camera to take the picture (add a camera device, or pick one in the slot)."
        word = "reminder" if slot["kind"] == "reminder" else ("READY" if r["ok"] else "NOT READY") if slot["kind"] in SLOT_READY else ("OK" if r["ok"] else "NOT OK")
        level = "info" if slot["kind"] == "reminder" else "ok" if r["ok"] else "problem"
        res = self.notify(r["text"], "%s %s: %s" % (slot["time"], slot["label"], word), force=True, level=level,
                          photos=files if photo_for(slot, "team") else None, topic="show" if r["ok"] and not again else "alert") if team else {}
        cres = None
        if client and not again and slot.get("client") and r.get("client"):
            cres = self.client_send(cfg, r["client_subject"], r["client"], photos=files if photo_for(slot, "client") else None)
        note = "" if cres is None else " · client: " + (", ".join("%s %s" % (k, "sent" if v == "ok" else v) for k, v in cres.items())
                                                         or "no Telegram chat or email set")
        self.status.setdefault("slots", {})[slot["id"]] = "%s %s%s" % (datetime.now().strftime("%H:%M"), word, note)
        self.slot_day[slot["id"]] = {"d": datetime.now().date().isoformat(), "t": datetime.now().strftime("%H:%M"), "ok": bool(r["ok"]),
                                     "w": word, "again": bool(again)}
        return r, res, cres

    def today_slots(self):
        """Today's slots for the page's Today strip (every screen: names and times only, no addresses):
        [{id, time, label, kind, icon, done {t, ok, w} or None}] in time order."""
        now = datetime.now()
        with self.m.lock:
            slots = [dict(x) for x in self.m.slots]
            plans = json.loads(json.dumps(self.m.slot_plans))
        out = []
        for s in slots:
            if not self.slot_runs(s, now.date(), plans):
                continue
            run = self.slot_day.get(s["id"])
            out.append({"id": s["id"], "time": s["time"], "label": s.get("label") or SLOT_KINDS.get(s["kind"], ("",))[0], "kind": s["kind"],
                        "icon": SLOT_KINDS.get(s["kind"], ("", "•"))[1],
                        "done": {k: run[k] for k in ("t", "ok", "w")} if run and run["d"] == now.date().isoformat() else None})
        return sorted(out, key=lambda x: x["time"])

    def _slot_quietly(self, slot, key, again):
        try:
            r, _res, _c = self.send_slot(slot, again)
            mins = self.cfg().get("opencheck_recheck", 0)
            if not r["ok"] and not again and mins and slot["kind"] not in SLOT_NO_RECHECK:
                self.slot_rechecks[key] = (time.time() + mins * 60, slot)
        except Exception as exc:     # never let a slot stop the notifier
            safe_print("! show slot:", exc)

    def _slots_tick(self, cfg):
        """Every second from _timed: a slot is due at its time + its "check after" minutes (the day it belongs to counts,
        so 23:58 + 5 min still runs at 00:03); its re-check (once) when it wasn't OK."""
        if not cfg.get("enabled"):
            return
        with self.m.lock:
            slots = [dict(x) for x in self.m.slots if x.get("enabled")]
            plans = json.loads(json.dumps(self.m.slot_plans))
        now = datetime.now()
        cur = now.strftime("%Y-%m-%d %H:%M")
        for sl in slots:
            hh, mm = (int(x) for x in sl["time"].split(":"))
            for back in (0, 1):
                day = (now - timedelta(days=back)).date()
                if not self.slot_runs(sl, day, plans):          # its day plan runs that day (weekday / special date) and its own days
                    continue
                due = datetime(day.year, day.month, day.day, hh, mm) + timedelta(seconds=sl.get("delay_s", sl["delay"] * 60) if sl["kind"] in SLOT_DELAYED else 0)
                if sl.get("photo"):         # 📷 the message waits for the picture (Boss: "after 30 s take a snapshot, send it with the message")
                    due += timedelta(seconds=sl.get("photo_delay_s", 30))
                key = "%s slot %s %s" % (day, sl["id"], sl["time"])
                if due <= now < due + timedelta(seconds=90) and key not in self.done:     # to the second ("check after 30 s")
                    self.done.add(key)
                    threading.Thread(target=self._slot_quietly, args=(sl, key, False), daemon=True).start()
        for key, (when, sl) in list(self.slot_rechecks.items()):
            if time.time() >= when:
                self.slot_rechecks.pop(key, None)
                threading.Thread(target=self._slot_quietly, args=(sl, key, True), daemon=True).start()

    def _opencheck_quietly(self, recheck):
        try:
            self.send_opening_check(recheck)
        except Exception as exc:     # never let the check stop the notifier
            safe_print("! opening check:", exc)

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

    def send_report(self, t0, t1, force=False, chats=None, thread=0):
        """Summary + the full report file to Telegram and email (ntfy: the summary). Returns {channel: "ok" / error}."""
        hist = self.m.history
        if hist is None:
            raise ValueError("History isn't running.")
        cfg = self.cfg()
        if not force and not cfg.get("enabled"):
            return {}
        data = hist.report_data(t0, t1)
        name = re.sub(r"[^\w -]+", "", self.site()).strip()[:60] or "Show"
        stem = "Show report - %s - %s" % (name, datetime.fromtimestamp(t1).strftime("%Y-%m-%d %H%M"))
        try:                     # a PDF opens straight away on any phone (Boss); the HTML page only if no PDF could be made
            page, how = report_pdf(data)
            fname, ftype, opened = stem + ".pdf", "application/pdf", "The full report is attached as a PDF."
        except Exception as exc:
            safe_print("report PDF: %s" % exc)
            page, fname, ftype = report_html(data).encode("utf-8"), stem + ".html", "text/html"
            opened = "The full report is attached: open it in a browser, then print it or save it as PDF."
        text = "<b>%s</b>\n%s" % (_h(self.site()), self.report_summary(data))
        results = {}
        targets = chats if chats is not None else [c.strip() for c in (cfg.get("telegram_chats") or "").split(",") if c.strip()]
        if cfg.get("telegram_token") and targets:
            errs = []
            for chat in targets:
                try:
                    if chats is not None:       # /report: back where it was asked
                        telegram_document(cfg["telegram_token"], chat, fname, page, text[:1000], ftype, thread)
                    else:
                        self._to_topic(cfg, chat, "report", lambda th, warn, chat=chat: telegram_document(
                            cfg["telegram_token"], chat, fname, page, (warn + text)[:1000], ftype, th))
                except ValueError as exc:
                    errs.append("%s: %s" % (chat, exc))
                    self._retry_later("telegram", lambda first, chat=chat: self._to_topic(self.cfg(), chat, "report", lambda th, warn: telegram_document(
                        self.cfg()["telegram_token"], chat, fname, page, (warn + "(Sent late: the try at %s failed.)\n" % first + text)[:1000], ftype,
                        thread if chats is not None else th)))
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
                rbody = _plain(text) + "\n\n" + opened + "\n\n" + self.dashboard_line()
                send_email(cfg, rsubj, rbody, [(fname, page, ftype)])
                results["email"] = "ok"
            except ValueError as exc:
                results["email"] = str(exc)
                self._retry_later("email", lambda first: send_email(self.cfg(), rsubj, "(Sent late: the try at %s failed.)\n\n" % first + rbody,
                                                                    [(fname, page, ftype)]))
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
                if not self.startup_sent and now - self.started > STARTUP_MSG_S:
                    self.startup_sent = True
                    info = getattr(self.m, "restart_info", None)     # why it (re)started: update / restart / reboot / power trip...
                    head = restart_text(info) if info else "▶️ <b>Show Monitor started</b>"
                    if info and info["kind"] != "first":
                        with self.m.lock:
                            self.m.add_event("INFO", None, "Show Monitor started: " + _plain(head).replace("\n", " · "))
                    if cfg.get("enabled"):
                        self.notify(head + "\n\n" + self.status_text("Status"), "started: " + _plain(head.split("\n")[0]),
                                    topic="alert" if info and info["kind"] in ("power", "crash", "frozen", "rollback") else "report")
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
                    self.notify(self.status_text("Daily report"), "daily report", topic="report")
        if cfg.get("showreport_enabled") and cfg.get("enabled") and cfg.get("showreport_time") == hhmm:
            key = "%s %s showreport" % (day, hhmm)
            if key not in self.done:
                self.done.add(key)
                end = time.time()
                threading.Thread(target=self._send_report_quietly, args=(end - cfg.get("showreport_hours", 24) * 3600, end), daemon=True).start()
        self._slots_tick(cfg)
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
            self.notify("\n".join(lines), "schedule power %s %s" % ("on" if on else "off", what), level="schedule", topic="alert" if failed else "show")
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
                    if cid in [c.strip() for c in (self.cfg().get("telegram_chats") or "").split(",")]:
                        self.tg_learn((msg.get("new_chat_members") or []) + ([msg["from"]] if (msg.get("text") or "").startswith("/") and msg.get("from") else []))
                    if msg.get("new_chat_members"):
                        self._welcome(token, cid, msg["new_chat_members"])
                        continue
                    above = msg.get("reply_to_message") or {}
                    self._command(token, cid, (msg.get("text") or "").strip(), msg.get("message_thread_id") if msg.get("is_topic_message") else 0,
                                  (above.get("forum_topic_created") or {}).get("name") or "", msg.get("from"),
                                  # in a topic every message "replies" to the topic's first line: that's not a real reply to someone
                                  None if above.get("forum_topic_created") else above.get("from"))
                except ValueError as exc:
                    self.status["telegram_bot"] = str(exc)[:160]

    def welcome_text(self, cfg, chat, names):
        """What someone new in the team's group gets: how to use it and where to look (Boss, 5 Nov 2026).
        The Alerts window's own text replaces it; {name} {show} {dashboard} are filled in."""
        who, show, dash = _h(", ".join(names)), _h(self.site()), _h(self.dashboard_line())
        own = cfg.get("telegram_welcome")
        if own:
            return _h(own).replace("{name}", who).replace("{show}", show).replace("{dashboard}", dash)
        topics = (cfg.get("telegram_topics") or {}).get(str(chat)) or {}
        place = lambda kind: _h((topics.get(kind) or {}).get("name") or "General")
        where = ["Everything comes to this chat: problems, session messages and reports."] if not topics else [
            "🚨 <b>%s</b>: problems (offline, NOT READY). Keep its notifications on." % place("alert"),
            "🎬 <b>%s</b>: session start / end, READY, pictures." % place("show"),
            "📊 <b>%s</b>: show report PDF, restarts." % place("report")]
        return "\n".join(["👋 Welcome <b>%s</b> to <b>%s</b>!" % (who, show),
                          "Show Monitor posts here about the site. Nothing to install.", "", "<b>Where to look</b>"] + where + [
                          "", "<b>Ask the bot</b> (type it in any topic)", "/status - what's online, what's not", "/problems - only the problems",
                          "/check - ready or not, right now", "/report - the show report, last 24 h",
                          "/mute 60 - stops alerts for <b>everyone</b> for 60 min: maintenance only"] + (["", dash] if dash else []))

    def tg_owners(self, cfg, chat):
        """Who is Owner in this chat: the group's admins (Telegram's Administrators menu; Boss, 5 Nov 2026), plus the Owner
        picked in the Alerts window, if any. If Telegram can't be asked, the last answer stays."""
        chat = str(chat)
        owners = set()
        if chat.startswith(("-", "@")) and cfg.get("telegram_token"):
            at, known, _failed = self.tg_admins.get(chat, (0, set(), False))
            if time.time() - at >= TG_ADMIN_S:
                try:
                    users = [a.get("user") or {} for a in telegram_call(cfg["telegram_token"], "getChatAdministrators", {"chat_id": chat}) or []]
                    users = [u for u in users if u.get("id") and not u.get("is_bot")]
                    known = set(str(u["id"]) for u in users)
                    self.tg_admins[chat] = (time.time(), known, False)
                    self.tg_learn(users)
                except ValueError as exc:
                    self.status["telegram_bot"] = "admin list: %s" % str(exc)[:140]
                    self.tg_admins[chat] = (time.time(), known, True)
            owners |= self.tg_admins[chat][1]
        if cfg.get("telegram_owner"):
            owners.add(cfg["telegram_owner"])
        return owners

    def tg_role(self, cfg, uid, chat):
        """Owner / Tech / Read only (Boss, 5 Nov 2026). No admins and no Owner picked = roles are off, everyone in the team's chat is Tech.
        Someone Telegram doesn't name (posting anonymously) can read, but not change anything."""
        owners = self.tg_owners(cfg, chat)
        saved = ((self.cfg().get("telegram_people") or {}).get(str(uid)) or {}).get("role") or "tech"
        if not owners:      # Telegram couldn't say: keep the Read only people locked
            return saved if self.tg_admins.get(str(chat), (0, set(), False))[2] else "tech"
        if not uid:
            return "readonly"
        return "owner" if str(uid) in owners else saved

    @staticmethod
    def tg_name(person):
        return " ".join(x for x in (person.get("first_name"), person.get("last_name")) if x) or person.get("username") or str(person.get("id"))

    def tg_learn(self, people):
        """Telegram gives bots no member list: remember people when they join or use a command."""
        changed = False
        with self.m.lock:
            known = json.loads(json.dumps(self.m.alerts.get("telegram_people") or {}))
            for u in people:
                if not u or u.get("is_bot") or not u.get("id"):
                    continue
                uid, name = str(u["id"]), self.tg_name(u)[:60]
                row = known.get(uid)
                user = str(u.get("username") or "")[:40]
                if row is None or (not row.get("named") and row.get("name") != name):     # a name the Owner gave stays
                    known[uid] = dict(row or {"role": "tech"}, name=name, user=user)
                    changed = True
                elif row.get("user", "") != user:
                    row["user"] = user
                    changed = True
            if changed:
                if len(known) > 200:
                    for old in list(known)[:len(known) - 200]:
                        if old != self.m.alerts.get("telegram_owner"):
                            known.pop(old)
                self.m.alerts["telegram_people"] = known
        if changed:
            self.m.save()

    def tg_set_role(self, uid, role, by):
        with self.m.lock:
            known = json.loads(json.dumps(self.m.alerts.get("telegram_people") or {}))
            known[str(uid)]["role"] = role
            self.m.alerts["telegram_people"] = known
            self.m.add_event("INFO", None, "Telegram: %s is now %s (set by %s)" % (known[str(uid)]["name"], TG_ROLE_LABELS[role], by))
        self.m.save()

    @staticmethod
    def tg_find(cfg, text, exact=False):
        """Who is meant: @username (with or without the @), a whole name, or a part of one. -> [person's key, ...]"""
        q = str(text).strip().lstrip("@").lower()
        people = cfg.get("telegram_people") or {}
        if not q:
            return []
        hit = [i for i, r in people.items() if str(r.get("user") or "").lower() == q] or \
            [i for i, r in people.items() if str(r.get("name") or "").lower() == q]
        return hit or ([] if exact else [i for i, r in people.items() if q in str(r.get("name") or "").lower()])

    def _name_command(self, cfg, arg, sender, reply, say, chat):
        """/name Hong Hong Tan, or /name Hong Tan on a reply: the Owner gives someone the name everyone knows them by
        (Telegram gives bots no phone numbers)."""
        if not self.tg_owners(cfg, chat):
            return say("Roles are off: this chat has no admin. Make someone a group admin in Telegram.")
        if self.tg_role(cfg, (sender or {}).get("id"), chat) != "owner":
            return say("Only the Owner can set names.")
        how = "Reply to someone's message with: /name Eric Tan\nOr without a reply: /name Eric Eric Tan (their name now, then the new one)"
        words = re.sub(r"\s+", " ", arg).strip().split(" ") if arg.strip() else []
        if reply:
            if reply.get("is_bot") or not words:
                return say(how)
            self.tg_learn([reply])
            uid, new = str(reply.get("id")), " ".join(words)
        else:
            if not words:
                return say(how)
            found, new = [], ""
            for n in range(len(words) - 1, 0, -1):       # the longest start of the line that is someone's name
                found = self.tg_find(cfg, " ".join(words[:n]), exact=True)
                if found:
                    new = " ".join(words[n:])
                    break
            if not found and len(words) > 1:
                found, new = self.tg_find(cfg, words[0]), " ".join(words[1:])
            if not new:
                one = self.tg_find(cfg, words[0])
                return say("What should %s be called? Type: /name %s New Name" % (_h(cfg["telegram_people"][one[0]]["name"]), _h(words[0])) if len(one) == 1 else how)
            if len(found) != 1:
                return say(self._not_one(cfg, found))
            uid = found[0]
        new = new[:60]
        with self.m.lock:
            known = json.loads(json.dumps(self.m.alerts.get("telegram_people") or {}))
            old = known[uid].get("name")
            known[uid].update(name=new, named=True)
            self.m.alerts["telegram_people"] = known
            self.m.add_event("INFO", None, "Telegram: %s is now called %s" % (old, new))
        self.m.save()
        say("✅ <b>%s</b> is now called <b>%s</b>." % (_h(old), _h(new)))

    @staticmethod
    def _not_one(cfg, found):
        people = cfg.get("telegram_people") or {}
        if found:
            return "That could be: %s. Use more of the name." % _h(", ".join(str(people[i].get("name")) for i in found))
        return "Found 0 people called that. Steph knows: %s. Someone new must type a command first (/whoami)." % (
            _h(", ".join(sorted(str(r.get("name")) for r in people.values()))) or "nobody yet")

    def _role_command(self, cfg, arg, sender, reply, say, chat):
        """/role tech Hong, /role readonly @Hong_Hong11, /role Hong tech, or /role tech on a reply. The Owner only."""
        if not self.tg_owners(cfg, chat):
            return say("Roles are off: this chat has no admin. Make someone a group admin in Telegram.")
        if self.tg_role(cfg, (sender or {}).get("id"), chat) != "owner":
            return say("Only the Owner can set roles.")
        words = arg.split()
        how = ("Type: /role readonly Hong or /role tech Hong\nOr reply to someone's message with /role readonly or /role tech\n"
               "tech = can post, /mute, /topic. readonly = can read and ask, not /mute or /topic.\n/roles lists everyone.")
        if words and words[0].lower() == "name":
            return say("To change a name: /name %s New Name" % _h(" ".join(words[1:]) or "Hong"))
        role = TG_ROLE_WORDS.get(words[0].lower()) if words else None
        name = " ".join(words[1:])
        if not role and len(words) > 1 and TG_ROLE_WORDS.get(words[-1].lower()):      # /role Hong tech
            role, name = TG_ROLE_WORDS[words[-1].lower()], " ".join(words[:-1])
        if not role:
            one = self.tg_find(cfg, arg) if arg.strip() else []
            if len(one) == 1:
                return say("Which role for %s? Type: /role readonly %s or /role tech %s" % (_h(cfg["telegram_people"][one[0]]["name"]), _h(arg.strip()), _h(arg.strip())))
            return say(how)
        if name:
            found = self.tg_find(cfg, name)
            if len(found) != 1:
                return say(self._not_one(cfg, found))
            uid = found[0]
        elif reply:
            if reply.get("is_bot"):
                return say("That's a bot: it has no role.")
            self.tg_learn([reply])
            uid = str(reply.get("id"))
        else:
            return say("Who? Reply to their message with /role %s, or add their name: /role %s Hong" % (words[0].lower(), words[0].lower()))
        if uid in self.tg_owners(cfg, chat):
            return say("That's the Owner: group admins are Owners. Change it in Telegram's Administrators menu.")
        self.tg_set_role(uid, role, self.tg_name(sender))
        who = (self.cfg().get("telegram_people") or {}).get(uid, {}).get("name", uid)
        say("✅ <b>%s</b> is now <b>%s</b>." % (_h(who), TG_ROLE_LABELS[role]))

    def _roles_text(self, cfg, chat):
        owners = self.tg_owners(cfg, chat)
        if not owners:
            return "Roles are off: everyone here can use every command. Make someone a group admin in Telegram."
        people = self.cfg().get("telegram_people") or {}
        order = {"owner": 0, "tech": 1, "readonly": 2}
        rows = sorted((("owner" if i in owners else r.get("role") or "tech", r.get("name") or i) for i, r in people.items()), key=lambda x: (order[x[0]], x[1].lower()))
        rows = [("owner", "number " + o) for o in sorted(owners) if o not in people] + rows
        return "\n".join(["<b>Roles</b>"] + ["%s: %s" % (TG_ROLE_LABELS[r], _h(n)) for r, n in rows] + [
            "", "Steph only knows people who joined or used a command since this started. Anyone else counts as Tech until set."])

    def _welcome(self, token, cid, joined):
        cfg = self.cfg()
        if not cfg.get("telegram_welcome_on") or cid not in [c.strip() for c in (cfg.get("telegram_chats") or "").split(",")]:
            return          # only our team's chats: the client's chat just gets the show times
        names = [" ".join(x for x in (u.get("first_name"), u.get("last_name")) if x) or u.get("username") or "there" for u in joined if not u.get("is_bot")]
        if names:
            telegram_call(token, "sendMessage", telegram_text(cid, self.welcome_text(cfg, cid, names)))

    def _command(self, token, cid, text, thread=0, topic_name="", sender=None, reply=None):
        if not text.startswith("/"):
            return
        cmd, _, arg = text.partition(" ")
        cmd = cmd.split("@")[0].lower()
        allowed = cid in [c.strip() for c in self.cfg().get("telegram_chats", "").split(",")]
        say = lambda t: telegram_call(token, "sendMessage", telegram_text(cid, t, thread))     # answers in the topic it was asked in
        if not allowed:
            with self.m.lock:
                cl = dict(self.m.client)
            if cid in [c.strip() for c in str(cl.get("telegram") or "").split(",")]:     # the client's chat: show times only, no commands
                say("👋 This chat gets the show times from <b>%s</b> (show start, show end). Nothing else is needed here." % _h(cl.get("title") or self.site()))
                return
            say("👋 This is the Show Monitor bot for <b>%s</b>.\nThis chat isn't on the alert list yet. Chat ID: <code>%s</code>\n"
                "Add it in Show Monitor → 🔔 Alerts, or press <b>Find my chat</b> there." % (_h(self.site()), cid))
            return
        cfg = self.cfg()
        sender_id = None if not sender or sender.get("is_bot") else sender.get("id")
        role = self.tg_role(cfg, sender_id, cid)
        cfg = self.cfg()
        if role == "readonly" and (cmd in TG_LOCKED or (cmd == "/topic" and arg.strip())):
            people = cfg.get("telegram_people") or {}
            owner = next((people[o]["name"] for o in sorted(self.tg_owners(cfg, cid)) if o in people), "the Owner")
            say("🔒 %s is for Tech and the Owner. %s: ask %s." % (
                cmd, "You're posting anonymously, so Steph can't tell who you are" if not sender_id else "Your role is Read only", _h(owner)))
            return
        if cmd == "/whoami":
            name = ((self.cfg().get("telegram_people") or {}).get(str(sender_id)) or {}).get("name") or (self.tg_name(sender) if sender_id else "Anonymous")
            tag = " (@%s)" % sender["username"] if sender_id and sender.get("username") else ""
            say("<b>%s</b>%s\nRole: <b>%s</b>" % (_h(name), _h(tag), TG_ROLE_LABELS[role]))
        elif cmd == "/roles":
            if arg.strip() and role == "owner":
                say("Did you mean: /role %s ?" % _h(arg.strip()))
            else:
                say(self._roles_text(cfg, cid))
        elif cmd == "/role":
            self._role_command(cfg, arg, sender if sender_id else None, reply, say, cid)
        elif cmd == "/name":
            self._name_command(cfg, arg, sender if sender_id else None, reply, say, cid)
        elif cmd in ("/status", "/start"):
            say(self.status_text())
        elif cmd == "/check":
            say(self.opening_check()["text"])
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
            res = self.send_report(time.time() - hours * 3600, time.time(), force=True, chats=[cid], thread=thread)
            if res.get("telegram") != "ok":
                say("Couldn't send the report: %s" % _h(res.get("telegram") or "no Telegram bot set"))
        elif cmd == "/topic":
            kind = TG_TOPIC_WORDS.get(arg.strip().lower())
            if kind:
                here = topic_name or ("topic %s" % thread if thread else "the main chat")
                self.set_topic(cid, kind, thread, here)
                say("✅ <b>%s</b> messages now come to %s." % (TG_TOPIC_LABELS[kind], _h(here)))
            else:
                now = self.cfg().get("telegram_topics", {}).get(cid) or {}
                say("Type this in the topic where the messages should go:\n/topic alerts - offline, hot, NOT READY\n/topic show - session messages, READY, pictures\n"
                    "/topic reports - show report, restarts\n\nNow:\n" + "\n".join(
                        "%s: %s" % (TG_TOPIC_LABELS[k], _h((now.get(k) or {}).get("name") or "the main chat")) for k in TG_TOPIC_LABELS))
        else:
            say("Commands:\n/status - what's online, what's not\n/problems - only the problems\n/check - the opening check now (ready or not)\n/report - the show report (file) for the last 24 h, /report 6 = last 6 h\n"
                "/topic - which topic gets which messages\n/mute 60 - no alerts for 60 minutes (maintenance)\n/unmute - alerts back on\n"
                "/whoami - your role\n/roles - everyone's role")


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
    plans = FloorPlans(monitor)
    mix_tokens = {}         # Mixer window: token -> (address, until): the PIN once per window, not on every fader move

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

        def needs_pin(self, path, data):
            """The actions that change the show (power, input, picture mute on, buttons, matrix routing): the PIN when it's asked."""
            if path == "/api/devices/bulk-power":
                return True
            action = path.split("/")[4]
            if action in ("power", "input", "button"):
                return True
            if action == "avmute":
                return bool(data.get("on"))
            if action == "matrix":
                return data.get("action") in ("route", "recall")
            if action == "mixer":         # the PIN once per Mixer window: then a token for its fader moves (scenes: see control())
                return data.get("action") == "set" and not self.mix_token_ok(data.get("token")) and self.mixer_open(path)
            return False

        def mixer_open(self, path):
            """False when the desk is look-only: then control() answers that instead of asking for the PIN."""
            with monitor.lock:
                dev = monitor._find(path.split("/")[3])
                dev = dict(dev) if dev else None
            return bool(dev) and (dev.get("audio_src") or "none") == "x32" and audio.mixer_allowed(dev)

        def mix_token_ok(self, token):
            now = time.time()
            for t, (ip, until) in list(mix_tokens.items()):
                if until < now:
                    del mix_tokens[t]
            got = mix_tokens.get(str(token or ""))
            if got and got[0] == self.client_address[0]:
                mix_tokens[str(token)] = (got[0], now + 600)     # 10 minutes after the last move
                return True
            return False

        def pin_refused(self, data):
            """True (and a 403 sent) when the PIN is asked and missing / wrong."""
            why = monitor.action_pin(data.get("pin"), self.client_address[0])
            if why:
                self.send_json(403, {"error": why, "need_pin": True})
                return True
            return False

        def control(self, path):
            data = self.read_json()
            if self.needs_pin(path, data) and self.pin_refused(data):
                return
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
                elif action == "mixer":
                    with monitor.lock:
                        dev = monitor._find(dev_id)
                        dev = dict(dev) if dev else None
                    if dev is None:
                        raise KeyError(dev_id)
                    if (dev.get("audio_src") or "none") == "x32" and not audio.mixer_allowed(dev):
                        self.send_json(403, {"error": MIXER_LOOK_ONLY, "look_only": True})
                        return
                    if data.get("action") == "scene":          # a whole scene: the PIN whenever one is set
                        why = monitor.action_pin(data.get("pin"), self.client_address[0], unlock=True)
                        if why:
                            self.send_json(403, {"error": why, "need_pin": True})
                            return
                    ip = self.client_address[0]
                    try:
                        ok, msg = audio.mixer_command(dev, data, "this computer" if self.client_is_local() else ip)
                    except ValidationError as exc:
                        self.send_json(400, {"error": str(exc)})
                        return
                    out = {"ok": ok, "message": msg}
                    if ok and data.get("action") == "set":
                        tok = data.get("token") if self.mix_token_ok(data.get("token")) else os.urandom(16).hex()
                        mix_tokens[tok] = (ip, time.time() + 600)
                        out["token"] = tok
                    self.send_json(200, out)
                    return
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
                                 "pin_actions_on": bool(monitor.phone.get("pin_actions", True)),
                                 "pin_actions": bool(monitor.phone["pin_hash"] and monitor.phone.get("pin_actions", True)),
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
                snap["pdf_maker"] = os.path.basename(pdf_browser()) or "built-in"   # what makes the report PDF here
                with monitor.lock:
                    al = dict(monitor.alerts)
                    snap["schedule"] = [dict(e) for e in monitor.schedule]
                for key in ALERT_SECRETS:
                    al["has_" + key] = bool(al.pop(key, ""))
                al["muted"] = al.get("mute_until", 0) > time.time()
                al["status"] = dict(notifier.status)
                snap["alerts"] = al if self.can_edit() else {"enabled": al["enabled"], "muted": al["muted"], "mute_until": al["mute_until"]}
                if self.can_edit():      # the show slots + the client's addresses: only for screens that may change them
                    with monitor.lock:
                        snap["slots"] = [dict(x) for x in monitor.slots]
                        snap["client"] = dict(monitor.client)
                        snap["slot_plans"] = json.loads(json.dumps(monitor.slot_plans))
                    today = datetime.now().date()
                    pid = notifier.plan_for(today, snap["slot_plans"])
                    snap["slot_today"] = {"date": today.isoformat(), "plan": pid,
                                          "name": next((x["name"] for x in snap["slot_plans"]["plans"] if x["id"] == pid), "")}
                try:
                    snap["today"] = notifier.today_slots()
                except Exception:
                    snap["today"] = []
                offset = -(time.altzone if time.localtime().tm_isdst > 0 else time.timezone)
                snap["clock"] = {"time": datetime.now().strftime("%H:%M"), "day": datetime.now().weekday(),
                                 "tz": time.strftime("%Z"), "utc_offset_min": offset // 60}
                if local:      # where updates come from is set on the show laptop only
                    with monitor.lock:
                        upd = dict(monitor.updates)
                    snap["update"] = {"auto": upd["auto"], "repo": upd["repo"], "built_in": UPDATE_REPO, "has_token": bool(upd["token"]),
                                      "status": UPDATE_STATUS["text"], "at": UPDATE_STATUS["at"], "exe": FROZEN}
                snap["show"] = {"file": monitor.current_show}
                snap["admin"] = {"set": bool(monitor.admin["hash"]), "mode": run_mode()}
                if local:
                    snap["app"] = bool(os.environ.get("SHOWMON_LAUNCHER"))     # the Windows app (its window, its tray)
                snap["floorplans"] = plans.token()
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
            if path == "/api/floorplans":     # the open show's floor plans (any screen may look, like the cards)
                self.send_json(200, dict(plans.get(), can_edit=self.can_edit()))
                return
            if path.startswith("/api/floorplans/img/"):
                got = plans.image(path.rsplit("/", 1)[-1])
                if got is None:
                    self.send_json(404, {"error": "No such floor plan picture."})
                else:          # named by its content, so it never changes
                    self.send_body(200, got[0], got[1], {"Cache-Control": "max-age=31536000, immutable"})
                return
            if path in ("/api/history", "/report", "/report.pdf"):   # graphs and the post-show report (viewing is fine from any screen)
                q = dict(parse_qsl(urlparse(self.path).query))
                hist = monitor.history
                if hist is None:
                    self.send_json(503, {"error": "History isn't running."})
                    return
                try:
                    if path == "/report":
                        t0, t1 = hist._range(q)
                        self.send_body(200, report_html(hist.report_data(t0, t1, q.get("all") != "1")), "text/html; charset=utf-8")
                    elif path == "/report.pdf":
                        t0, t1 = hist._range(q)
                        pdf, how = report_pdf(hist.report_data(t0, t1, q.get("all") != "1"))
                        name = re.sub(r"[^\w -]+", "", monitor.show_name or "Show").strip()[:60] or "Show"
                        self.send_body(200, pdf, "application/pdf", {
                            "Content-Disposition": 'attachment; filename="Show report - %s - %s.pdf"' % (name, datetime.fromtimestamp(t1).strftime("%Y-%m-%d %H%M")),
                            "X-Made-By": how.split(" ")[0]})
                    elif q.get("id"):
                        self.send_json(200, hist.device(q["id"], q))
                    else:
                        self.send_json(200, hist.overview(q))
                except ValidationError as exc:
                    if path in ("/report", "/report.pdf"):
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
            m = re.match(r"^/api/mixer/([^/]+)$", path)
            if m:   # the virtual mixer: every strip's name, level, fader and mute (viewing is fine from any screen)
                with monitor.lock:
                    dev = monitor._find(m.group(1))
                    dev = dict(dev) if dev else None
                if not dev:
                    self.send_json(404, {"error": "Device not found"})
                    return
                try:
                    out = audio.mixer_detail(dev)
                except ValidationError as exc:
                    self.send_json(404, {"error": str(exc)})
                    return
                out["can_control"] = self.can_control()
                out["pin"] = bool(monitor.action_pin("", self.client_address[0]))
                self.send_json(200, out)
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
                                             "devices": len(monitor.devices), "shows": monitor.list_shows(),
                                             "connections": [dict(c) for c in monitor.connections]})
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
                # Restart / update from the page (any screen: the restart passkey is the lock, not the phone PIN)
                if path == "/api/admin/check":
                    self.send_json(200, update_available(options.config))
                    return
                if path == "/api/admin/restart":
                    data = self.read_json()
                    why = monitor._admin_try(data.get("key"), self.client_address[0])
                    if why:
                        self.send_json(403, {"error": why, "need_key": True})
                        return
                    upd = bool(data.get("update"))
                    if upd:
                        u = update_available(options.config)
                        if u["error"] or not u["newer"]:
                            self.send_json(400, {"error": "Nothing to update: " + (u["error"] or "v%s is the newest" % APP_VERSION) + "."})
                            return
                        open(os.path.join(BASE_DIR, ".update-now"), "w").close()
                    monitor.add_event("INFO", None, "restart from the dashboard (%s)%s" % (self.client_address[0], " to update to v%s" % u["latest"] if upd else ""))
                    self.server.quit_how = "restarted from the dashboard" + (" to update" if upd else "")
                    self.server.restart = True
                    self.send_json(200, {"ok": True, "mode": run_mode(), "update": upd})
                    threading.Timer(0.5, self.server.shutdown).start()
                    return
                if path == "/api/admin/key":
                    if self.forbid_if_readonly():
                        return
                    data = self.read_json()
                    monitor.set_admin_key(data.get("key"), data.get("current"), self.client_address[0])
                    self.send_json(200, {"ok": True})
                    return
                # the Windows .exe's tray icon: Quit = stop properly (it started us with a one-time token; nobody else knows it)
                if path == "/api/quit":
                    token = os.environ.get("SHOWMON_QUIT_TOKEN", "")
                    if not (token and self.client_is_local() and hmac.compare_digest(self.headers.get("X-Quit-Token", ""), token)):
                        self.send_json(403, {"error": "Not allowed."})
                        return
                    self.server.quit_how = "closed from the tray icon"
                    self.send_json(200, {"ok": True})
                    threading.Thread(target=self.server.shutdown, daemon=True).start()
                    return
                # Acknowledging silences the alarm for everyone, so it needs control (laptop or a PIN phone):
                # people who only look can't quiet the show laptop
                if path == "/api/ack":
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    monitor.ack(data.get("id"))
                    self.send_json(200, {"ok": True})
                    return
                if path == "/api/check-now":       # Refresh: check every device now (a round already running brings old results: wait for the next one)
                    want = monitor.round_count + (2 if monitor.round_busy else 1)
                    monitor.wake.set()
                    self.send_json(200, {"ok": True, "want": want})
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
                                                         path.split("/")[4] in ("power", "input", "avmute", "button", "ptz", "matrix", "mixer")):
                    if self.forbid_if_cannot_control():
                        return
                    self.control(path)
                    return
                if path == "/api/pin/check":           # the page checks the PIN once before switching several projectors' inputs
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    why = monitor.action_pin(data.get("pin"), self.client_address[0], unlock=bool(data.get("unlock")))
                    self.send_json(403 if why else 200, {"error": why, "need_pin": True} if why else {"ok": True})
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
                        new_alerts = clean_alerts(data, monitor.alerts)
                        check_client_team_overlap(monitor.client, new_alerts)
                        if new_alerts.get("telegram_owner") != monitor.alerts.get("telegram_owner"):
                            who = new_alerts.get("telegram_owner")
                            monitor.add_event("INFO", None, "Telegram: Owner is now %s (from %s)" % (
                                (new_alerts.get("telegram_people") or {}).get(who, {}).get("name") or who if who else "nobody, roles off", self.client_address[0]))
                        monitor.alerts = new_alerts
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
                    elif channel == "welcome":
                        cfg = notifier.cfg()
                        chats = [c.strip() for c in (cfg.get("telegram_chats") or "").split(",") if c.strip()]
                        if not (cfg.get("telegram_token") and chats):
                            self.send_json(200, {"ok": False, "message": "Set the bot token and the chat first."})
                            return
                        try:
                            for chat in chats:
                                telegram_call(cfg["telegram_token"], "sendMessage", telegram_text(chat, notifier.welcome_text(cfg, chat, ["New Person"])))
                            self.send_json(200, {"ok": True, "message": "Sent to the group"})
                        except ValueError as exc:
                            self.send_json(200, {"ok": False, "message": "Telegram: %s" % exc})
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
                    if self.pin_refused(data):
                        return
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
                elif path == "/api/connections":      # the start screen: other Show Monitors (e.g. the Osaka Pi) to watch from here
                    data = self.read_json()
                    action = str(data.get("action") or "")
                    url = normalize_link(data.get("url"))
                    if action == "test":
                        self.send_json(200, dict(probe_link(url), url=url))
                        return
                    with monitor.lock:
                        conns = [c for c in monitor.connections if c["url"] != url]
                        old = next((c for c in monitor.connections if c["url"] == url), None)
                    if action == "delete":
                        with monitor.lock:
                            monitor.connections = conns
                        monitor.save()
                        self.send_json(200, {"ok": True})
                        return
                    if action not in ("save", "open"):
                        self.send_json(404, {"error": "Not found"})
                        return
                    if action == "open" and not self.client_is_local():
                        self.send_json(403, {"error": "Connections open on the show laptop itself."})
                        return
                    name = str(data.get("name") or (old or {}).get("name") or "").strip()[:60] or urlparse(url).hostname
                    with monitor.lock:
                        monitor.connections = clean_connections([{"name": name, "url": url, "last": now_ts()}] + conns)
                    monitor.save()
                    how = "saved"
                    if action == "open":
                        how = "browser"
                        if os.environ.get("SHOWMON_LAUNCHER"):      # the Windows app: its tray opens it in a window of its own
                            try:
                                with open(os.path.join(BASE_DIR, ".open"), "w", encoding="utf-8") as fh:
                                    json.dump({"url": url, "name": name, "t": now_ts()}, fh)
                                how = "window"
                            except OSError:
                                pass
                    self.send_json(200, {"ok": True, "url": url, "name": name, "how": how})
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
                elif path == "/api/floorplans":
                    data = self.read_json()
                    ok, st = plans.save(data.get("list"), data.get("rev"))
                    if ok:
                        self.send_json(200, dict(st, ok=True))
                    else:
                        self.send_json(409, dict(st, error="Another screen changed the floor plans at the same time."))
                elif path == "/api/floorplans/image":      # the picture itself as the body (PNG / JPEG)
                    length = int(self.headers.get("Content-Length") or 0)
                    if length <= 0 or length > FloorPlans.MAX_IMG:
                        raise ValidationError("The floor plan picture must be under 16 MB.")
                    self.send_json(200, {"ok": True, "img": plans.add_image(self.rfile.read(length))})
                elif path == "/api/slots":             # Alerts → Show slots + the client's messages
                    data = self.read_json()
                    slots, client = clean_slots(data.get("slots") or []), clean_client(data.get("client") or {})
                    with monitor.lock:
                        splans = clean_slot_plans(data["plans"]) if isinstance(data.get("plans"), dict) else json.loads(json.dumps(monitor.slot_plans))
                        fit_slots_to_plans(slots, splans)
                        check_client_team_overlap(client, monitor.alerts)
                        monitor.slots, monitor.client, monitor.slot_plans = slots, client, splans
                    monitor.save()
                    self.send_json(200, {"ok": True, "slots": slots, "client": client, "plans": splans})
                elif path == "/api/slots/client-test":   # Alerts → Send a test to the client (the addresses typed in the window)
                    data = self.read_json()
                    with monitor.lock:
                        cl = clean_client(data["client"]) if isinstance(data.get("client"), dict) else dict(monitor.client)
                        check_client_team_overlap(cl, monitor.alerts)
                    text = "✅ <b>%s</b>\nTest message: the show times (projectors on, show start, show end) will arrive here." % _h(cl.get("title") or monitor.show_name)
                    res = notifier.client_send(notifier.cfg(), "test message", text, client=cl, test=True)
                    self.send_json(200, {"ok": bool(res) and all(v == "ok" for v in res.values()), "results": res})
                elif path == "/api/slots/try":         # one slot as it would go out now: our message + the client's (nothing sent unless send)
                    data = self.read_json()
                    sl = clean_slots([data.get("slot") or {}])[0]
                    cfg = notifier.cfg()
                    if "all_on" in data:
                        cfg["opencheck_all_on"] = bool(data["all_on"])
                    shots = notifier.slot_photos(sl) if sl.get("photo") else []
                    r = notifier.slot_check(sl, cfg, client_title=str(data["client_title"])[:80] if "client_title" in data else None)
                    files = notifier._photo_files(shots, sl)
                    if sl.get("photo"):
                        r["text"] += "".join("\n📷 No picture from %s: %s" % (_h(p["name"]), _h(p["error"])) for p in shots if not p["jpg"]) if shots else \
                            "\n📷 No camera to take the picture (add a camera device, or pick one in the slot)."
                    r["photos"] = [{"name": p["name"], "error": p["error"], "jpg": base64.b64encode(p["jpg"]).decode() if p["jpg"] else ""} for p in shots]
                    if data.get("send") == "team":
                        r["results"] = notifier.notify(r["text"], "%s %s (test)" % (sl["time"], sl["label"]), force=True,
                                                       level="ok" if r["ok"] else "problem", photos=files if photo_for(sl, "team") else None,
                                                       topic="show" if r["ok"] else "alert")
                    elif data.get("send") == "client":     # Boss 20 Oct 2026: see the client's real message in the client's chat / inbox
                        if not (sl.get("client") and r.get("client")):
                            raise ValidationError("Nothing to send to the client for this slot right now.")
                        with monitor.lock:
                            cl = clean_client(data["client"]) if isinstance(data.get("client"), dict) else dict(monitor.client)
                            check_client_team_overlap(cl, monitor.alerts)
                        r["results"] = notifier.client_send(cfg, r["client_subject"] + " (test)", r["client"], client=cl, test=True,
                                                            photos=files if photo_for(sl, "client") else None)
                    self.send_json(200, dict(r, slot=sl))
                elif path == "/api/opencheck":         # Alerts → Opening check: preview, or send it now
                    if self.read_json().get("send"):
                        r, res = notifier.send_opening_check()
                        self.send_json(200, dict(r, ok=bool(res) and all(v == "ok" for v in res.values()), results=res))
                    else:
                        self.send_json(200, dict(notifier.opening_check(), ok=True))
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


RESTART_EXIT = 75         # "start me again": the Pi's service (Restart=always) and the Windows app's tray restart Show Monitor on it


def run_mode():
    """Who starts Show Monitor again after a restart from the page: the Pi's service, the Windows app, or itself."""
    return "service" if os.environ.get("INVOCATION_ID") else "app" if os.environ.get("SHOWMON_SUPERVISED") else "self"


def restart_self():
    """Start again (after the server has stopped and noted it in .alive): an update, if asked for, happens on that start."""
    if run_mode() != "self":
        os._exit(RESTART_EXIT)
    env = {k: v for k, v in os.environ.items() if k not in ("SHOWMON_NO_UPDATE", "SHOWMON_UPDATED_FROM", "SHOWMON_ROLLED_BACK")}
    args = [sys.executable, os.path.abspath(__file__)] + sys.argv[1:] + ([] if "--no-browser" in sys.argv else ["--no-browser"])
    sys.stdout.flush()
    if not IS_WINDOWS:
        os.execve(sys.executable, args, env)
    subprocess.Popen(args, env=env)            # same console window; this one ends
    os._exit(0)


_UPDATE_CHECK = {"t": 0.0, "r": None}


def update_available(config_path):
    """Is there a newer version where this copy updates from? (cached 60 s) -> {current, latest, newer, error}."""
    if _UPDATE_CHECK["r"] and time.time() - _UPDATE_CHECK["t"] < 60:
        return _UPDATE_CHECK["r"]
    r = {"current": APP_VERSION, "latest": "", "newer": False, "error": ""}
    if os.path.exists(os.path.join(BASE_DIR, "make_release.py")):
        r["error"] = "this is the working copy (development folder): it never updates itself"
    else:
        cfg = _update_config(config_path)
        if FROZEN:
            r["error"] = "the old one-file .exe doesn't update itself"
        elif not cfg["repo"]:
            r["error"] = "no update source is set (Settings > Updates)"
        else:
            try:
                _src, info = latest_release(update_sources(cfg["repo"]), cfg["token"])
                r["latest"] = str(info.get("version") or "")
                r["newer"] = version_tuple(r["latest"]) > version_tuple(APP_VERSION)
                if r["newer"] and r["latest"] in _skipped():
                    r["error"] = "v%s didn't start here last time: it won't be tried again" % r["latest"]
                    r["newer"] = False
            except (ValueError, ValidationError) as exc:
                r["error"] = str(exc)
    _UPDATE_CHECK.update(t=time.time(), r=r)
    return r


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
    forced = os.path.exists(os.path.join(BASE_DIR, ".update-now"))     # "Update now" from the page (needs the restart passkey)
    if forced:
        try:
            os.remove(os.path.join(BASE_DIR, ".update-now"))
        except OSError:
            pass
    if not cfg["auto"] and not forced:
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


CONSOLE_HANDLER = [None]     # kept alive: Windows calls it when the window closes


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
    restart_reason(monitor, updated_from, rolled_back)      # why this start: the last run's "still alive" note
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
    alive_writer(monitor)                 # only now: the port is ours (a second copy that can't start must not touch the note)
    stopping = {"how": "stopped by hand (Ctrl+C)"}

    def on_signal(signum, _frame):        # a proper stop: service restart (systemd), computer shutting down, Ctrl+Break
        stopping["how"] = "service restart or shutdown" if signum == getattr(signal, "SIGTERM", None) else "stopped by hand"
        raise SystemExit(0)
    for name in ("SIGTERM", "SIGBREAK"):
        if hasattr(signal, name):
            try:
                signal.signal(getattr(signal, name), on_signal)
            except (ValueError, OSError):
                pass
    if IS_WINDOWS:                        # closing the window / logging off / shutting down: note it before Windows ends us
        try:
            def on_console(event):
                if event in (2, 5, 6):
                    write_alive(monitor, {2: "window closed", 5: "Windows logging off", 6: "Windows shutting down"}[event])
                return False
            CONSOLE_HANDLER[0] = ctypes.WINFUNCTYPE(ctypes.c_int, ctypes.c_uint)(on_console)
            ctypes.windll.kernel32.SetConsoleCtrlHandler(CONSOLE_HANDLER[0], True)
        except Exception:
            pass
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
        write_alive(monitor, getattr(server, "quit_how", None) or stopping["how"])    # stopped properly (next start: "restarted", not "power trip")
        monitor.stop_flag.set()
        monitor.wake.set()
        server.server_close()
        print("Stopped.")
        if getattr(server, "restart", False):          # restart / update from the page
            print("Starting again...", flush=True)
            restart_self()


if __name__ == "__main__":
    main()
