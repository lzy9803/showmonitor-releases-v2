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
APP_VERSION = "2.1.4"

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
    "fpKYvvHPFkfivlv2HITNCQjLgdq/2D8iwV+mV25cWurp684fVJF7reEM45r/RqxdVLB0W2R0Em+2Xm/v7iPQ8X70audo57CTaSWd"
    "YHfn25Noa9je+XZ3ayfaOTzcP8z1UX2U3nL9tD/eg3Dqaof7r492955HWy82957v+DPv+AnpOzUkctXudY42n77ckVnqvNx/k9li"
    "omBspx/Hcq3iw/1nz7gjGX9hc+v38rl5lKlhONLt521UYX6L96g3+xA7ao2Qm9XpUO8o+Ur+zH3kNtLB4f7zw81XUedo/+BgZ9tt"
    "E/3MWi9hnOeIMoVlSFjRztbhzo6/b+bZOQlQxIBLpuuCimSTePXkzLyoU2VkqcKECWXP2Ivd53ubL6VPWy92tn4fPdvcfYlOkt2p"
    "e8vir0fKjehKGO4xJSoHm6873h7RUoBzTnpeoc7B5mF2TSXTllfm1ebuHg7Y5t5WtiTmZIiwL5nFLxyoXIhuUwiZagjNsn+rk5/e"
    "e6badIKxjfe2n/6B49/bOXqzf/j7CDdjbvtzk7JM52j35ctof88WznSb3jzeridz91ab/9pVgcZ2jzo7L5/ZzZ8f+oT8oT+XR5uH"
    "PJ6At+ZJ+SAoa0As9TmmRGh67c3m4SuefLARBMG8RtD0yRbqTtlDoCliZEVIuyM7Cd/UUlZHLmqFO8JePU6EoUiBa+YZBd9P3lWC"
    "e1cjO9W2NcIbxnElGSVNXAGBbYrqR+9gYlFgqEEM+K1IIpMC5wTv6Iumpmt1rpoJhBfi0VUf2TJ9k0rRktc1+0gaz/ROhkNJs3+y"
    "JV4qTl8iYt9ETOnqvxJL3PrV1to6GSbXXfF5lHSepgmBXeMNpAKxKyCLJOwKBkhvyli05+jsFYbm9dU8oeKHYOiGOQYG4ScnPv3R"
    "1kKP09r+lsAffIw/O1TSBhXzCd4J4uqxyrUQBEH1jE+npA/17SLnGDIQ+EQe16npddo2gMtexRNmOYOBPeTjEzNCFVRT/K4LIBAr"
    "LL0rs0p4Ui/x0Rh37jjyiUWy7ID8qbRd/tTEvcTQdFvWYze4Pc27YlJiT03DN1hRrSZxUExoTeu4anchxqzdsttTPais51PKQ2L+"
    "riZI0/bY2hTVmzLVIQS8n5omhF3tBnCS8/6Yu/G775vkdci4GWOGDayVmjdsrjmUe3sim/vROlRzqv6b/RkLvh2fTOXLL9eNHs/2"
    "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"
    "Kze5ODful083Fv1a0Z2M+y13xXvYJvbKuXXGNdGqz1xvecF2tSz+YP91iTer+6m+4Wh46D9cP+GZjJ7eX6GnOk4K45uGbvOJrXdb"
    "ulLv9tZfH3a2nvzY2epQLvVqNhiP+Qg8U7Ni1NuXB3fvq+ueEBKGB9M/GKKw3mF+l+vxW8i2GV/nVfumZm3XISFosQM3HtWqw8/D"
    "Q0cZygP8lwS2QyZV9OC3/QP5W+kTyrDTQnl0lMiR0wZEy7qNfApVnD8MnJwEdBAUgTsivgJcatd6icTHgwpsHSWG9RwapfogcyU7"
    "KxwYOmHHWIvsRhTKTe7QtMnYU/1Z+eTx4x8eZ9YaRZvOlF4VOvLMGTqgAl+/L+Uayxx3PM+dXDxfrVnnGY4G13tj0rl1TwZsB0qC"
    "EDBASq4aOuWvVCUu7m9ea2Xujc96vIm1bNpH1xvxUd/6cXa5TZDfFIksv3sn6Nu6hCgS3W6tr8ujduOkLvNOp7bJQV1HlLikR90V"
    "Fq82n9UnyuCKntImekQYktxT+Y0YIUo+9azcpIiDh4/ofyWnN8Baki0cEdYUsUeTeDGn62yxL4Ea8nRd63zYeeQf0aEdEGOGPl8Q"
    "0vLO01mP7k3K5fz6SfFkvPWw2Hr4euvHgv4otn4sN2g2qHM7Jmsu5oKSpodk2+JZyfdXO77uwk22TkZcagu31nQMn/ln5V/JWd9M"
    "g+ZLkO2olbn7jNsrYzWP86IjT7jEyQVdkDKBQzb+ew2Of959MHL9C3e/aGY8p+MdCV1nQOqbPNt26f+7FgwC1QLmIVu2pEwDQfy6"
    "KZ6iK+VVQsg2kXFMS+cBsQ6TPrNXNMTKqlyUtV0yEwqBzx9K+4ZbSzm0B3AuN44Mwn1Jh75Ll/XW4ROLeTa6YDE/dKzXEZRYQ1sq"
    "41c1LCP1PMdGZT3RzcQcPljMc3UhNKvtvNnncR3zw2EUbMEIzALS5ankrhmPBnB2M+EZyTn0ClxlLAURbzHPCMZgNNvWejIR13Qq"
    "jF8vSCNIS/B+RHgjk1N76LkcCXT4b9bv1R18kuW4DLRYk8Ubkua08X3i4vtcT9vK9Kh8aOaBtjl1JpYW7x9GN/DR/RpyUXyjbqc1"
    "Mwe5tGJmjesVG3GFGd5ltMZphpbu6a+AhqO7pjlDrTt5S0M+QsRHenK3fPIPc0b5X5K8JQjBw3sMSVNevLg8Ib3yBkG0DJCFsbXo"
    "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"
    "Nv4liZTmcbbYoV9ggfBfgIDufPf/tVp/H5AtCgA="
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
    "H4sIAAAAAAAC/+19W5Oq2pLuXzmxX9eJXqBlzfJE9IM3FFSqREHlpUOhChC8zOndjv7v58scAwQvteZevfvlxHmoqCpBGIyRI/PL"
    "Ly/85z+O0cpfH7f/+D//6z//cfj8tY3WK/z9D/Xfyv/43//rH19R8kn/DsP1sb9eRbv1r1rwudr922ar0nFv7fNx/VwfzdrVst5S"
    "D/NloszLejAY+8l8NQjcZfWsa/5mvrQOfrnfxblDd1I/eCvrones9WzSD+xWf+Wd601bs4Peud6Rv4cDW6Hf8Wxi/tI7zmWKa+pt"
    "be826oo7Vo/uxAj9jnN2cQ2//RbYpfDgn+vmvFTZ+O3quRfhXmMt7o2r+3knftXbiaK3K4m/dM5621xPx5UVfRe/K347xBi9fSPq"
    "B4OVs5l3BsFsXFHm5/oEv+N52b/ojXCA34mXmGt3fNrqTXvfH8ZbXPMgv8/jwPkXv61t542XYJj9Xd/4jXp5NrHWesMw5itTmdI1"
    "NHM9L3vBCGPEsYMX1etuydn7jUo0nQwi3JO+f/Y7eMZSoswa1/F0hy80n/bNXLzqrcp4aFvGYEhz6WCeTcVbahu3FOL5tfJ0Egfd"
    "dqU0G1ub6VC9zMfxBnPF84+5iPWWZlqN2kFvJXu/7Wz1lj9whvdzPl86CdaiPxsbZ9cOQ29p4dpGknuWsz+u7DHeVS9YL3TNSrzy"
    "AOtQPbrjl2DWsRSvuT70Lidl1k4uvUl98bFYv5gX79grY34mkJF2stfbrWC6MiA/ZuJF/MyO17ZCjI2OK17J2bqLdeBO3MRbxUH/"
    "UgvmY/oerbd2mZVJPsLkwVzjvpqid4xkOuZ74XyXPg9ZTkokJ9rKhRz0GvVwvhwEkK3t57C+SdcPcguZt+n6IdZ34x3xnB0Tc12h"
    "uRHrDTl3h/d7xCslK/y9d8/1Xy7WZLp0tjS+bsc8kExNl9UY90rmHRNyX93L6+zdiVWel41fkOFwHtWP/sRc4++D27ZZ/kgWMa7B"
    "4BzvG6s61kXbdbUdxmz5hkZ7bxB8DGtinhv1uVf2sV/M9WRoYW9a589h3G1EluZhzr1YW/jt5DBP6md3jPldOvtpyabvR3Yp2dLc"
    "zDtJE/OiYJ1Vd6h3jZaYMwf7DM94mEe1qt7QT71FP6L95dBadGh9DcWf1DBerNGZZeVC+1xvG8mc5gpz4C3VEHvn6C0T/J0on6M1"
    "1uAlmA7rSx/zj/mJ8PwVXas39Q70A80RZMstVWmvQ4ZNkl2xduPkAlmJ7+UAe7s5DTBn5ek4UWiM3YYRin1Y38/LA9oXF5IHkmU9"
    "qv/EPSE3Pt+LZUvIEHQArtVWsUcg61G8x168f4bhUewzsZ5n0lF8XewBvb1LPOgezHPodmKShQTnQE7tAHNy8Bq0prRG9R/QDR13"
    "MtjZHeMwLTkX71zbDceDAGtsWDgPn28gJxuf1gdzjONYB+Mdn+2m42Okd5RgWtKUaSkIPs/1KtZ8NBv7vF+HJaeiN5VAXyZ1x65s"
    "Xc00vVLr7Jf8hbVMdr3StGyWtd64Ywx8jNFc9NVRs96elkO3q2zcebybzTWzYif15DMOFas9ONjJoOwqlt1vVNtOuzqcd8Kyq/nq"
    "EDrpfWJNhqvwZToJpwPFOrklf98vay5k6zR0zOZ7s//SVU1tWPY//I4xsaH1+i3r5bPjH8bj3c6L1V/eRIsHsXMZL1XFj+2jU54e"
    "Ry114o+TiTNy7MGipYxGYTR2rKGnDKBXNyV30brgHqa/CsrzZn0yLFUMexQmnto69aPdYjbemfZqoNgl9ewqVet9uPs1VZ3FKLF/"
    "zTq24rZPTb9VaQ8v9dXnOImGkMH+RT+aq81y1AxVq+O4g4vVH5X1l/7YdDBH0bCd9OfjdRnas+3Z/u4zPplO07CG5drpXTNjJ9Y6"
    "vr3rmGp9N07cje8Yi/kiHLqYzFHZtK1V0pm3jpWZlrx4jtuyYi0cXewXZ+KUZu3KYq6YA/tijoatSgv637BX/sEeKVU9WMdeyTzP"
    "JnXlPTF3w3b14jdIJqw97aX3c61w3IYN5ePNoGwubMibdZlCniCfr6Ol8+JrztGF/nSHOEfbxdDXCXTFznWU1/dYDT81N5x3nKR4"
    "Xfkdm2ym0CM0Lr5XqxLOx9j/kLtBZxvoCxwjGUzczmCo4/66orMuMVpOHEe4bmQOdb7GsGWZQ3FOSZ7Td2JrpC/oOoG8Tn/nLJPY"
    "Hb/xd/sjef3Y2njl+nY6SWDfDUV8p3WS14kgP1u/oW7mEV//ZDbEPW3FMnBuV2/UgvsfnCfHNhon5+nYDGH75H2n4r5LQ52NT0qP"
    "bBXfE99pegpkvWQ2g8fnRMq5PxqUcfxiLgYvD8YYfA3p/v3AK1tCX0GnfBIuaFfU+dhIyO59TuqJR9hq7C7did5tLF11vjShw2Fn"
    "NNha6Kf+MIj9KCbdsHGj2tqg77ePQW/snCALpS7pIOg9wgPQ8fF85RDOqV4/q8/nY02ZaZCHRFwTdgjYxYnmbcc3OlNgqNYGeqh4"
    "/5YLPTrYjVbuxm0nIfYezpHzTPYZupF0VrdhHRkftGprPbKAN6evdjnBvnZ29rJ68LXT6BN62h0rl35y2vtY+9m4tfNwvR7kF7Zq"
    "i3WCPFRK77Bv85KPdVLbmG/s/9O7Eyetod0KBqXq2YN8Qr43sHPeKHFHIzvx5nJ8vYm5mw0ryWfbjrpDzNdxfZWDdrKEnrZdjKPn"
    "1IFZgsDo1Oh5SMfD/hl7nZ4Dc8DnZ79v5rW2If38Lp5BGwGzQbbqbcKCPVtiOQfjGKzjQbmuAncu56TvMTdWyVF6trmZ28keMgFb"
    "CDxBmHzRP09Uem7gqrIJO5jM+5qSjn0BecF+ZCy+wL4gedkzxorqixnhcOCArsTjhN/0jqYCH1bYjnVMwjIbjPmqM9rhzik5EeuO"
    "xkOdsZknQmc0gg3se0Vgj6jOdg66dYS1umAsl0weIOejdhJhLnXgidgvacCiV4zVxbrpLcKblUfHsQ51dbo8bbxSSM+3IZwNjLD3"
    "aM3xP+49GdkxsDfwPfTVbALbvMLx88sjedzL79SAHzCvVaWnnDbArgls3Nnt+MBiTuaf6NEx0IGxgC8OozJwXvwIQ+sb2meN6Kpb"
    "DIwRa1/rtvwEe745G6vSn6gsoIt3I+A9yNsROifReUy13aB0gv4x3yHfhIOxV2i9aztrgnGWjfq0TLL9EjzGdHFOx0ld0OnvsS9U"
    "+HhFWW6RTjAP+HvBdqERQH77QQ/P5LVPIWHH9Jn5+fF87+f6JVtX0v34DubxDXoA+JPndjcqGT/dMWGuLduG2ZgwLGFXoeOAXb96"
    "Mel2GjP25QS6Wsrv/Xn8OcZpVbz2g+OJnJ+Ej+M8IZM0NkN72ztLbevjul/DehVrU73bu5DJXvSyJ/mjOZ2xH5PT48AI0wjPPDFK"
    "GGfQhXyynGOePthnVdk20l6htfJWtOfgZ3YEdn9vArtjnfX26TAv7cjPWIp70fqT74J9tHJgl+F/tB3pByWXeeQrjDmxFkKexFpK"
    "OWrRXuziuuT7Gh1zAax69Jub/qytTtyx8e5OQuWZzpfyGXuERZc8pzjfu64bsCDmOJkPK/h8sLdL1cUMesk7V+xpuQ58mhBfIOcx"
    "xbfWYcaY1QJ2rkbusEIyuafrDYD558v+Gnb6bJ5fjr1FDb449HkzOL437U0v8UPs1XV/UTvSMzHefnAdF3KEdVzg2RfwrfP3XMK/"
    "u7i0vm2yR/DhO2QLs2eE/J8OXslekwzk57M3BrbBXMxLW94bz+aS5Kk495W627ag40zoJ+vSbU6P3VHBTjBOu8qbmKeCbmivae6h"
    "D9zDrGTDDjoXv6VCx4YHt1HbORNjA7ywhn9yfI/eDv2RXua5a7yc3hc8dwfCZ9Nh5Sd04B74YueQfh5XVR+yOD3XYPtVBzqyMZ2Y"
    "m6kK/3JlEveRx0Ex1lNgyxb86LP6MV1ukin8qNQ+92I8Y/uUCL1TufRi7Qw/tTKi79Vy9hOYE/7hgtfkd6+VkC40fxV1pvisl9RV"
    "rxQAy6w3+eOpfu9m94OMlMn/u7Hn6fMx7srOBW7EPhrcnpfiphfIu7Ap5J/1xmQz6RqVMWRMJZ1NOIlsiB6F855zinvRye+e4+hW"
    "9+euPfeX1Y2rKXKuSXYG6ye6cZ/pNOhI6Ns92wHI37hM3BA4CFWh8dgklzjO+PDRcfocx0ty3GzDUzyHuTN5H4GXGV80H3ICngi4"
    "mu0Q9ibr+xd6puqDuarePWfRti5SrEfzOeD1suA7v7B9FDgriKdnuUeBc6alLXxg5zKTn38Ni/f4GtzitCCdy+vag5cAJ6J6yxe2"
    "O1hD/G0mwm/4xrazjtfJFop5X0mb3bC24DOVG7tx9cPL3+C/IibCXAe7VK5IblMb2oNsAQ8OsBYKdP2e/gcHcHTBOxhsE53sWE6+"
    "Yh86zpOY0ciN+4s4xzY4v+F179EcT86VDemUVHaNdgI/TlOwJ2ncqc796q2EnZV+g5CthsqcDNnTOeGVYf46xTFm52b+RyUR15V2"
    "GfOHMbbx7Bpkbd2zq9Fs6Sx80ud5fwP38jPbLTGNXHfx7I/XHXNL8g7MeQRn5ABHFeeiZ8PXhY70x8qmF2d/Z/J1q78bq1t/h23A"
    "CLoE9vC6HvMyywxj30Ep2Ukumfk3p5Ts+xfji3Aj9CbhtFWqD9PvT/N+QMNqeh3HmC/dQ/64MxGy/BhLEtf8At+pOsA6LC1w+bRG"
    "uEdskY1wxOcj1fzKOCjIItaLfCiFsI0usFbVUKv2nHyPhof9X6HvLQir5b/HdkbOmdEOyzQu4buE5VTOPamLjeK+kno2LHcFblj7"
    "58oVU0I+XGHLf5Bss70O5N6XcQeaNw9yO+U1t4mjpphB4BJWHX7Hcb/wWrjgK72zFwxsczBkvs6huYKt3jA/THEOcJbRnPyPRop3"
    "oRPb1aXPGK2FWEnyQnhEymiGJbtNstFxMCCuGdw0fjbmWSGu4NhvhVOdOGzsPbJfvOfo/2ZQ0RvMGYYucdft5BdwPMdADMgVZPJI"
    "XAfdb0pjW1bp2b54HhpH4vYZm04nkjtnHrW2nsq4Tn/4IuIPwkYvIFsch6A1G421l56T+Rjx1Z+qRZPobU1xFazHG2xQ3B2bR3/4"
    "hjiHUYxjgDvRkzp0+I542DenbcInOdnwt5OvFq6LOR2QL7oE1zw58RqSnw6/520S01gHUR6T3XAX2XilvPzPjB+27uoTWBw/sVie"
    "sB9Te8P4GboPz2O0cS0HGHki+AGS594q9aUIhzpb4E3SvRE46Axzy7XLxi+ftaDf0vu4k9btfQq47TP6hjNoqOw/gitjP84jjqVR"
    "LRMXgXPBn5kX9j2HddNWtIXXTr6I62f+W6N94NzM0e/6n/W3hxjoiX9Ien4AHU2xCl+j5xQ6EvOIZ3gLwPsB78J/wr7qn1/A05Ef"
    "9whj5X6I+xg75JeGLvlXEeJjmgkqwdJG9zgC64n4Q8N6JWwKm608xnHWq/B3w291vE22N3Y5jkBxBTC+4JG0L+F/I86wMm/nmfU8"
    "n89Y4b85zwKfPbavZIeT2zlWgv7Cu/QWLRXyv/l2Xu/n+cLYlPWmc+G4G2J6iLckXpCb52xfFeXW6Ky/wSuQ/zLpris2gUyDN62d"
    "4CcSJgj+ibFSnO9A/MLnsrqneKhX0hAzqQVD6GlwZHvyRUjPuw9w5meUxxr3e7hLsvE38QZ+Z7bDUhErvawDcJaG1UrqwNTgpZSg"
    "wF3Cx4RtJl7gkh7P2zS6BsUXSY75nEbwS299g31FDLUYL844JGvldQTHDx6wnJOllKslXmkLvLaQnMh+ANkFN98n3FzQ6a0c73nL"
    "uxLOBk4UMa9pUDy3tutNBFfZG/tHf6SyP9TrONgHp80n46nqvrfEseHp5jkqGL+9BT7dYT9UeisHazzI/Y88B8T7sQd2rsRLH2Pz"
    "4kcnyENIMUJwOfgba8+8UFP/o6CvxV5bEt9Ke411dyPlFNNnim/1tsRM08zHgFxfwLch56AW9bTTpQue7d6/ErLoZrKI/QG9Yw4f"
    "+rz8My6DVxgjjtzG3EywNmOLOH3oGotiw/HErud4t1rsJtvjZFix4UPuuo34R5bHgfUHRw8MPCB7vCR/kfzOVP6Lxww6Bg5C/SI9"
    "4GrV3TRi31PEtNvuvK8quK+azJ2qwjjzwTmmRucI+aa4TJG/168+QeOJj3jH89FaQ++uvuNjMww9xrwliM1Bpi2M4bQlfPWNbyW4"
    "Wun7dBsZbxkwv0Qx5jbJhyHjFNob4kzgmaqXeclVvjTE0MdV7NfTeEZxdmDRL425Gtzj1ITsIR4Xvlnwd4mX/bRP4HB2byJW5QNj"
    "hRXCwz1nWvDXZ+MpjSV97jwH3C3qRrnOnTrFC2AztSP5hYiF9B07aXVlTNsnnalZoVfaEu7a03dwPrgzkdvxHnF8f0PxE+AfxByg"
    "l4aCnyjyXkZl1HHIH60SB1307Qs8QpLyCH8RF4E8u22OlZMfOraIowsnCnJhHD4m4vr4Tt4Ok6604IvRPu0+3EcpHrX3oxu/V1+e"
    "wBFbX91m/WV8qe3e7dbOWrZ2bqL8mlzuPwP+BuaprNi3d97Wk46Hz/SHukHK6y/Ghy0hO5jTed9RyIYrd58nyuNrFPFNBLmhMc+N"
    "9s6XWLrwmYjl7qo39jo/psL547OlTG54pWxttW08U9W50bHALW2DcQlyODa2iB3F0MsO7AW4lU0o81US4mmwLvAf7N/b1xJLuPBv"
    "Z4jXkp+bjj8va6TXkbMBvpjWUcGeePnbGI7khY8JW4HvOEIX4zNPrVL+Vj3dOyNpY76XK+VfIFe69D8wznZC3HhCcz/i61FuxPY0"
    "cRTmGIERKH6WgGMED5s/P93/+bm94fjOMj8Kc5XLWVtQnA7c9mF+PkrfMzuW+dL8eVtD/LDOPAPpCJF/R5+rB8Tag8I6km0YV8+c"
    "P9R2Qn8pYnmYa6WoR3iusjjUdJX0EVuPezHH0Elfj8hvLmJgNT8PiEEBZ4DPc0mmtapPGDh/D6lDGQel/sGV4xL3z32+4liCxGd5"
    "f4IwDo0t4+zSsQM32pQTB3/oOs4auMLdxiP5Bu+T57rudCXLEcWXa0fK3ZilMaF2lXmN7LtNkpH4V/f8hCMXckh7+eJTLtLS97Nr"
    "qNjLjpTVwf13fclL3WOjwhxuJH6P56QfbmKSBuZX3p90+HoyWr/Cvu27zdaxD46jm1tf6B0xlzwu1e/JOLRHvHGjbmK/X8i3yc8n"
    "8QSw9ep8GO9zfxfnM30e+KIuYeOmko59L+37TsSeatHAVluw27CVDnw2sQd1mp8GYRORB/jsu0PmJI6RkAuDME8yz32Pr7UKokd6"
    "2OhwvKDAJ+s5PhnX++yVCAsr1+eIapFT5MyIA2kSbgV2OBCeR86E8kW5o5PTLTfyALse/9YYRsxvEc9InJDzZjXNlo4fvu+D+6Tz"
    "x3G0hgosAdmRPthV5o4P1vAab5H7h+MtY+KcSH8DE1N8IJN5uUbArYg3gaNiOUzzasS9nuBd5SHWzXK05DHMLTjpr/mYc4wEv4P9"
    "6Kb8UmOwfvSsqb8563j7LJaR50cbxjXfOe/zRSLW3X2Ch6V+A+7L8mighww8U4X1cldw+uzPyxwJe0p53S3Se8Th6ZQD3gLnHs6Y"
    "a0f8JhL2gXS03uD8mo3M/6ackoRkg8aIe1Dsj+LgiHf5a5GzmcYjOea78PK5ME6a89J/HjfI4W3soTdwPRR7v/JMiIEih+TEsQTI"
    "OuaPsHv+eBu4m2KgpX6ztsk4ffiVYixXjFrEE/1v8QRyfXgePcQdKXeUc0zKPvu0xRwPfJbluRhZvJv8WsRoxPo01GKOb4QcZTwH"
    "dMf202Y/hfIIHuBYa0fcxljN6/X+/jpOh8fAOI7yQdp8/ZLUxeDAq1vYyUUvlp+Df4CNpuen41tce8XHE/LPHOTGIE8AvrlD5yCn"
    "F5z26nOU32t6dOebFTH/7lvM//u85gQ5xBnPMbSJiyGesXoejNPcOVy7TfjtVIEtwm/k0I/t+xye9vY2Rgv8dB3TnV1MeVyWH85f"
    "wP7H+QpwCfL0ZoITwHWx5iuTsXRvmfnhyEnYHEiuui2BESnu48Uu7k269FQRzxd/449SvPIYUAzIYlnNH6/PgQtDL1H4PMjL3iG5"
    "GAabBz4z1XMckY9cueIWlXkekVfjMH5xCGcu7Tted0rzDN7/u5hfMe6f5bsXckwLsktxQZItrYBV57h2TLkyrqbWPnMxc6MRCqyd"
    "xS7j1GcX56T6dCzWzBN5tMy9F/I5ObcSdl/Um+xofShPFjzznvRtnu+3c59zTkiam3vV8xzPkbiQ/77R68Jn5/xQEQvvZjwhr8kv"
    "73fyBZXTAT74AranxXU5hVgfcQpu4pA/OlLIZjzL4fq9ecb8Wm3kNCN/AHuNuRvMwZdbIptXHxIGdZstyY3wsZHQi+Dmm1pnEBHf"
    "JPi4ScmPinY2oPUawV8UMQHbb8iYfKarpY3tSR4p549WkWMirot84suMfFBb+heOCf4w9TetJXRQMhTjzfsIB+zhNh2z2+BZxHya"
    "lPeF+pWb+P/N/BRyS0WdhchtppoGP9NNsv4K+cZ1UcegVUtkx1lHsa9/U6OxIA64z7zYlfulHLrqZVJ6mEdHz9Ak/4uuWfBvrnnl"
    "nJM7UKom/Fjbcox3YFyNMVEHtgVryTInObqutHkW55RD9w45Br4foXbBb1HOoOV4Gn2P8rvE/AMrLvDMsVeYF4rJ8XWf8ZLrfF7L"
    "NU4uOLfuX/OVFC9EDhTnEFIcrSCPufjaD8InuD/7k2PMq68V7+eP1Qjr8uHG2b4aEF4BB5PGrvN7BXZb+N03e0alupYHMo54iJgn"
    "kkGaT+DDxLV38BN4j5h/tUdyeyB3/qM5CU7AOUGXc0O/uWfBF9Ne4IttCfMyZ9vacf500R9lnjnltdlnJv0HnoHruphjFn//ENjT"
    "5Lk25N/von7wam/y9icvM7yOdch6xg/HHAtv8f9YR+QpgJeYlB+ttzjG/lBzm8sfLuhn5CT8FfZmHFPMS5vUOUda1u5cqD4H8YaI"
    "95CogfsiLk76HFmutSO/N6JjWVzoLodI5qWn9WrhHP6w4jo7n3gM4jupPiz3Ge7vXfnFR/mHHeMyHX6Tq5cQ/4w6qolVAZdxBo+r"
    "sL8wqa8/h5Uh4sZNb4VcyXZ1RPmxpPspR4Ty3qlOIe9Te43/1n2QX2QQFmD/pvgMNfjz1Rh+kyr1E+Et0p8KyS3H8G0DnDWssib1"
    "yDmI7bSejzFZfDPWivbZIf6K4yy/e81o4Gj1wU3sRsxxxZiLOtrCcxAOKPpo1zwy8NMhMDX0YbL8tEl2WsBe/Bt7MHyWr0v5qKqo"
    "W6uka7NCrPc466DGTAnr/YVdGoCXhE4/QB+fsVYLl3ysMuP3c5fyzqgm8hzf57vl8qwQowkFV6F0KYbpIs8+jVcPKHZW2u5Suc7n"
    "/7Mf+aTGUtZlco2dR3vmLHKlp1xH6YvYRElwWbNirS6ucaow7ub8adTvrIyNK/J4KB9sQ34o7UfJf6Q2/3mNVNG+ceyM+Cif93dw"
    "6TcKOWkpx55dD3Uw+rxs3uRgZ7nHCtW+3vhpzDfB1pQoT7znIAe/bJku+dQl+C4O9gdsob4MFb9Te+2dqz/6HeX186JVeyVZ91rO"
    "arfB76jLR+Oh/ML7ujHYb4dtPPJXKKe5j7wLm+55cVnOkwX5oR5hjePT/Ilzj3LfKb8YMoA6boofzf0Us8Df8KLKFdeAC4QMFI4L"
    "HGSN03PYl83JXJHnsYAlLJH3ynE6urflvy82wGrV3WCpXdzRVLElBurmec2ODr+3Gj+qlZD54GvYhwvl+UkdTjiBa3a7v6ULwjz2"
    "wrzwfto8jgV8X28HPLJkbqkhZR/nd4tzvUnjpAb5L3c1g5RHRs9UT+1RWpvOMb3bOnyuP3vAxaV5kU9zcqHLCCsIX6A+gj9NMY29"
    "q3EdVcGHuOaCJx/wBcgHp3WbkN5ybezpllGhevEu6r3gI2Cs4EMmXkSy+2DdTOgucL0J5SPAxycugXOYC99Nx5cfP2QjJJ7oWpNb"
    "P3LPgJXoGSDqzpBTLzE2zq9Q3h5qQinuRDJc95Y+6vSwLsixoDgG4hAReJ8DXRM5gltZt4acnpBsnOR0qsgNQB005VjH0MVc7yvO"
    "u7kXPXOU3S86dv+p/Jy/9YOxZuM2kBcn5m0KvENjAR9HPjr/LevT5eek41BPFsX3tQUUC57oezwTaqKDgn1EDjvlPRylXqyS7uZY"
    "+U2u23d7JMVd1CcC9u/XO7hmijmyTzoJgc+F34P8G6qdu40xXq8dg7fsWLJfgfA9hH/N/yN/R4vdlqzXmfTX5jUHaSHxFa6tEV+K"
    "uH7qZ0HnUw5xJHLJXcoJib6rj8DnjcoIeBh9BizyXRceyxbsO3Ql9E+WewObpWAPDcg2kd/iqVSXp+2pZl2uDdf0cU8KGR9N7XZj"
    "+U3sKONMxJqyDWsOjgX8CywNboL4i033LGpnrrWI2pLzByhW2EltqqyLL53izBdGXgTm7EKxYNhx1PrUkWdhKaIO1j9Qvq3ECsyR"
    "FGzn+U62aC+vyd8wZL8Cdyy4JDyDSrwl5UBNx9tiDZEmzgWuRgzOOWJPm+BIaK2AYZArhvo9c1Q7CpyzKdQMeXxP4rLZTgn9NRR2"
    "FnvnWZ+V17Q2LO3vwPnG4xPjHu5XEZGPyPWacp6Q7y57DFA9I+PWy9uGaozl/mHf06H+AW07rRWP7nS75BGwZqJviXa11/QjeapY"
    "1pLvyM8SPUAyzAG+F30sUJ9En8vxH2geUIuJHF5rQfwe46dinjy4pcxG2/Oz2uV6JdRS8d4E746/YVfVI8vxOd2b/ay3AvptcJ6V"
    "lIel4OvrJ+Ig2T9CXTpwKtWz1EUt07VWC+OCfUbtXUtThG/PvhjkDLy3jDPKOsFurrYIckZ8euoz3dSL5WWPfrfZB7jjjjMbUzol"
    "LnxR5APi+lTDKrkQ1GjBF7/DIbd1fpTrlatN45q0FF/z/mwJ3QfMlu63Yh7EleO8uzbkIZsf4lNETtZV/nvgDNFz43jNb7rnfq5z"
    "Dz5Z8BBZbZyMi788yav9V8rMgvp8UFxE5Hs6nIMgZAh5CFxXv+N1oJ4k9L1ZI9fTQ/QFqfRq9xjtmWz9LRuLvFn0KgqpztQrx9RT"
    "ier/N5TznvYuodxl4deYyfM6qGvcJ7M1aZ55CT6P5BuN9tV+UBwHWOeIXGvYFXNLMQU/s8kP/ZKFrPfcoz4RdSCIAWW+AuvXC+T3"
    "WIyXpNclf7QSZzWJ3J+ifyzKO+tRWoOdGGv2XciYNfJ5TZSbej0+nziG72pXjRE4Y/F9dSjPp1opheRhPrzDKXvJy6TXpucN3Rbl"
    "2tm39+e6gqznRha3veqtUVy1yf+aC7z0ip43B1pX6OSE1pljEROKH/p71mvks5bsLckt6Tj0kwJOB1/XRs3HsrD3R/KaXKuMfb18"
    "Uht5o78Ke07gdCHvwCMVnp8Rz0HwNPe0WJcQSB+PemQBV1FvENF/gnyWcHZ+VCMorjPL1aHpSWUK20s9fnbXOh2Ve3u8J5QLG3pu"
    "A/giknwcxeiyvkj1Oa0DfKxiLeM3eUwpv3ddP75u3t5QzD7iPCXMJY3xzo6mPajAb75HGbcn4tvgrGUdEufOPMqXucb9r3trIPdr"
    "L5G5oLZDvtOBxsm4s0N8QJ9060j4sd43NazCH5S1d3ccANaLa2Xyc/ng3EEuRvVP8SQZz38OSv3G4xybJ71tluS7P+1tk1+32vOc"
    "QIFHBI+PPi3IH6p/DM/6fV+ENu9tPHuWn/tpKQ72bfUibJD+JHcbPbDA4Q9Y/9Wvz/9kPf6mvTz3C7J5rW0RPaG4n1au1xTi4UvE"
    "jYboTwYcy/0xGtLG1R7nh0PXhpQjmNXuObKPG2K6HA+HvYCdOPTszYU5HRu6okO6Y0qx9gM4TarhujypQ/kGj92c+yjPCTw94b6P"
    "bK7swp4W8VbnL9bxLWC98YBzEf3aSKb8H/pS4uLFWmBmJcvFkP394AvLcyblDDNH75G+Yj/zvocaYq3EVxjQzzadl2Hkr6H34Dns"
    "x7xQQY4HR7NRf6f+ZpaI41B/opvnEPkN9BzMySGvgnKY9JWy+oa3iT7TmEXOtwT/hb4vFQ3448DYlnzLBHHBRbAnWRlQnAE+sFyn"
    "IufdptoJoZ+vHL8F33qwR7418XbMw4HzqduKaQyHbOsbYhxBNNQs2268oQed7AVA/F8J8bS2yKVgPelwnTLwnHak2gniqNnHL7Gs"
    "/uCekfARsO+q4DSXvVEI3V7fizwPWlO1z/nY7eCV4j6Ut0w6vBcjp2bpA18m4vyxyfG9np3WAhx3A+w9tlfQiZTjDr7h57RjBPM4"
    "y28i+cDYqK8OcDQdW9L4UU8/uOmXIPDNXvpuazl36I1Ro1jbmntiZmOKH+Im9M+g2EnSzdbyGFDO5P0zPfl+7G6pL2G38YDzl3L5"
    "RT7XGDFZ5J/ccjMp1kTshp83dx2KDfw79R/dRgG1H7WGay90P9a9/X6yPLX+6P9YnZN4UvX9uJ+s6n6l03V/IdS4Xfpaba8tVN/z"
    "P37uPn+9JutJeLE3o31iV8yPN/PXkKjd99nH0as0mqWdYs/hpUfDPxyv8vr2/vLaGLwF++3uz8R+hVkZ68t37/PndPOHh+lSjx+1"
    "Yfjn5Y/y4tDfvL1tW5O19nMYVaxd8FbrvjZKkXky12sjmnVet4rbm7788fUZKmPPVDpfY735c9apnuPXS8WZHpaVRns3vux6Q7/3"
    "1V1V1+1d9cdgdGi/D/2pf3zdf2xNt3UZ29OVNp/+uXEX9vt6O9iNf6iqHfcG22bn69erP/ZezrXx62x6GX39VNzyrPZVS/xmFHnV"
    "cbicviB5Pa4fpsbqZfxuHmav6t7xDt2WuVGCf//3f/wX5nhz3oXcFPamQWwp3yB2iwax/7EUHWL/YyZaxJ6LHWJbQPbmuVcCyoiq"
    "lBUQeB0wxqiy7h/XQHl69ymzIKrJhlPqaETaCN6EDYYJXan6VLX4yZ1K1XCKKre0qvlf0E32fjzUgVOzmnZDMEfcFe9So25ptLt2"
    "ojPoC3vnsLioiEN2OXem0ojF42gSuqBKKa5Tx1lkXVDVIO6jVnfpfSZp5GVVr9xasO4de/L2Jrp9qgvyWjmStHh5fW8C12WII905"
    "puqiO+gUUYxZ49rB9Ho/snL3Vrer1Tdk9QjJ+xNoNsmEeedCd9Pr/SPqHhpes0jRmZMjbyUZGbizhJWjd0EWz5mzmNMI3DOma4/x"
    "owugGD9psneqtCwziltRJgNl+nHWUltUDyAyt+8ONvcdY6M6I8PfjBwC+RzT7q+iq1LWjdUL0qr4GVeBUhQYzGiHuqoGzzrPUsdX"
    "sLmQ/GCzEZHcAa8NRZgayD4RzFl9BSQW5f6HBcK1IFe5z7hTT+7/g3e8XpOqu3zOhlS6YKdkZhg6QF3Pv8y48vGYO24ierFL/Fru"
    "Osh+8tKoRv76sMa5aymzrBOql7seZ+10pRfD3Ycgb7KzVT27FkfY7NBG0BudaKlC01SGtEfR3cdDZANVzhmzwhY97Y6FfTWwfW2U"
    "WF9O7CC6n3yMsq6zetRITMNS4L3H/tdQcdz/39n0/7XOphvHbll1p8VZaj/0lbkDYkWFMdhGRC70JUVhgG6x56kjBtipCDK01Kmr"
    "WsMg/ZHQ+XpkVBtJ/QPryV1FsKfXJN896HC37FK13EZkBAD9ROEFFUGI/hsr6pL5EaEzlsxOzz5PUCk1rICZtQjVIWQTy2iH6L7c"
    "iJPRRFHrA0LKHepAahEjvcPekIwTMmibCnc8xfXKyBAlWbYHjqWRDH+eDWSikTcAFI8MHoqapV5B/jPqJA5EiS5p3Pmki8jfkrPz"
    "o3AxJ2TYydi3ah8YJMfcveZReNbJBis4XWVZ9HuKIHTbJipVjoTyjmxHnSpF/o90TYeiJUPSx/AAmqpNLFKPdAXYcsru/5hk99/0"
    "SK8jUzL1xl0ZbQMr8GErwhvBdy+o/DummXLwBNJMA8qy2VDGX3e0LmTOpRF/whogJ1GlBQyyaK2xdunzZucIuSFPu17ibpbo4kze"
    "oIxUnTnzqxFKWQpLlOHSp67Z6XWJ5WuEHOXMxkHRvOKYZPUbd0Nfi8hyzB1X3GXweu/RZhkfS0SgWQ9CnvacFTC5dh/L5qtVHYmu"
    "D/rjNUT0lWRBR1eE3lD5l//Izttp9csav2EjTpR1QNEoZhlg79AF0JfzGQu55OzJKnWBQJYeopONbH2IlS+JzgFYH/m8KTvJMlac"
    "X1o/w1arUBr9+/lsS/ZY7IO5vqpfRIcytS5/yw6VDu+xyYPqcJEdyZVLkEdl7S5PyAQcrD9pn5PX3Am4moNkHHKN5yEdgC6ro43P"
    "egRr2qNOUO2TrOQKzzpMqduooPsbGIIOoj/3DNDIaWnIpt1GlEmqJ5wRStnja3Q2oU6I2zSjk3Bbl7KVlzynC1HxB53ClWit4rUF"
    "a/BgnpDFNT7F10zd++cT8o4shTLphL5gJhr6Jn1mZsLh2Xcd7gYgOxMEm/Gl9YpK0gdVWtZW6ItsfuEpArN1TKr0J6yIuQbL2bbA"
    "zlp+TifL8/rQmy8B2A1R/YYKHKEzlOx7j5lOIWPvwWN2C9VYIlMVeg5/bwiXkDym4+wNxfeJMe7R9eg4uqF4tHepE8Lg8XXRRQa2"
    "y5nrtE5Dg6um5VpyRu31vtT10/oS88M+EGWkirXmObC+0rFIO0PXuM+8ofEwPgp5jKSLxfULWTCsn7GGHMVGF6pNZjvEHuVM/dz+"
    "fLrfrnYj3WuwbyV0dGqIDBVUO5Id3nHUru0cWV6HFfKdwFhXZZaVR3vwqu+G3GWFMnkVrp4eVvj7XHmfZdKx78hdM7gCiLHpAN2i"
    "q2w7eiXcB5Fad/lGXcmEXDLzR5lCRdtHLL+I6FS2nNETBWyr2BfiNyhgcvAMlEEG/0VUMZD+WF67hgFvbO5l62p35PXT/UEsH3fI"
    "ZnlacSbY8fpsKlg0vJ0DsnK7/1xZNdGbEBtjI4KADCeuDq2c0/nTk9MLomYZe5StUXpdjkrkMAkq16eka0XkCh3skKWATtDIyJZd"
    "w4Ls2WiugG2/RrbWLDzv1YYxNvk+qok3jKDSaKT2U7/rnL05hjIy2dfTYn7TB1WLl070hhaRbbVUKctkMy330yhkxB0kbmwH6zDq"
    "NMdvGfGRiaCjwwR0eERzCRk9Q2dyJlV17ZfgG0bp73XUvbc1wibT9RrUqb0qZSBmHQnZ4C7aYq5Y3n/1R7IClDtBb+BDioiekBve"
    "Y9dOcnwO/DI1/1n8+rBrJjDC/TOFyEAnFlk/iDFsoEcqhM9uniWPObijjHyu6eZJJ1LGSb3lifepR3KIDgI9VMaA5V1RF96n128U"
    "12ZOFQFtikpRZT6qB0ZxpdcQOJwwdk9kNpBO2+R0jvj+Fae93nZr0NEVasZvBaF5qLBPjUzAA2P7kqjw64kKe3ozhqiU4m5a1VeS"
    "U+qe82DfijUfUpcnVFSiq6wXER533j6bQWlSho9fPoE5Nt+oKmnGOIhsutBBn5FcC+7MqZN9omsZv7UWeB7iS3qiGiHqPrErtA/9"
    "qLLN9nykkA7I+yOvzzt+1ShDRkTRKKuqEcp5pgitUnmHfabIWbcz3ciuaoiKvRzv9QmvZw4ba7vfsRk52y/8MPIxtG1EawY2XHaT"
    "VfdSx5ahnzAXXH31wE7UbrLiXc4MSK/pL9UvgVkMv3geZd/Z2Ri6hNeogw468jFWW4nj4Hxe4RccKHI0aQ+og8aW7iFt1JyYc7NZ"
    "q5iJwrr8/h4iIgNds5uCO9TbW+rUSFhtTfwV+CrYELDpqBrtIntZX2w877x9ei908b+/D1fPiQxEj7LAgMeowyLfWxyjCp1f6Xig"
    "rwbcjYeqtZdpBS+ilw2qPrz5fsc8UpUA2WKuzoSd0xtrcV6qawmP3OhM6lJHz01dQ+hZ542C7cMz1P10/+eOiWcb1n7q1MlhMdik"
    "dv6xjafKvKc2Xtp18l+Pe3oLCOsrYKuPBTBYVMRDGfajiibRxZGuC/0KENswqIJPdjklu82Yk58RncQSeibq4IKulVThHlIlIMnu"
    "TFSCYT4xZmSTzm2xFvDb0Z0y5W65yxjjfHRIWNMa5zAnVxne7bvONpIdBFboRAzeVj915XWgR7GH1z8pc4Z8V32VqwADD8J+cXr9"
    "u3Mldy7Pu+JUUYVGukB+V3AlqS8io5JsfydKpg9EN4UrduBqf8qoU9PKYe7YBj/NXPvEEzQq4F8T7L/gtoNX3ibQW83u7YCM6rLP"
    "wnt/R+cxBv0f7wj3W5nWGMdYdglqqguvPN0i6rqW2UP0t0r8tHeGnvoLvCr2PNuM+Sf2jrTN6V55EfiA5yOTe4wx6j70x9I9MiW/"
    "ChlX9hO7UScOB9xXnd64ATu1jUSFNOSPurRpCuEeyQlImWwLXo14KomNrp8n4nOay0mZ5tWijhfEbbFOSP1tdJm7QOdvek+yEu5+"
    "lred4nSpbzNOZ0l+ZXfI/KCIExA/uCy8NS+6dpHmORWdi1gHUbcIyuINGWtAbgiHkU4ibhAcOnVqAE7vAFcj+xX+AfS2UpkMgdMn"
    "LiLP/CaZ1yz7WbyRb00dZ2m/kK4Hhhbxr/wzy+y/K2YzOQ7FWIG6pzhVflvapJx2xxoUsQP7kHwNxClM8Ow+69sH2CfrXJLH08UO"
    "hnrgRsz1FOZgyh2QBfaZdXz4Sy/p758Sz5wmiIBTx4eH+FZcv3T1e8LlM/wj5EnoacHTURVri7IF0QE2xa05nJp2yxE48m4fMI+z"
    "pOwA5v+QHcEVxcStcvce8aZEZI9MwD9ENXpr3wVxPKpW2XNsZ8znr6mqWVaSIB5pCD9arNXmkY6d4v9PIYti3jMdTc8Xb7/DcOLH"
    "uOkoo7/KZ9xmx64dZQrcsYjZ4PwGVRlSBa4dFbqni0ogztwU3af5/xTTyTfd3etuf2lS3JH4Z/I/nmW13sZ9X2XcjeO6HnWdoOpq"
    "GcObK/3bTt55+y0wXx5PdfQINkDybXFEGNwHjzY+G6VpCTG9JXHaupwj0QFKVgATxrzr6jV/gN2/kxnxNrIqd02C73r7rBvh811l"
    "IYtnrMQYsE7n/jCEb84cKjialpAfod9kVbga5b7b/Vu68SorV124chcUv52WVMoG2txy6NxZLYs1iGrs38H9aRarqHLP9gliGNBX"
    "bEvCbY4LucV+33O5S8qmRDyF7MotNyn4/ty1AdnEWFknFHRg+/qmugyn5PTe9Hyv9zI8qm6PvVHid6Mqxcx3j334l5wO7z/Onm2/"
    "PNONrE/QnSH00H0TWV3reXTXVeIiu7+Dl4fBl8/THSbz98X0CDtN+KwFDmcwammuzfGpbS6ORJlEBlcfkSyg8dk1rtTO3qb3dL1v"
    "eR5PZnRNmL/i6r1z7i1ir7p4QyhnrlOn/Lmsmr3df/wmsWGFeUvC9sDG12dQxfjRlegPqjx4YNNIh22zDLecf/hwfCRPiTnIOqhO"
    "TO4Q6gh/njHlDHzNPDL8Qqxr1GIcXZQbaa9QGfWUe2b8SviTZYtj/j3CP8ga7nIsI079kBFiodkaiDc1cGYb6bc59Na3Pr+4z0Dw"
    "JcAaqe+C6107J6hUxWGUuMJQQ+fPb/md7LqUYfgEGw7SsX/Jz0i+RqLLF70xhnSeqAyEzoufjGmR73IFPS2fmbLIk0dvnEFHMZPf"
    "tio7D4luWItn/EudMNvdMXTVxnyf6mOnv0+rBlFlJWOa9l7IZEC+IO+Xj7GQr8dV+kV5FW+jMVI9JKsjsIZ5/jLNZhQ6J9vX33Jd"
    "JWQdDquMV7uR8lO+bVml7OScLQbuDFv09jvEGVo235/iuRZ1cRvMSA6XJuYNOLd2gyGlD55mmwJ3Vamqkqp/5tSliSoHH8wzH6e4"
    "xD+Dm7LnjzfXGJu+o/3Zhz7rP/BnvrPJ105LBZlj2cpwz3W9aE0yX9af1FPd89d2jn3aWz6J37BFcRlZoXAMvue98Lbg5QvmCLF2"
    "kWNzh0uuPBxjYBnT4XPXXKklPr/BEJIXeYSH8zwkyRXlBJ2rsqOPfeVYrhVAGSZgvrDtwh7CwHTYH9x0szh7jh+4xhdkDlsxtvBA"
    "z19jokLHv6GzusCemsiXAKaT10I38ccxiewaaQ5Fts86zAGmeVJ77jijVqUfC777nHEPzF1QXFbixCwu76U2NO3MFNWeZ4anb5/O"
    "d22Cnb3PcSIZqF7YH7jmee1Te9W98w2g31QZl8B3urfxHZXup8s4rXhrtk6fK9UR7Blxj7fxti/K6OeYtiZzY1ppTouQneL9wxu+"
    "3B/YsYN8r+RrFMPHHSmExz910YV41Wtc5QwyBC4PemFCbwd3qLKJuwUR3horEp8WcmiufxOWwzMhF+cG/y656pT290VURws7xB2s"
    "RLeodU6eo17GSXKFuKj2LHOuTSr/OP/2HhTLJE4jZ+8oN8KpcjcscS2uIE/x/G18/54b6Qz4sym/8YbvT924OBY3FR1w192Jcrv2"
    "1D2K78HVb+wncHcl+kx0VrqXF9kZDvfVdgU92ePuAgZzj3neEHtlL/nRA+3BbrQO+peafAbhY6KDW/qsMeK8aWy7cP6Xczd+2cmT"
    "5iDzJ7ZyjLLDE2GJAv4UfFOa+8l+S9rtSM8fk12U6DmdgSXnX3wG/FbklcRadMyvnG98kVUOue5PutBVsAHeWbxFXuYVCZ0qux/k"
    "zn+lz9JKiiwnYCUraBJwZ1ddxrEKxqjcJbugD++w/tUPyzo9pd2duKNTxr1GKVdSYT9vUpJdM9qyGwn8MHNBHa65c8kaOqgzipN3"
    "S632LCcWMrlMVlnHBu5yWYP/UYmQ6/RFHKKLOBvpbHBSZeJjwC+/5GzllnOhkEOLYyF07q8nurrNb+dMc4CY45GVCUuqVFMRywvw"
    "dlBUhl5aqCatx33C/CP8NKd4w3bthDea41hN6TdRzTWqqRRXNPE3xWuh57I8W8qLno501YzEnEEfEC9GMa31PecOPHAOiZvcs2yA"
    "bxPVEyHNM8kb8g49xrO4v9q/4LP2y4Y44utcb3PnEW6qRyJWX/c+MW6d4oZtPZp0wqUb6Zwfgrdj7mT+i8I2vdnnOM00Mug7R/5O"
    "p4BTRFexKMftASVb9EYtcA+YF/axsEcRi0L3iBJ3Xkjz8bkS8EleM3SnpuSrGT/OdSPNNRedlMSb1YQdDxMpk5JL570iu/i+cF2A"
    "xJRpfjFwBDopjPU95lxU6tf+Mg/sJo/F3vyV3/jRqMt8UsrJEbmjk6F8qw/2Md4A0UoxxXx4gyfEPRfZW5XyOL+gW6gaSuzh2/tj"
    "b5zebyqgH/uGNB9H7lgy66A6t7nGfqIKUie+dnCStQaQFWOYey7KkX3wlgeMi9+8J3zXCmE15H6F9/PeqNBnB8LQXdqTDamHqCq7"
    "ibfTUQxW5KUgF8BKRJcd8H5cORVE3Qf5dJAd0SW4A7wIee4KbEpV/syrfIrcwToq8d4drTpGR8nR0K6+53A/dVV9zJd8f03ER/Q1"
    "PXvqW2ZdpDg3ifXC5vY+evMIvRPS2wSecTGP5SA7JrpNpXn/vaVeMtvpXIXUoYxywkjXPsw/ZIxOVXlXvc7XhF5nvsxcwN9eTJFP"
    "6/DnXdrL8CtJvxKueOq3P7CBnDNPdl3Et7KaB4PyVUX1cUJvmiqOp1AjcldjgYrXCvPkDXpWL+UArpiX8rNzY/FKSjRhbBo/eTvJ"
    "bfeCov9O9RgfQ8ZKnJsLH5A4BPp8PVGrS+ryMFHf7uVH1nLM6S3tkcjrFTk+WRepyAemgUxRd/PlrPlkXtvuureSlXWi+9cDWSXf"
    "N3tbuswL5njJnvcm+YQiV/iBX9vHeKgr1FTmraPbFOLy8HvAJdjE1XBuuis7R02pc+1QXk+jvMpi7vp7kr29baFztTh3Hrm+FZLk"
    "CW8DvnZgC+Xb27gug+JYt52ZZG6y88IdI0QXSpozcDEPcnSfymHWkYSqgRczyB3kMKI3XtI9vr/Ot3qXOk/cvOXtQRcm4CkZwwuu"
    "9SkhvRE7EXUpmKuJQ/Olkw/KeczpXmuzXwu96n9xJ3f2IUPuugA5+jm94ee4k9ex8N14jjfDWA5zt6hjuj1fVrbTG1Lb0z3mh94o"
    "QW/tEDkGCb1hgWrb1Ky2Ld+Bq9htS+TE8htPivlct3Ea+GmUZ2FQPY+M8dzv90LXlLSLE3UqQmc3d5irx8reUJ/fgybHb7ryudIK"
    "UdSvyU4GpogvC/0uu2E/1pnQI4E+Un7Djouf2/N6D/EBz/mul+GNjGP5RXzzLeYQayf10E0eKcWJ024BD2w+OuhblBeX2Q9pq9Gx"
    "FJ1rgDVTzgRYNRHV1uyX4q2MRUzhUhfLqC5kbyX1I+ZFj96iv3HffNX7047U7COIroxfORsLn1jrWHbFnqiuZqNea6S8EA6W1e6U"
    "6yb9IMSaoNdkt0XiVdHVoNjt6D5e82T806hQ4U7xfYpdLkU9glE1zpy3VXhDkFw34iSRe01yV6eO+w/1eeHc7O1/6Op6rRjnN6oL"
    "Lu93q86DYsxe7gfyIxHbTXNF1vRGFH4LDL21QvpdbDuQF9cVvgLPR/eWL3w25t+oWhfc5Prh+ArXW/XXj87xObYCzlxWrotOBFxX"
    "g3peR3BEnHdVyD8HVwh8p1VF7MCpfsmaqS/EPpFrVfmanPWspilXn7hP6wlRV4t4MHAf5dyAQ0lrVajmEDqKuqfsPxzrTG9ySPfq"
    "1c+21qzXuFtXxZ5J7ps65BGe+Zikeo7e9oy3kaHL+3whaqCIW+JOeleu9EJdj9MuRBSDl58zVp0Ijh/8TYV4R6XfiF9v9bB8A0ro"
    "0hvpxNui1bT7oLDZ1a1LewB+wd/rlvetP5Ifv32da193NGsgugMTXxhElCuKOCLyMCiGxDV3FCO52st7vCy6ABW6xUocgW4saW0Y"
    "xQr588s9BsPYuCPuQ4wg+DvsI+6qhhy7FzX/1kNPjv1ZnnGKtziPKrnziwW321xTfdzegA/JbxtKu/aNqQMax0l2TzrzMbbpinmi"
    "XLqzl/k5VHPCuaLfdOejHM/qPn8/cOYK5fPCx+d63Pfojd6sQh3o19TRh33IVOcKjH7vdyEONFINO/1NNgY5WeDFA1nzl9Wey1rf"
    "ipAPp8qd94QsxN1cN4duvD/1NugdP3tXWi9GvzffnLrBQl29rf8YOYOvP996sz925dPHvm62RrVWsK2FzV0YaH80zMYvf/zz/b3h"
    "RpPpy/jjLdSMTktZV4+RWR9bux/desM/NoxxE90e6srFDKKXUa/8Z22jjaY/Ok23YpvTaSU8edV667U2in8Zp8WlM6iYytish+vX"
    "Bjb6qjLq/VluxY6X9DueVa3Z7fFi+edl3Xl//xW/bEo/yuc4Ns6fjUbYbI27837ktMZR//xz+/HHYHhZ/Bwcg/fG1qiuXz9qv1Zf"
    "pYpuzs/2QBtvB+jdHXW6h/alY7ZW/jwcxcb0a75zK5eXcffwdlnXo0Oj0bGPQdN6e2svqrPdHDW+9T+Sz+3729ubsvbe9p2PtRIO"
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
                rt.aud_acked = self.m._ack_kept(real["id"], "aud")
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
    "telegram_token": "", "telegram_chats": "",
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


def telegram_document(token, chat, filename, data, caption="", ctype="text/html"):
    """Upload a file to a Telegram chat (multipart form, like a browser would)."""
    if not token:
        raise ValueError("no Telegram bot token set")
    boundary = "----showmonitor" + uuid.uuid4().hex
    parts = []
    for key, value in (("chat_id", chat), ("caption", caption), ("parse_mode", "HTML")):
        parts.append(("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n" % (boundary, key, value)).encode("utf-8"))
    parts.append(("--%s\r\nContent-Disposition: form-data; name=\"document\"; filename=\"%s\"\r\nContent-Type: %s\r\n\r\n"
                  % (boundary, filename.replace('"', "'"), ctype)).encode("utf-8") + data + b"\r\n")
    body = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
    reply = http_json("%s/bot%s/sendDocument" % (TELEGRAM_API, token), timeout=60, raw=body,
                      ctype="multipart/form-data; boundary=" + boundary)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the file")
    return reply.get("result")


def telegram_photos(token, chat, photos, caption=""):
    """One picture (sendPhoto) or an album (sendMediaGroup, up to 10) with an HTML caption on the first one. photos = [(name, jpeg)]."""
    if not token:
        raise ValueError("no Telegram bot token set")
    photos = photos[:10]
    boundary = "----showmonitor" + uuid.uuid4().hex
    field = lambda k, v: ("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n" % (boundary, k, v)).encode("utf-8")
    file = lambda k, name, data: ("--%s\r\nContent-Disposition: form-data; name=\"%s\"; filename=\"%s\"\r\nContent-Type: image/jpeg\r\n\r\n"
                                  % (boundary, k, name.replace('"', "'"))).encode("utf-8") + data + b"\r\n"
    if len(photos) == 1:
        parts, method = [field("chat_id", chat), field("caption", caption), field("parse_mode", "HTML"), file("photo", photos[0][0], photos[0][1])], "sendPhoto"
    else:
        media = [dict({"type": "photo", "media": "attach://p%d" % i}, **({"caption": caption, "parse_mode": "HTML"} if i == 0 and caption else {}))
                 for i in range(len(photos))]
        parts = [field("chat_id", chat), field("media", json.dumps(media))] + [file("p%d" % i, n, d) for i, (n, d) in enumerate(photos)]
        method = "sendMediaGroup"
    body = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
    reply = http_json("%s/bot%s/%s" % (TELEGRAM_API, token, method), timeout=60, raw=body, ctype="multipart/form-data; boundary=" + boundary)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the picture")
    return reply.get("result")


def telegram_message(token, chat, text, photos=None):
    """A message, or the pictures with the message as their caption (a long message: pictures first, then the text).
    If the pictures can't go, the text still goes (with a note). -> "" or the note about the pictures."""
    if photos:
        try:
            if len(text) <= 1000:
                telegram_photos(token, chat, photos, text)
                return ""
            telegram_photos(token, chat, photos, text.split("\n")[0][:1000])
        except ValueError as exc:
            text += "\n📷 (the picture couldn't be sent: %s)" % _h(str(exc)[:120])
            telegram_call(token, "sendMessage", {"chat_id": chat, "text": text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True})
            return "picture not sent: %s" % exc
    telegram_call(token, "sendMessage", {"chat_id": chat, "text": text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True})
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
        self.notify(head + "\n" + "\n".join(lines), head, level="problem" if downs else "ok")

    # ----- sending -----
    def site(self):
        return self.m.show_name or APP_NAME

    def dashboard_line(self):
        ips = local_ipv4_addresses()
        return "Dashboard (via VPN): http://%s:%d" % (ips[0], self.port) if ips else ""

    def notify(self, html_text, subject, force=False, level="info", only=None, photos=None):
        """Send to every channel that's set up. Returns {"telegram": "ok"/error, "ntfy": ..., "email": ...}.
        level: problem / ok / info / schedule (sets the phone notification priority and icon).
        photos [(name, jpeg)]: Telegram gets them with the message as caption, the email as attachments (a slot's 📷 picture)."""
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
                    note = telegram_message(cfg["telegram_token"], chat, text, photos)
                    if note:
                        errs.append("%s: %s" % (chat, note))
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
                          level="ok" if r["ready"] else "problem")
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
        return out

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
                          photos=files if photo_for(slot, "team") else None) if team else {}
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

    def send_report(self, t0, t1, force=False, chats=None):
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
                    telegram_document(cfg["telegram_token"], chat, fname, page, text[:1000], ftype)
                except ValueError as exc:
                    errs.append("%s: %s" % (chat, exc))
                    self._retry_later("telegram", lambda first, chat=chat: telegram_document(
                        self.cfg()["telegram_token"], chat, fname, page, ("(Sent late: the try at %s failed.)\n" % first + text)[:1000], ftype))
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
                        self.notify(head + "\n\n" + self.status_text("Status"), "started: " + _plain(head.split("\n")[0]))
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
            with self.m.lock:
                cl = dict(self.m.client)
            if cid in [c.strip() for c in str(cl.get("telegram") or "").split(",")]:     # the client's chat: show times only, no commands
                say("👋 This chat gets the show times from <b>%s</b> (show start, show end). Nothing else is needed here." % _h(cl.get("title") or self.site()))
                return
            say("👋 This is the Show Monitor bot for <b>%s</b>.\nThis chat isn't on the alert list yet. Chat ID: <code>%s</code>\n"
                "Add it in Show Monitor → 🔔 Alerts, or press <b>Find my chat</b> there." % (_h(self.site()), cid))
            return
        if cmd in ("/status", "/start"):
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
            res = self.send_report(time.time() - hours * 3600, time.time(), force=True, chats=[cid])
            if res.get("telegram") != "ok":
                say("Couldn't send the report: %s" % _h(res.get("telegram") or "no Telegram bot set"))
        else:
            say("Commands:\n/status - what's online, what's not\n/problems - only the problems\n/check - the opening check now (ready or not)\n/report - the show report (file) for the last 24 h, /report 6 = last 6 h\n"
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
    plans = FloorPlans(monitor)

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
                                                         path.split("/")[4] in ("power", "input", "avmute", "button", "ptz", "matrix")):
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
                                                       level="ok" if r["ok"] else "problem", photos=files if photo_for(sl, "team") else None)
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
