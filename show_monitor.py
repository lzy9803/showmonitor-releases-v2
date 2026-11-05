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
APP_VERSION = "2.1.15"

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
    "GQsOn6gbQu8jnpSPoARPeqA8aXREfXVudGr4wQOFPjU2N3K2zeYVTuIgPiyJROLGCGp4UCKdd66bt54m31MeY/MGU1BKVKkQrPxg"
    "xrY9mptkc8w2lgqLGM6z0JsoKq1NdDDqlVK5omLmlaBaSumqHK5YcNYUZxpbzUkyCoYfejPLp5X2JrpZU9jvQ0lptrY6VffVitlF"
    "c7jK4XhVBtgU6+Z5NXhvS8EIbWYV1Thvc4lr6xvGJ1mSLTRC27cHCbbwslxddSttoRwE33rF+7dkd6RbQuXJdk8KAXtA0GerbkeJ"
    "EtW78GKgjFFUGYzqEK4JLrkDsNVEwJaURE8njAKSSqQmDkj1vVjrRMl45F5hFhsuh8RyzA7aHiYB0mq3Cjje9D2J/NMVzkf3m/A9"
    "VB4HvnO5SToDeQB3BT9rmukgFSXlQwew2JIA0QSN5/RtApEoyR7LQzWVPwqqZIOLd7tV28znh6tALaqby3aPlvWY0yeLwv6v0DMe"
    "MPpQngebUXbSBxbTSU93dYdWuyp24CO+OnTr7hIuMckOJM2L/KBmIpzA6QNJZmZaOYsPlqV3YkCXZ+fMrgkyCO8T6KuZIlixfKjJ"
    "/RAftQjtb7IQ6bwsUN/11HKMM8A/Lr5yR6OkiSBTLd2GE8ncerEpX05sw2O7fD9uYrvEYyWeLOWZDWDgmoyeuYZq0smYYKxPZrrP"
    "Xo2f4qFmwpTh6gZWqmJ8t2/0hXrHcsuUbrX+zsEYb3GpH04HeTerXofKycKUUbpFE0bmNR9G7AvL6yIfvWBv4rhUJCJURp/mh9mw"
    "jsxIyg9FL1mgbNXDQ9JPHXliweXt9hZtWC7W7xfkqN8wSFta7flopc2SyIn3LvuijYKsh9PC1/dkWtgKb/k1Pf/zBxYTLRgeFlxg"
    "VcsPXfrzP+8gX2WToMCwPynVot3JtSNkdGFK5edyuRyw+0MxU3pG9ie7s4N0olA9pVpUvSQPpyolX3CwusKJOylM8XisaSyxReQQ"
    "/KG3H9o8GD7aj0cXI7tGcX3TadIlFjbxru3exvU4BwK12wYgUnuqBXq8J1MlSiyipFELbpRH15MpHt56OiXpiX0YHF74DC/5sUoA"
    "z29sfmDUVEnJ/kaP+sXHdErVW0jaP40eKkxsJa1ofd2Jid/VA5XjpoclJskWrTIfap3uhYXN9Gy8JAsJjMp5hDddlImFTh/oxmKz"
    "PRz1akZdc3kyLukTlNz1PKJH2vtViFkyP9MzU8gikubHkcMWlEYSXHNR02QakGoWGshknmI8Uu55dzyapr6ayUeSRVPPyXF4npBu"
    "8CLkAT+6CrOUyC6ckjRt0WhBPK8dRpzaaj/x0nYFz4v6wrsNZ8VBYfbcDp7LZUtSZ4LShQ696D8jM+6wVfWbz0mES+JjxGVYasAZ"
    "y/RApIzGHyW+xEfxkYUTl+XnKm7xRazjVdqq1iul2iqVwpNgF6wWI9NmCguun5+tZRcSe/spvXVe3kTNXCPtHbSdCdoXIA5I0HOi"
    "ARf9zTYMlsZIeuaaL/4u7qVx1eKvYw5G7X9CXYEy9fJO9SRMyv2t2aeJb/WESF+gNgCmeFlm2ne2apCH2tdczCO0axEKIcMUEWQt"
    "aTXGhxOE1unwDw0VBDfUwqtSfMdn1BOyTkNrWpydksSor8StrCHe7DYZP91/uUu6K0VvzaxZTW/QG79D9IJ+QR4NPdYhyIphc5bo"
    "pt2AilrsvDiwlLMTwF41nrIeU5Ic1eT6OJGCWIxa31iCyt1+9UffSKdY8KWwNYAEtVlalYSGWjIw6c4G4ZK3GhNkSMh5sif3n5Fd"
    "UBTGNvNhdVdqasO3tAHNymxBK8lUhXQYD1+9fEkR2B8/uvzQLBxrCgLw8On9B88fR+VSPF+KgExFD0mLOj64UMD4IgLIqRs0upNF"
    "CzN4eTP8Ey3rDtydZoz+xE/E05PWjBe5CNIbO05Up4EmQq62yVMbV0KjFyOhGNdh3VIkRGt4x5hIIQUHRRG4DOPu7VvMF99SG+Uu"
    "7MuRJIm8zFt9UN2gLeEZPpgSTELffnnHJC0Ec4OerJyN33Evkh0IdmBxG8RAURpRTinzuhbdrsqFpeqCaaWw1i4qd1zn8xxcjG+/"
    "SY5ldtwolSmFimlmHC8jLvYxpzAFqzVniHIT/PZ/V2oyJ42KM6/tqqelnZ/pGs/PTNx3fJTsqbZBNGufAd1irJcothU5rEG9wqVK"
    "i9+NPZKuO5+sZpz39bW4UszUuzFlVOIg30xxssKXYMzWVLiAgqIuY06eDvCd8C4snacKkhDZRGuIPg14CiNOMeg9tMNHhmajzESN"
    "fXj/RcmWsRgTKOfxxIdscQZxbMbeZ9toNulzyFreTEXrFfQSmMLxL7IlZDtsttxiw2UNyHqVDUjFQLST/TyYfoa2AWoF0jf1AKDi"
    "TBbVYC6yMhv9RKIeDjuBSyGF7KBozFQ8erz29zuPv4fhSp8i5JRap6C5X1qrSJjUFvb13u6O2mLv7P0PrluEXzAvYLb2bKd769bN"
    "ddhas03b+GLOUBp81EhBIc5ac/f1Hpln7+3taMOdnew+BYjjgCpiBv60s3n7pqsKwB9DxHE7pYDTk6zJRnOGKGEODmcgiDONrsiN"
    "JZXPcJL3nE0mYbCSbxBV56Kv+ZEqTvb9MFIPnqOq3UdiE45w4X31g9aVUFx+PMliAnM4vshePnqGgBizA5IY4vc6/v309E+ur2Jr"
    "385ePdilgDzcR8Srs1bGmd6zrdEiHwcVo8VQWcbEhVrsbSM1Jhez69kTsgA1qQu1paU3VwsZgwxuSpgfGSj4xsCUFHn2JKrwIYUE"
    "aaOnHZ6mlkwLz3+nf9734UdkHmoMGCH6qzdfLIn7ghrO5Wos1A4n7A85ymNvEEzH6MFoar2sNlYOIwfR1cc83nfrhlpHmNXAtHHW"
    "iARtZM2HpN4b03G+AebCXfwVpV0pEh+vahSKlbbuPnR+mh7hyNX0TBsqifUtrTfdoHjLW3Sj0rO0QlW7Z7rEy6vpgkUIWySx9Nh0"
    "0BdLObGUFk/DFUrVsnO3q9rqJZN3xci+bbRLdwkuS3ghrn0+IQ9hoLoFJdeHg6MBa8v0HR1JOXkcUcwN83IyPh0cNmwjg4XqwmZi"
    "7IDG6up2iOIYTLG+ZrJ0hFi3MA5nUrievXr547MnQl6d90I+NrU7y9dL1s0lUOx5EWs7JT4/i9javsLdFmY09aGql9pfTKMd5r2y"
    "Y9F6vJeozx92XtEZ83Zq1ORidDn/c9rkkrKIZj3Ownfmgajf3XEf2WQqjmesRTGGybT3W1LCNQWACLGe9STje4P+PuRASRKbRXcy"
    "ffzl//q/XQIBa4gJnwRuhE6RDydf1Mzb7jePLsgKngg1OWfQSUJ9Jh+x4l2D1stgCGCBg8n0wlJWjU1K8GxsYc8DywACIEy7HKpD"
    "WRv5xmFNYVeOmKoj+daZXrCnFMwxJQCqZYo60VZITgqGzRk4sPuIm1cwXHRyk+H9hwGY/FubN+5s0FqRV+KOduv2N3f8q5MeXm1s"
    "3vqWXrkdKzY0tMLcbnUveKfKg/FdcSuk7Lmyg9MOHTOM3JxukUVwKKCBOeLQ2D9NKNgdpW9nf55MJAahKH+8TZj6ZTjexZ32prO7"
    "k/HFGsdIyn58tvvwvrgrPNtRhzJaGtFrV2LExCHyAXnKgKVRXsGwYbCozD9KOLxJ3AAZ2td0OTF1eLcvdY3io+kVEfaDAmxDIY4O"
    "mI8tmGFfaJxxWyO4C8wODjck7GRsMxI33HmncOOjZsn0hmZRl394tEMJSTCJMIdEHzFqfJuh67NpYFcah7qtE4YuD3CRPqmOOYbP"
    "EdTmOqUjo8nxOtGVg/ls2KHnVsS2++zEop70esP+Q409mR4J43GkSwk6Vj4r18teR0R4aI7kBMjlAPAOTmZJ77jf2f03a08fUzk/"
    "8D8v8c9rMIAUgk9mEicHDY7Q8QzgIRu//OVfNuCP+VWa5TaWP5q62dPBR5pDDqj7KD8+ySmuLvkGyQhhedIC9kPj1rdkj9Y1Z8Aq"
    "yt1nNJAjGCxsbct1lyQIcMeSXkfLTjcoR9ymtbRBcW3a2Q26m6Ap9lZGZT2BxSOo+0URHNi0nPwEQYCRIDCqMQd6OcOtwNZuKRHd"
    "W81yKyvzNr+qXj3lV61Xk//Won7bqv9Q0v77xUeH1C0r44vk/tS9NW7Lcql/WcCiQYjSklpQoqRk3Mhc8ORlbir0FMiDUaEiXCfk"
    "9BK27gKVAdW5oML/bqRIfjMLPbmsdw2W96muY72KylI8rcKywSEXmppTtnYnm/JPMGrnsNt362wjS1bQcJ9snhibJ85NMYNPVLrv"
    "isZNr6Eyb6SBcM8ncnLDpN2MNJOQyxJ3X5eEmyHpNt63ygl3e+mkmy5pGCxsLWfU/KXEsdrMlAG73ke/kIAZWjUcuPmiIiWmXT0d"
    "MDU/I5lxhVVuPJ9MmLCA6zdSFxxTzdx6piMqO6qOo4k2DKX5/rHBQekR8IYUdQ/Tf7cGnaxm1bUWUSZVL04+qkfYov7NRErO6w7d"
    "U8y60xwRJ4ZVSVAqoN2SCpycygu5K69A3MLYNoQWltLg1rfhtSiF6O/kWkdMLUvGEFFUJWoCFhwiY76c2Mlz2Z4VLugtBCdglfKx"
    "l0EWOJqUNb6nbLOMkDMcjjmRTsNiRFMIlCAIq9oQ0nX8OTROD3MbhrCyfMIolKKYJiDea6JWsn8OTZANUCkHMHteCZhQFL5yoMEr"
    "WbmKfnAkUOSJW81Tgu906LkTAZFfqoFJaQIk/KkJS+ra0PDhUUtxS6UZJnCpi9xp4JutA9giPOcla9QcW1u/5pTy9ObrOmhRsbX+"
    "WUnqn/TRYolJHF04RVnEKjeFOIXQkJVTsK62QYDyXOAapQPmnP1WghR0giwstXZ2zqtwPxZgrXoqlZCSoLdAPo4kPLO4n3jrLkSs"
    "xBBFi7siDQsS0DAiznGfL55GA8JwVKAh1kgHynkkUX1o7eZmkbewyOedf1LJs3gsPX/242PSfDA15N9PHzViLE4oExsmMnGaM8Uu"
    "5ypATg2LKlodtx2pjGLw577jYVSX0myc40D7L//KuknjFlvHktrKKrYX5+YoCuBmSS9PneDf+rJj19F/pMuOGG+oNXtFQpr4ir2P"
    "RfNQZUlsFYVL/JglasBSoYNz41amN4wo3eVvUVT5qrco0cpPPtoDbfmlg69Uzx7u/fD6cepa9XbGqxUK+Y/7vLD/+ACNI7Hbx6zh"
    "r1rrZBlIkXSJojwh0EqKgS48RdGoNU2h2ORY6tHJFvT1sw65A6CMMiFBEPDB6Mgfkjo8a1MoMvIhMX9MYGq019Si2UE4oMm4bKT3"
    "K0S49qehKHEvM4r+oigjmbgsqmEFDxj1TQwUSt11Aa1LnY6NNf77slYQyq04XWqY4AuT19zLXlnx2et4S+Jg/7fPFlxXrjRHgcCN"
    "OrAMM5oxvrKMYHnFDvs00O4nFoKUir0IjaIWc8//6mp5/Ip/OGJMdYpxOK/s//KvvPpHHdVKY2JHnf0hNMqQN9DyBkkQXJw2frNd"
    "IbUfqMZivoQtwGWwMbiAMMpPsduiNrEXkyvQQWS9a0g2/UrZ3jVik60UDsToXEz8cmkgFoFfcI57HZ2HzYFQkvqN5MiGDSYwTw53"
    "dbdBuof5YI5vr6nZjM13BnsedivNYPmmSnsHEEaXibYKKwvHx/7X//x//AWBn7QIhHnyfKxZuKNzEm6HZYtbvuF4QwB4p4gZnQMl"
    "mLUwgMBmG2lq7QimavKAHsvvkkbeQNcOonWJxRdH73RsxyWB0pUBLSHSS5PlEERSfeYA13cNHvzvAcq7h4GvsN+9juMJuryUYKxq"
    "Mn3PkPgl8mDWCLRZZAuZ2i4OMEIKepDPSuU0bD0+ZnrBarhePnQ3MzTchWv/HNEC/aDDzTbaLmK7DgTPnuW7w4DRNFyJa8YkVsVS"
    "EiXRZasRKEifF4Ccp5E8TeR5X0MLKOFnuphmYK2d5XzqYrXqBNXTbtkGBpg1Qb1T7VRYnMr42ZFHdID+PMzJHisJb+Lct7FLgse1"
    "7blOa7ykZybiwnzoow8QsXS+QKzYB6ZmHzAsxBhGifDCrLrkhZQYGLaRbbMpORsQGVGJkvGZI+P6re2FOff8r65Y85bOFD1IZoH0"
    "G1LPjvSyCzXWpUDnMZGMrO+g7mZyjKN/CdNkvNNzTApxD0pSg1woPvRl1ajOrKs08yr32+WM703TBKTQStA0V4XB0ZMJS2zacTa7"
    "RPgHCB6fOnaM1GRqZCoiN5kPg8mvYzskvz9++uSVTsa7jCBER2SfGa9pR+D8kNAd03z6blfrapSFIua2VFENyHiSIExHD8YNHTes"
    "petNGEnM1rUyP1b0pw1/3q00xGQo38NxuEtGcA033o4ZMuswDJUf78Y2MvklmTvFIZP3skxIrhPxyrJXC98dsdO2Q5OxGvpuQ32L"
    "uofD/vnWUT7t3p6eb+VkWDdeGxDabNE96DOo+PYbMFqilO0NKAAQ6TiZc/9OcG61x+rTv/2dWGQ50KXGdrM3Yb8N9kZqfbcu3yN8"
    "qWzhWg+rXLIuXMYOe9eOayO1oLQZTI/DYhKuhcugiefB225ELb0ad/sRILYsrNMjifaQ6+wlBqSUguc3DMpKQ9H4zjX/y7rWKN1a"
    "PNFihQXfG7w4K6f6T/uPh308geSnv9goVotTkDzMHWU6XZG8TpvQwnnGtw/laHDBmBn6Sr0s1AeJD4d4tAZmtH7OEDuvQ2LvOf/l"
    "w0UM8GXhfA5SNRO1KJw7cdGTWG6FPYG4hnQhofFxak0aBf8GHwdRyF58eClSEs5+Dwta+vFWswEXiW9WimtCfhjcZP1MM8tN73re"
    "ru5iMeH9otU0uD5L5LcjDoZhzhzhdoR4Yoj+dvUlB3+V6wJJkLSR4+oFIAKU002kJ8xEKpNsK5wsdsM9UxjqrK65ISYtpoEIhlM8"
    "X61sTSUtnkw3gZOL4x+HiIiM8Aq25K1GabdVtAFYoAmRZ5mcWXi6czsAeLiri2cpbTvvzFff/XZMdGFEiwYrrLGtditGICMkV5kD"
    "JCqyq2FJYle55rgFbjnf0GpzI0yoN2qpAPPfbdmetDMW8N5W25e8MEXtcAhRoaYnkwmEem4NsoVePvaI5xmbXjFxMPi6dD7O2Cyd"
    "49Oiu8Ibq0ASHLNYB+nrJiwvQdPESRG89xqAqrvkiYwk2fQYmj7HbLM1GEMuP3sZau2YJdfI0FfFEoeQk1Db2WAASHG9vlPjqbxH"
    "Q+RKgxDgqcMSQ+bjsdqcFVfh7PkNZzJgMcKYMACtaKN0ZSSHeXa/I0HzxxfFUSkyQ1WauiR+lbm20dTpPXAFyavA5qnVSpObIsyY"
    "v5x1MxNiQhTKW6nb1A2+TEXBVetVccxi0hWQb1OIwqK/OzBs+8DRq+fHgGKkD4sirvo7eRyB0t9GVzISiVRwxQIVHJHioIJjAcqV"
    "wnl5l6/roj64VqQjB3HIX9owkkSt3yd66DXLmQJBl4DCVvmy/o+exK+3NVK4llN0hNoVb4uOo47PIP56X41gXxBZP+FwHGFIM6/5"
    "4o2BKAlRTOnksqdby2DInyRAxe9KgdcbD3kCbGaOag8ZWl/iqguVGry0JyjqU5qiaTDA+pG3powe9mbTFcGvOgVDVl7HfV/CsbcM"
    "sTV1D+b1IdR1W8q2/TnLOQ0cNpCz0damdfG3LYQQbpZTjq7exT+ehSopi5086tKq4unCdTqNIqFOY55syv4V6YVpokzbSZNbqkLw"
    "gfLJuMlbM2nTcQh4nz1mUutOAggO3A1JYy4okQwloZjpeHkg++o8cH54VDA7OB0nRj5bGKeQKVJlPP9GL6utpDaWsCrIoajZ4JUH"
    "0yA2knFbosl+RJCVwC+MjKNnBSCyMaaEcEgoOy14izY8QeFCQVPEyEIsfKKWZtWO4/zx3TYZw3pbcbUtIIvR0Kj4LdxpWxzXVr8G"
    "IlJqpzBHvqUxvq0EcVxUF18kbbQupbrRpFRxcysNMwKCA13bV/XGaRk64TPvXW21qj2RgIVhzLnxrHUrdSoIlktz4AWVqU1PC69i"
    "GGyl6yZiY1rGXLZngMGeyDIX+OmVsIhwmtx1DlzsG7Q8JCRpOQ6TthtwmaclMlwBBra1UjUHjDX0ZRVpn4h9nk9GjdXrnJ792ioR"
    "6mYyvkSVUF5/+YA6pyntqXGa+gjH25l945pWcgCLkKdiH7CfRTt6fELAX41vv/0Wfj1SCj0Tgm47k1rgKURS9kZbfFLPGKGwcXvj"
    "+jdIcjKaOKcgaaZkzj4ncfn9Gr2UQX289FUHdBmTekn9WxuZmDb9u9iYLDGmD1fDrcuYgEi2L7Wlby40pn9xf+/1sz/Fhh/d1bFz"
    "rrYuawz/1cwTvti40KdnsLE9mq3mZP+n0tXx1T5gVxDnssBXsT8gdSZtY1MheQJZTM6cJGr73LBYJPPRpPnoZRhU7NuP740I5Z0z"
    "pbP2E3rxhwdYIUgBBt2hOFus407otTWk6X9TvbY00+u1Pbz12XIdNve7YbJcXoMtI2g02KGwejU12pZUU7sPKTW19rOipg79VzW1"
    "qXmBmtpnq1FTS8d+jZra1yBqal0bS9XUq87CV1NThwEUNXVl/OzIx2pqma92dmuhmtr3PERhKc7q1MlYnVAQ96hvM/xg+9N7qruF"
    "78ksMr9cRZvrBYM6tm3WvfGmTxq2li6jB0NIXCjzlG/xUwzLTNiSE4Hrz/DXXdgpATXww2xQyF2fHqKP04kzhUQYR8mvP7sWVotp"
    "R/8UdVOuEumoF0sbq/Vq2Pt4IWEJoXMsDi7pDKaOTtAvUirmgm61JvdffeNFFM7YakrtOhATLhOtjQKkEUwRbWWCZswAnd/wowSs"
    "pXs2v767JuOGn/DynMwJFl0FlVW1wNWKBsSr4Esq75Tpk7N7Qj85Tp1gNUDJQi179eQJKk7M+Q873OTibHdKAkHKXeAvmxk+evXm"
    "ZaO1UIFiRjVq/nBs9eecJCWCN+J/WiHWMsGU1TuVsjhJgKeKi9MpoyAlN1NtOZkCbg1x59heXA/M5tXKZBet2iaWB4/IDL2jkQY0"
    "BnR0rVTNv/zzv2RhJCQ12cT59fbLP/9vWdCegks1CRa0BdvvXnUfpDfmVFRt1B5ddzuTx6ZVPgdMCe7xxZuoFAcgY5w2GWBKtaxR"
    "hmBELaPY2NtuS1x1G0RSYhhoVG5ltGZXVtBUCaJqSho7TA7ZsIY9wXdfvtgxmgiM+NnxRI0PJfAjO84TxEG/CJbAskDg7KyQRRyc"
    "nM43LmkTjW2hLIpv2QcG6Ewua7zITqbAtmHR6123+6mrHEJNQppg9GVyrCjdHFiriiss05QQV8S8RtnqlodmOUJYJN4AWm1CuMFC"
    "jDLQrlzGQYEc1kqhGLseWaVQAN3oxVfAWrFCDnep1aZd6kpru8sXWte+Va+0Lv1vfamN2vUf8VrrGezLXWvRr9/EQZwX/woe4sy/"
    "le3w+aWzxF90E0YtX+4T/u99DTa0YjDGup0Q7TM3S3rJ18pgI92GbUCXrfB1la124XzmihemfnwKLRrK/rzFT1qYp3K/R2yuUwLg"
    "Gy3ahZIqeX9Dqc8JY8gFY/St8e9Tdzc0pXJxK9VSvatV7mR+MBs1ly+qxhu/8tXDjA+uXckLF+UCiajcuOaz7e/mPTrghlgNdxt3"
    "GqtewOY94vgo+yqXsOQo+PGKr1s6xgQUXn/hojTQ54wjeohy3OC0s38S0oeUNEcHxwtdftuZc1JHeo7bHmTwtP38t4f5PMbQ0xsH"
    "2UXBGrEq7BjEzlUoC5zhAJu6f4QtIzc8Pg7pnVscut9M1mKuSGx8t4BRM5WiMeaFPSPqjvcDXsv8bsY/W8sLLYhRCYWCa5GC6FeH"
    "rD0I+nRxIQz2JUe6b5974cv2zcXrYkFX/wmp3w5IjUNM0UBvywNnhI1mkSKefxFzzikQfwo/3Ki2dRTeBxjjeMY77H/y6rD5T+I5"
    "vbaRbo6+M/Duy0R4zWZemVw6LHL0Jjzncp6WfLi/o9z7qdz7ce79ZG4KL7JBB85GrYwiIqTJfeNCalblSWo5P/NW8201uJ9ZY/vl"
    "TsaeDmQ0BadrKCmpXOEh3V/IxrFtdGwUSUO3y2eD2a5tdf+Xb3bz6puYIpat7ajZmc4IIUiVjGDDh5Kw4iBhB8sSgQPjqL/YWO5g"
    "kamcF0FKL8uhfldsWcq6z1fN/ozVOl3Iu5mYxtO2w44XG9d6GuhqXJFkcb3OkYLp0erlp6iXKc+OXA1GhtRjfDz4hZPfHFAXJjN/"
    "N5UH/03NYZj5ZgMYHh28ceimTJJDBjIgygcz8dyTn/7TEGg1jDU0KHBDdF+4i9dcxACPiwErjobtHvH7crUocd6vxCJQ3FZ4uIPZ"
    "FY5VIQh6wtoCEywEZwiyGXmsWjkbcR9kfTI5bbjo89qJeVeAENB/a245ukVTMu6d6et+8dalYHWlTe7ZXMZkX7T47hnDUHnVikWV"
    "fs/MZwrUAeP60Ebn6wiGKo6Kzcj++5NzB/BRuIDLccarghvP7O1bvH7PjdLII0a8uqrRsVDeLNRkTI6ZgYsFjOADTbzs7ZAvOnyU"
    "96P/GpWCm3pKl0U8MTM5cHEKEma3V13pfjHQKUE0v2+zV05I04ua7Fm5T8JE1HXrTLdtohe0Ew/6flApvgMsk3ooER9aple2xCAI"
    "KyrXzgE2A89+ofQqTC8kJGbdRyl++df/NeNUv/zr/yQyT/ZrVTE6d42Zr1Zk9VwYMBfZGl2et/ygxutLzMv7Y+/15WTUy0fdDjgz"
    "aZXxlitE0l9qyd3EuQhN6WKHu+TGzel5Ru5B3kA+IuOAZRabeOcELVbBLwFaSlQJ/lcMcC60HjbNBE1Of4iVHLEQMM8e7v4IeyUC"
    "FkeUReZOhTcNbKfyqI5DZf6UO95iSOucEdT1ELjqQMWLTs2IOHMqq0tWApE6zmi/i13ZQgxpViESCWmVsj7EcV6FtBYUBsen2DzE"
    "GVFyIyNAqSXZK1/ExUzd2WwLPBQM1WmkcQ7xB8KI4rWstA0qN50KSnHgYFJHOHHXWfSRxfbonczamD/jnGyMnlstDRuSU2Se+TwA"
    "RrnTs5mYGIagYvAH0oqSfeasLPQlNMw/9qdzNMtf3Ds/FbANUKxg66TZDlhWjIsGW0URGqPaTiN506VYHM0RW6bruHNwjspEjQql"
    "0VulZIsWA8qtyjge04Q0MfjW8vCKuyP4G0B8SYglMTy39/gP5IpdFc1odyIGdi8/MvhFNqM/dsSBiFPbqMml5MHViFOau3opYXx8"
    "GO8kZAO837Amo5xt5Sbt8mavyWKPGZPHhOkt10F0uNJpG1+53OtAVks9ec7CFsuscT6wPMiIOxjttKcDcLAXGutFP6ixNszbaXny"
    "hdmbb29sljWzw5Jm1p+JFFy2FR8+ww48l1vmXiE67FLTE+K7qkzZLAcLYfg7z60uEatHskUnk7dyqlUVLXViQL2avjVSKJLyBRGT"
    "PGCdLtNmVFvC/CWVEN3rrXIhsOuXtmk/WIR/Bu41smo/4Ku6tzk5SCOQFdhUW5ohRNPz7C4xuw4Eko14xbzXfk8IO2P0QxZm4BpZ"
    "33Yqxtt5z8DhlyiYUD5H6Fa6b6qBCZWW7DesXNS0KfY48AfopQFUJ07F44Zxy1zXUgvJiWEnYzPgnaVD3uFBh1l1eeBL/SDm4SUH"
    "LlhVh1US4tvRcKEuvcahKuG2I9jrXa5WnmAOo2ULepgT5z68REmrqRhSyolQqTg0fKna72fwn93yAeqs4csnZWBRu+WzUXnWbvXw"
    "c2xsN3HKtX3EeXuUKa/bTRxaJnSnGRareTSv6xR+QTeyQOGnbmoNPoIcwJjlJ/TJewZ3gjroS2bUKou8IqTO3074H6tNqeBWWkb+"
    "qyJX4vysha4U+l3UXDaWTsg6CqfXMCOl+ad/2pkIW7ppSEpO30roHhNOkUjb84I4BxnHL9NAtCdTqgO+ojplK5KaMJNLVK/1jpB2"
    "LlULSn4t92cjU09gNC5Dc1aZJWXUewFsIzrflIt3DdIFadonhwEfLSWRIZnDDocX7ohgVrFnRaT3iFN16w/5I9fUChWuDAmtkVKF"
    "4g3UYIWmAgTFp32ymFTTXUlLl7D3KAqLuGZ9+pUpWWRt6u/EoosoxK9bU0qmyBLpUf/0ixdP2lI7Zup7hssBkFtQtFQWmSe5e+4G"
    "nR3nHK/J1QDpSsN3qDSRKM55gTVeAAEzGBSICMBbXlUXnq9iMA6SFYqFwnIZuvm37mVVYcAQJmAXLrZGqI2lAx8H0ylPY0JRX7Ny"
    "0L41bcgq66dE32gSdQ3xLwe5rQ0JAqy2E9nHX1hAI69Iz6h9gyVj33rYavi+/EiEGnK0FxBy8YrhwIMMtzfuuyX8NYmhKlxYlPZk"
    "MOx/CeN76PheYsn7wNxXH19PcwSUoXqwcYjuMfk5oObXHB7H9WvWg0B1wqiQ1VoXT7sIBnnCD4rTLsoiyRBZ7i2e9tqJd/Orx5c9"
    "yhoGpcnKNJ1KqPzpGoNlTUhCNWoWrW6UhgZOlgUJgK6UMlYn/kunPmkLgtmybpnBPdbPBpbvfXGqOaysn52cV+olOPUzjg3GJifN"
    "hpm7qZZEY/5hf5gjhnzFBvJYRCNkx5lPj2EEPCWF3BoTGFLVQSZs7J2QOPKlaSAIF0LxdrPNm5cBjlSJjPGwcWU7B5hy7Da1oE9Q"
    "dQCRTE6mhZxEZViitLZbC+hyk6FrCEpv1e/D1rp6z+QToyn1ve11+Ae39BWIUQO3zQUf9RDimL49o9a3jI5kT91xj4ylH/p2TTsn"
    "9ag+zOkijoxCRVt09H7B8VenJg/4ptvh1WoQV65pQffhhV+YbDncregOvUokcXvJrJAtv2ReM6xKMy46aQa20P1Jt0HC/4l2wW5/"
    "adTKKiQjNBDKg+TDPmyyfbRAee5oUIdWyZaOOx6bkZXfVhyx8DUQtEjWbQdJ188i25WQfBFGvlquFFXoELi2E1wQjcnuHPbzzWvJ"
    "qxHZqvG9xs8pU5FW2hQu9C5lk+iLSBkmJgYz6UVm1pZStKzcuBpbRl059zgNB1Vxscnhl0XH199BhV7rfaaKxiWA5VTSlbtRK7G+"
    "XMz0yjCWkBz81xhQ1BUtbm1PZb9BAD5zKAPu/SsSkMOr0qNs11hgrr73fr3TW3py48UQW126ZdTObl+vNbtEImRowuoHOtmyByhY"
    "rEe0iylB9gfBc6eDj4Mk9Yg00lp/ijloilKgy95Q7ssLCtE9x0aMAahZHb2d3blNl0BaMT22eSOQkT7q0W1E4WP6h3RO9cCJnfX7"
    "H3s59BlECZg7kyeKfEcsL0G8fw4aiTmtsHmymwjPFxYam62gIbAOIp3eGv0Bz+9s7N9q9Cfo85q8b+jldWKlsu/I5Yj+XrvWYqWl"
    "RKyPo6/4UZUyYd+Dqv5AudezmzrQkcI+HiGUW47KgDY8fba79+H54+8fv3xUXWfExwz7R6Dd6kj23cB/LNZOYB8y2BZLA+tPFic7"
    "k2Qn44J1ofUJe1re4aEp0BmfXE1kGEsGukEWBPVJ+rN1CizYG0wQ2XA2IX5sVF9ZIXkV26YHCwrKxqFZGRy8Lt9M8o0oJD1xlJAI"
    "16edStppDvi3KBnzktgKEyD4HsD3h25lEVLvWV4w1ujsZDyGDDTyn7u6VbbaLBGZ4F+KWUyHyRKdsvBxbcQ7IV2zROWFj1oxpLYB"
    "XV4U8awzwcpFIFxhdU3M3yszx1Ca6/6lyJkzu/CjQcIAf1sHKerEQMaSrlDF+IjJApyxhn0GrzsZc8h02iinG52Nb1sdDyte1QYd"
    "kw0CXzSUDY4w0EPH0qysOQccv4rjhH9hEFyJ+nFLaruW2mpHs2kg62XWt0Tb3blUWxhNlxqSHVsDNAO2X/JyDTwp/STL0xlWiTcw"
    "YvTISHgC3MDRBNIDZytmbYLGo6s1JR2xDqiGH7a2QrLcbb8KIuQ6RL0OP7jIfI3WQvtVuynZ09dZtw1KxqvWKityG1zGHMtEJOYh"
    "pyNCmmwPDGPSds2S4OQpQxhsZEoOsxDMWJtA22BXLbFqoWE551AoEdyYwslOqVs4hd/QE85ZiruLXxvX2zUH1WnODt7upJI6Eiu/"
    "wPACE7T6aerYiykB2Q3eOxTZFpctR5t8Ee4hlhdymlgqHV1hqbMwYtEuY3sQYswxzf15J59OhxdNuTijmBZ4iw45bFKijVACjha+"
    "BfcTVs9FCQ7XUYV8GvmYZXVdJ5QcK8Axo+CQWqkxzY+4x0whX1lDQW8/MkAunrchtpv3p9T0zc4tOs6rNadKLXOr0nqMVLOp9cgE"
    "t3DECdvwxsbQaWdQFjafUsKb9J+MKe0Iiu+rNa1j0DGknGjjestmD/X2QIyaaDXt9xcS6Ip31bnnpi7k15b2LfKjSPjoT6ktmRKw"
    "nhAuRL+8K0BXdF7NKBaxfCZN92Q4mUki+bB2NujNj+82Njq3G9kpX9LW+oRqdzDnAtYoYDYtiKM1Sd1Yd7fWpD370QksRBmJHKaV"
    "5xscmOR8U2p/I/VebKgTtRtMP2D6fXPxd9ehv7lx6+b1W5u+I728IDIwyy/uNm5mNy/VGaYIiGJ+d8FuoTiKp9BW8g4kF+MTusUs"
    "AKC5xgA07ew6lpTZtcYiEag3izZamGNekmqnyVPYLU/nNhmxOidIH5klIDs4I6G/G+8X063GguA0xwcgpnoy8u9wAi5tKe0EU1vb"
    "ITBIYaDKoSw81YFSKwa/P/2YrAfsTO2Ehl0r/KGYhGyYUYE8tyiMLKpenoyaeI7tqVxrWBBMCu8ZXRb5o+agqV+QAdi+vOJNDqYG"
    "yRw1OA80y7S+wJ0+mCCiT3Y9c7tGCnkqY8nAfrPT/v0CEISvc5oF3esiiOM9eE3J+DW3F00oS96Xaxu6M/nHhexUt/Weup3GC052"
    "S5eWbHNtDRxyq0I8Vttt1PHTI2MsH627/HwBE1CKKhQCE8tYn5oleAp4ig2+5PJeniEqKlJ03Sf6cmpoc4Cefde5/nsBnUViS76r"
    "PmCRKGPp9RavNm8SU0HmMRH/kLjpZmO96HJavequ+S2rLEsdX+GUx/6EGoN4tuX5cDiZzOpPvDFkY1zr231ImacUZrnkFwbbZlYU"
    "U1964uJyfbWG4VBunJz1xg3vM4jyW5iT62z9J2Vfu7alB/jGe3EwgUsG6sKXz2VOsw4aCOGHgQjEt4S2b/g9wG/4rdrEOvkDbNHl"
    "6xrXgxHRN+EMj5OI85kv8zqtl03Z7X/rQB5wI8NFi64CJ0OKNQZEblEjroJCpFdGHdKvdWP0mK7q2WBvj2K5f8kb5AqXxtThkghD"
    "sA1bzr6EHOMdX73WOHp03Af2YnfjjvNRkI3yla434SwpN2NVChUundHdhGw/yGJ+XMjSgGx3BCX3W9oatHqcxVljihlbF1N9AEny"
    "aZ81/ubmwzuPgC/02YUzT1fycOcHFP23vuQbvmT6hDDSttDNB49u3n7cAJ/CiW/7xK/vv7AJH9y881Bqb4O4LmzCXp+ids5yRH1E"
    "U/6///ehb8xN2xhb/pNb929t3gwNueUTfl9K+OTmo5t2GNipVoCvSAcLtaQ3xKgYX8etrl5FSRUkM64rTSBnute3pHo5AUcIC9ja"
    "OiRqs3YmS5FkvY5rgQQyEmSxdjV686g/p0DkRSyu8guvGWE04SFe2P0EfnTjO16CaXEombEVRvqZZJI+eh/BfofUuWVtnLwUavzy"
    "1e6z7xnACNAb+An44/CdXr36I3+nXxl+uu9xYGzbVihbMSY1gQRTTk2hw7F0MdE5HyNKV0ckM4tnoYqHtFSgkZBNxHkubXu42Pb6"
    "eKHtdazhrjGmPhZj6tUUoFYPYlKWVEWtdGmNxlfXmZb1kM6qYeGIjyZE+NS0si5QAl/uqqPekTML32HpMbNjZFz9kR3q2Jn8qyd3"
    "VRNI7qu48p0eYWIegDelrpIrFzWXQOPnwNA4nOVwDKddccDv/wQw08k5EYXDOXgT/GbGW3RCXt3B+f4AMmh4Txujrs/oHFZyu5xl"
    "u8K5nBgp3y8c9zgHzIJ/iVTufcvVNC3JrvC6OiJkKyUDUh5yjv3Qw3BR5JPEMtZETsLZRnpcsmoz4KMVV7D8J7Q88MOlIVQdnGky"
    "AyGgzZF2m1qO+xWY6JNZSXF9voG47ulPm/JJ1M7HlTJnvQqD64m7tr6dlVpscBZpCBeEy+ICrhn5G/xh//IvoNp6uXIpwm0W42iF"
    "CutZo7oXa+0q00BgMeFi6zTFvP+NaEfcWjFH+NqW4se1ZuKxMh1hU+pMGLZiE5RF5O/XOVyVbRwqKv2S4wVPymUQ1yKjrEajCu0/"
    "hEKaw7+UrGZpZJ5Q5f9ArW3yMlyLVd60L475w0biKyvSRfG7F31YSYfuDnQSEkiMpC8xuBQ0+GhdR2j21hDooUL5LzQFknzWeUxq"
    "APKQFAPTZncQO7nAmBkLb1wgLACl3ZuYI9tMAqX3aWx5pVSuPBS/JhYGsFjQsSvNMRXFazkan1NBmrFj7P1g0GQUTw6aZ82Whrdv"
    "ZyJXIZoHFTFFJBkNeqW+0RsQWpllyqH/N4N2KpMwJysnIi1iHX2XS1o3BJ+tVEzyC9rg/Zlk+VlaYLK4Upga81i4O3G5HBezwbPz"
    "mtP3ITWRrhbpeJwyTGMr6oCevqLs/Y6ytoypuUQ7E7W+yAH2+4dAYgEF7cNrG1xy2ebc0QJRBUjXXPN5FTSvneLYvHHbNcJHZ0Sy"
    "rhVH8YGFqdS3B/3BkKKltcSiM2y/V9P+l8A74qQOi06oMV3cY3tWMUO9h6bcFRNf5akafzef6Jv5xNq4WtqLdds7vAQhZNPYB5OC"
    "bEPzbOfREyCl9vNiQEYFNLFT2vfiVJ+LYT0fd1OSSNd0ysJVppGnUmCQ/LJk8EBeA+70pGYxkKSIKfuwW3bj1Jn2DpeNVdXarF/E"
    "xgBX6A2ir3nst764nDQrWee8Xjl+GpY8O+Q3mSltNp7u7Qm2MrIrXk2EZc30ly9DlOCYbdY5Hlmzof1ee0SxcSfFgKGlNB5ZmyPJ"
    "rMM+HmKIu43m239svL/WaqxTWMQ+ATv1yno4lL4/nOxXW79vL+xoTW4Drh6QnfbcBU0l+0ZmYmcQnP3w+rl+FdNdeqaygiYx7xzP"
    "+jDlp+Rb9AS5pBrgw6l9BPkpSUx2g5k15q1hVJGuDew7SPou2u4PSbrXa+YtFMhrt8k/1Wnc1F7rloRmk8CFJP6h2dRCgVRUo7iS"
    "MnOZYTzNFIlQEct7BK8WXZ1ijJ82ml9g15fG40zshUduPKmuRsUJI5js/jqC9PX2LpqjYdDrPG1kGVBk0DGMZ2eL9ygrRfPZvOwl"
    "h5Uu7hnF0vAaXfUbDVko0IbCRn1kIZELtx4niXawLIKmkAvkeS1OAxyqlS85XfeuK/A93OxIqo5Qj0Jufo0bzq9aT7t8mk6yPbrZ"
    "wfKOzug+GckNGzVosMaAjpLOXMQ16ysxmrOXxHQA/0tBhBUpPR0st68nXCJeoEwyx/XTPCKiMFDvTefYgO8+6kgNnILPFyEOWFWR"
    "RIMue1NUUQBiTp87XXWRa2lxdd4SoTm9TqpBiEg0hyO1YWG1RBW1EucsL+g2La1gRBDmqDEe99KfI7iN0fwHRIuM5V9om04Kvbit"
    "7NBo7vBbqO+kDpvxzICEMOs6f8RXk1AyvtaZ5seRWOcxzg0/L4W5CakuiXLjWrqC1b8kzdSHejB+/2ut/q8khpymK32TpgrVHSDM"
    "R40rQGVCDPH2XkBwCdq/MLumtMzT65SLCLaOxnrRiQkuyIWGhwA/RFGslYommGdAvlZ9fNglCSqLvokjpE1OOqcemc13xNYiTOYq"
    "m9Sm47pDndq4tCuRwGVIi7za9yhAxbpPoWt2w2L0y+47mqHajWogFG6o6N7F02oR6SlRkArQZU3AdbVJ/Y49o9zbo8ZC3MLR/Kji"
    "Q8UGT6JWjoN0JHALA7TpUWQQmiW0HloubYsxXf3iohX78pDPaPupGz0F52A+y+2nCmpApGBa50HZLo0X8schWXpVJVfP8sxm6LlE"
    "tZtlmgiovci2RW12Scdjz0+J4uvG/Hjksnf4Q8vNgQdPXDJ/SXNhblb5IFoygZGbmwyXYdBXMbstWeEtJsDYUI4Az4/SBPigbi8d"
    "JMnqnA6kr7jJDphKUAlEomFnD+C8bbKvqC7g2O44Dejg6+Po1C/Y5zMFRGTbGNPxgiKWLHDm15hraJ7lXWIylgYENO73tEi8rD72"
    "PB6EhWMKfDzu7TLkxaLDmvrrfZETWUvMKb2PNgwsRQTr1RejfbWtppOr4DhbJpXSFIAMRoFXPDm/fAzzSDFXtwjb4mS3OF3P2tcQ"
    "9Vzp0EbaZvXEllPMn3JBB+AwueqYUgsSVd0REe876K1S/PLCpWgVxJXZzSiaLzNpXx0xh7m9tCYkYo8X8G5bizjswC6bnrik9aBv"
    "kjHk2J2LRvHXQ8kEylOL9aFXAEbohEhD+bTJzENxEJIHbe1GEqDNw1cFnCBcSLqJq87nSJFfGkJFjpID8m5ijHVJcaowUWHW6mOl"
    "emqyQlgZFfS8qJzZ7Ow6IoWsnNRMXhxxUuj0MofiXicxjbqAU8mH+WzEQ61u02IYR2BWAaa6cuviNY3b2XQyHG4sx/OQ+V0IUWXo"
    "8WWW3MLBXhfhji6M9JpcBU4lmgvQjN6vGncHDvbbjykqeCgnyuVUkyIcKYPacXmPLy3pW2mOFqIiJSagmR59ksNl92VJA3lnnyA5"
    "oD+wi9oP8HJstZVxaAiYiZt4iWFOE0uHiqwnhCWTsdBqq6pN9IfZA9YNG5rM/N6XCZ+IXuUzpYZatkHanZJ3jev4ZTmwA5exxAz6"
    "pBHE2AtzXFCL6vH0EufDxQ9K0p2AAsUtEEvA+aVyMTI3LZF34T7DqzB6S0vRQSRtkQhHqmZJb2Ye6pBJPMg1lwjEGuwZMgl+YV2I"
    "ye+DmOQa4i1yZrumtN6UhDp1u3GNTOC8LMZpiZFY0ONm+RX1+zobJ5TVUs4BKAXNUivgUOnqcHjZ1a1+tuBZExcvf8n2QC6cFPVA"
    "NEp/tpmoe5lFAxhZcj7jr1sCyy+B1ZbUI8aYO7L1K8oarVqHOB7UUgRT5SVoSbmL90fvTVS+SYu+oCR69efJpfBZSoU8vjzCi5YQ"
    "7/0KgnMlUjnJh4soOjlePApWPG1+I4B+DvnPmQWGSJSUxMiS2c5aWUQuTyXG4A/rZcv07ZISZajcoLMMQmXnUleJuo1UNdHdbI9n"
    "TsauxSaFvh5re15EaO3BhjNGikqjdES2DssxNmJEDSDIkiGTQdy4IJVPDeRGKBxq2FThsCyjzJtrvcHRgG87zLCbV/XC73gCnNbS"
    "D2paUakL4yX51cdCWwXqgAEHzEO6TkAYtqOEz/lghGH7kQ33OxZnvhPBmQccqDKg7kOSBQ0hbJyp/cw436cidhApKGhRFIB06A8P"
    "MwJjvJickIN+COFh/PEr+WOPTfEeOKPI1i0umcOBMLYuFZsLZAD54PjBYWQklUAqTJIrHSrjYgSyO6UofDnh+GaAMEBp9wvMHezy"
    "trGeQ9k0pFwIGblH05UQsstsGEGPe7HQFzxXQlIhLYhSx1CDiyTpyAVIBg3OYkARMpbretGsCmGR3jimcvnGnTSSOo9HwZWhCCAO"
    "Re3sc2MI4rGx/Wrn8cs4XkuETJAOKz4iZwapsUgsVR8Aq3CqGXyTnw1plywLhSUsPP5yFBNAU7Va5WYtaRypMQsfA8cNAFFramo+"
    "Im6/57bN1csuQZmXHO6fYNsbvOHNsouC93xhbVEtMzbOgdEv/oaaTEXofJ4oBaYzd80xst4/FwswWkZ3r6aRtOwiy5y1zfZjzvjd"
    "el7pYQnYY8Ue8szIXuLFL4CuiQ3AQ6BYu9txrghl+B7nVfReR11lpKKQT0v0C5UQvN6tRhaoMB3iRAjCA5EWov+QFdv8HYV7wZLg"
    "2D1iapjz8cnhgfpDMsRzm8zTJvoMSqbmj4tjC7LcjqwppvOLUmBBoVsVftT6rF/xazHBjBoatwTEMCJBDydTCnp02M2qZMfiGaZ0"
    "OC5OORp+efNqHolm9aLM31Dki3xMXQ1XZcfl8dWthis001EKG+MCqzCAK76rO66ZLhdK6AcSItKJ77YLXec0btAE0vRSeJ8DjB8+"
    "Ykwlxnzzh90HbbGYaXH8n7ELKEUeHwDp7WQ7tC7P2GOVxCAwFyMtoOxrCK+AdUuuaMSkilgky4+IK8/yQ7zA+BAH1dE5MUxoyubH"
    "zU866vGvgPg1XLz8D3ZRvLjXFcE29tD1gM6wDs2aMCnNNm9nryha3eb1zdtdlwlJXhX5R7I2HTCCM/DW8kz1bHTPDzVKC/Yog6sa"
    "9qh0N4WRKqCt4P5M5t8fBfGIKz/GPt559hJyKAI9orjdiKw4yi/gb5rBWYTu+Az2T3M17vd7zJRIKtAHiqow5vBVHXdhuSie5/PY"
    "XylcTC6KF8VRk9y7Jx/dzWSkFxP+hKU8Kt1J5u5GMlp4IZm30ikm2G5XrsB+LOaXeWNdBF5ZnMFwj6t6OrFtpsJz9mjg0SS22Zow"
    "asrPQAIBh9BlzVr2Oi+m+7RYLmjSiIDqR5KPzYWGFrqC9y+UP21RG8mMU7O/YQvnAm+Qh/wdCRvF5aQyODNl+Z0z6BweglfGd9ou"
    "VOgx8K1NbY4JlnzZ57d5jyM5vbcwujIJaTg1hjWn/0dL+JRZIR4UeOliTFm48Mtf/hq++NsBvv3yl3+DI56gvoHBRToeQ5Yz23b8"
    "sX9xn0xol1y7c3YUaNmMLyeUdUm2Rfninod7vQveRsdmeXvR0dnFPgmHopK5CgngXZ+HjcaQ7LR5GjqV3bry6WjW8ifjmh2I8G19"
    "uYwM8ykBm0i8Pd3jQBGkxTEYOxh42vRx/lY8AVTfG4LCW1nuIbGIkwVgp1XHEvZ5Mg8218OT2QrVRvP3VtcLxAtSgv562T8LvzaX"
    "hphKoXJLo36YVh359AD1X7m5OGTxjTmsrSoxdBTQhn+jV69lwuNYgr7wnDWCFUtVk78e+lcHlSEJWt4u3DArF8UqQcKITnrdwUXB"
    "8QwvlwUXit3+/HIBhmiKq/omT7aNpsd08bIK4BM70jh+TpIzeVKefa5vidE2HxXrDg/i54WqO7tUIgRehafHkJSatp/3ki3LwUBx"
    "rRHqfUBW9P5Msw4xh/1U2fQ+VfaplDeUlnI8mkICPc/1hNAU7gYF4XKnUaq6Uhud0YnKfpjC6JrpZrNaLCqT4JVncE4OldQzcSuN"
    "n+HxYr2Z5WK+nzSFotulBFJ9NxxfXg0fuAtKwSJOJQJ7dJ3kPpQIvtO4+nJccL+StuiLiIcYm5TpUN3i1ZaxWppa1sU/bT3NunSQ"
    "6rmWNLAP6nhLotxGjlTWWsw9TDr9QjDbMqCNsjJ8eum8Z8p2dDIJuyKHIrBv6BJzMJcwH7P/n7p33Y3ryNIF//sptrK7WpmlZIqk"
    "LNlOmhJ0tXVKtxLpclXTbCLJTJJpMi/KnRQpuwX0r8EBZjAYnMLBAQY9c15h/s3/mTepJziPMOtba0XEitixM5OyqoExDCr33nGP"
    "FSvWfQ3AEpSB1iJu+xAgu7FO3tJ31gtS2TQ8K83+CC5SbjSE2k4WNrxMLx6t0adfA4Xb0FjBzuZH9IbdgOm+db87oOQPFBorABtd"
    "bgkAfjS2e+EKCQNfFbvLGeIZJIjcz/R6TUXcmBIgn5ZebuwXHfRD5RCPOYCGL7BpXXX9wUYUqcsJw6ieac/Zuvy3GeugukN4xrSN"
    "HkASxSgW7AaSKVgMLTiIapzwNqEuWQiEJL4UmxMsA9lNSu7vsndMZxyZiUs3cM8vGnMbyxZlmKQt+wpUWxL0M9znS7B3FsItgo7Z"
    "b5mkHNcu7wSTxre5Qye1ZyEFYobxWcZ10xtXpRrsxHOE66HCpyf8N3PA6PiNuHTBFXHvwT/t87vtjZ8Ob3dwczbhhI3J0XogKWoL"
    "qeJiLd/8DeWuGXhlNiDPNswyCeIvf3WxElwsPA7GpcEv4Q3pe0KwUeXDkt5DGL0mxtrSwTb/6V//sXXbnhJy206CZR7Cu0bT9H40"
    "8fjQjgvIZ/qjnFin7AXBWyxmiB9jrrxMvGD4eYkPjCtzTX1lOUeywyaiAYlrbyHuvT0VjxO3gGzbhDV6fRcb7k5xODzR3BcUhZvE"
    "w9v83r0RFtvfznNNp5hGH9qKvi4aN49Oiz/kcZfLmFutUs6jRNMufZTtOIlXIsaVem9QEqnjNKtwLDsRgWVFesJhdBK+MBKo6LqL"
    "3HKeZsOmaZZnUW5COns9mMEzXOKjyt4YEZtL8DpqZo+7KppmJ4Z1OUK412rGlfh1he8SFaWgFexZvVfekYc9Ar3+ZFD6JGSEi0qi"
    "zh8oY4/IocTPl2clW0IeksqN3hVHM0JJa+QETWTkBQlKW8HRV3AImf+TF+8+i6kOL0q6QrB6ZFuazDi4J1euITMRvoh6/BvSKkJm"
    "DXZ7prz16CZzAbEPeGUs88qCf2wZ3U/tJVCd04TYHIaCdsF8TteS8NVpGruTj789s1tGAR8dC6+Any/Wvs93Lg6rIgavd3dp76ww"
    "LSQ++zSlOuo7uZ1oLyNRHqNXeywxLrJDGFSH6b4Ica7iv1lF9GeMMAC7Evcvc0aq4SCtXzMvZgQEKovl2KAUuqoDIMdkjwyLTvOe"
    "qg/y3/79rzzfaX45pznFL6/PtKP55Eqbd868FQcKzvBBJINP3RE0gNSEW15t4b004d52NYTtVFh2Ge5/037kVfAoqVHHa34EskEy"
    "ukpKT8JOfBwsWLSQcyx90ILxYubSHZD5yv3/8d//l/8tF6BvftWw0Z6POokdCO7RSKHtewq0wr+czufT8kH3p9s/3RaSwcT1va1U"
    "BK/eEQkeyrlbOv4NfJzTsUvRWMVeHU2Tt4ptCPjG11ndlK0ScIG3e9dAFe8mRAdJpEU0lXRk+47tV4olOmXkoHbb1LeJ28wuOYe5"
    "t2xUFhRK5zALKdjxVrO+aYnqLiH4+L//V69UjpKbASlOxoQXm38fXewngewi25EqzP71f14BZsulMFvWYoRPtvdA6YkGszwiMwWy"
    "7po5uAnAssjQxdu4FK9e/1hr5+K2MrXXLRGyEPEb2oyKjb0QnpYaDkhwYlF7GJsA7E7b8VfYGtZAWOYqlqi4YVevUsr3o2rvpmxx"
    "IDKVZON0efjlVwiXnBauEmhefKzwRxfIaFgOELhics7xUbyTVTBZjGggMTZh8xiQQOipK/zjKi4ZrwVP+bvRXIvONyADZC3DZsvp"
    "cxa4RQMZvLcWTDTxy3BLTETmc9HeWy0jh72GkhHzYx0j9Osaagm8j6qPO6jc87Snk8PRUS1GF4qOixki6zobAZa1SL/N6WS6RoM/"
    "hA6aLjxa62NomVmrJesjKn1AE4lPZmdKAbcAZrs9itAjjlWqXWOSBKDV7HQ6bQyi1YmBSOrEDqIm0eIUqTw4dGI3jirFcryuBIyK"
    "06PG7bv+JdcyYWYZRcb6dSVyOjs+schiuq3HUVCZ2Oa+JM4yg9LHZTkCEVf9UuK3yFTpeBvYxHnOAifBgTMdkHqgpjxQek2CTBuz"
    "5yXk5Hqi8cKrIACQuEezDkc+ipQCdgP4e1h4+jWeSLORl1ce8mtTEPpxYkj+nEh0KiqylYg1gxkPX7QcCAbvuorhVFAkSC8xjWpX"
    "pEyLUSEvAUvdGk5+ORfp46fEKFIUCbpYjLu6RFcXHyPu++a3p3fuv1Kk/e1terA38vFwcN73wRGIad2WAbER0X1WoDBTynGZWcxO"
    "P4gv8pEDrBM+uAU1c/VtIOWOXDrbja/pfmd673RyTgzUdoMiX3SK7wZjlsHTGTsiZ5HiyeCIJW6NStztm6uMnK3R1NwMpJIfqbgw"
    "heFJwYqh2lOYqJGEnzKIO0StinRKljFuWeM1R+l8FrLpWsZrD8X8arn5WjVAgSxDJrWJWVsQacvNm2PDZizpdxOyq+N4aAwqE2tc"
    "uqw5T/rBNw75Su4/oh8pyZq4tznEfM3zY4/G47qjutpZQXXKNk8ZFZ9DD0W/SH6w9HT4WpnzsPHNZmfj3tede+uU+Guj+/VX9+6S"
    "mfqUEigwn0vjgAzkU04HejUHmzA+mcrPmI9YacSVA30ve6DFiu0l3fgXoyXDJIaAJUumk108338m9jOCeZVIIOTLiS4dxfGnN6+w"
    "a/jJSEmdsRd2uBJkR8MhAL+PMa0MyOm5QCt8MATQ/s4H4hkhiWsaX3Cd5+OMVjB88YEGTVdip3rdzrI0bNX2dSs55U4i9dv7Mu2K"
    "AHrlANjQvwxi8TSCBbtwD1vpPjwff0ok4mMXhJjNYUElhicKbaaixeOq7eLMeTyh77ccRtNRSbN+Z+IiT+Y0huwv5TX1rG5C0f+0"
    "8/oV6ZOQmINakNh/qVrHSfZ3YWLGbJJoERO6h780vY4RLbcymlFNQopZk1chFDM9YfiYTBtJY2skgiFhDYKL9lkWDQuzvuOrWq2g"
    "5HF6nkCIKz/HiKphMRVFxD2n4HGNKEVhlVCXGTt+QBwfXUBSHky9WjPvGF9ZgMrN5s9e/j+a4NDwal0xyoZKCzkG2RSQABURkcnn"
    "bDJWTg1IVLuo9stXU0AH6roma63i4lA4sTf3hcPKGJWDrwW8GtmpWamRl9t/UaeoECZdrMsb4qc375Fr62L+yHPpz0dqcn5NPl3F"
    "7eXZkEKxsjio7ST2+gqF9beRC1r+PuT7DrKPmRB3JpPK9YBIWCF/1okE6z8s4aZN2r3kgrA48doRZOYmgkywlKgEk5E7a7/RkiEH"
    "LWDVCb7PDquZFujDvg0FRM9hI8ncmOxeSbZDRvXMcAYYuoZSSz1zlNOmp1xkGx5Jo1UTWnSJ42uk7Mp7wdYrJj8NCuIzFBa6PM2v"
    "M0YaLXR5Kl144CxP8+uCmrTFvw3fcezncX5o2LhoaEfj+Mo6khCKIh3M6GBThuzKbNkVYzNOEjfOzw8tyhbi2jXX01HLXAEiZG+L"
    "VrTtZFGfbeuS8/UPjs9qxSsxFlNHJ0+wOLlD8xqF88HUg7CK/u7+bqjeYN56psctZi/oOmQ8ZiPsX42wqq2R5N2oogQFqyFqJ7io"
    "kVmJz9qKgtXfKFotPuOBrO6qvxMBvNVP1R0Hq+l2PL2zdcspUgZyENy4kW+vrZmOwp0M1isGFPRiiTwYsg4Do9sualnWDOQgK1Jk"
    "mOvYvy3+tMjwOrUf0euoh5BmNMkHXgbcNcmTPtnCgde2CqBTC6B1kykaVaWiqBG3orrxbK3O+vlcxeFl99r661TXH2mcEw1zko0b"
    "I9DkJFXCTiGqVUv2mUHG7Z5MWoHgcUhzUR84AHbKSlxPO17svvw85iXAtVsmBuIZGPSAV0NxXYe0IhNMeCTniSsOYDjosGX5Ngd7"
    "JETFLI55iVApMO51IfxGmLywiOk7ykmlylamwQZku8Ai3CeD4x4xcVgNEwnQ8fYhwnkUKOJaZCKjjWqUwX+IIx+0quyrXmFkZEES"
    "WML8ePTZUPkOaDKyyYmjuzSWZggoAobNPdiwFZYb8fcgm7Hxbedg3I6s7rbDdNZ6ZXLjORDOE4t6p+24iBI8qZ8aLku2q0zH+adG"
    "HBFMD5DxeV0hSpjzG14Yi83El/is8STh+14bUDKkUDys1BNytC0Cg9r8iEJ7toG+uZVckd5RlEqutOFR6kT2MYUoY1B1sxKCauxc"
    "8cz2QMVD4vQJnA3HXxmHmRQROTuwyNeo+HwK6lRFLYAXCKqfGovoqNU4XxcxQmpBr1HlhTupPCBy0/4E2isL5oe5jA+55TY+gB+D"
    "mtNvogawyFLbHlURkTquoCvgpDInBVkR89RvvY4p3vz2ymhoCVb5FHSSX7u+C2hh9dNpAIMbxpqjGtxADl4SG2pVjsTz90sOSb5r"
    "1Worzgaqlvb6hiuqwcifhpMTekLDOVwrwMQXVX4wExXCsweaD6wSykMzu5m0N19UWUeH+xYyj5UB1Hi45TLofPFp3CZPahVTHc9b"
    "ZjChmKkk1rWw/mJd8AL5YA7NrYjkrn/0Vk92k9z6IRpIvb7o76SlEAWjVCajNFZT1Ost+GkF3QVsrmP1hUjVrAZD2qrTYjhwXqLH"
    "EEIUYTXQHlZZ1Bg8rUiBtiqWqgqxMfQlV3kuoktyuXkZdxW8u8XnkXCTVFYu/JYF/AIZIsuCbdonsCqSUAnQ1UqskU6jIgu3ePQT"
    "b/z8cajuSyoud2CREZmbgI29i/6Q7LxViaROQrJmomxRxzDjPDw+enjRfwZFfBynr5wdCdI9pu87s6OAcCfsWEefcSmSKdR4ECI1"
    "9FxbS7yCJuOWrfOGYIDrXa/a95PyetUWZLXoUHtrV3c2s7ksWKq/JAalXxFuJDHfCou4AIdFmxE7edPgfmSeud9MfLxthFnt6A0n"
    "4/b3qKS1vv3T+HZuauc28s25XrrCoJMxfHOvt/bL/q2f+r9v3R4qn0RZodHvHhIDcvBIEgI97uGqqObLcjncqHw1w1RvdsbTHceT"
    "Asdl57s8IUlPWjFZSajDhWmhMoF5xFvtci/LpsHntbWf21W/2AuyA4SJuqtNR/xpZFOgeNoUnJNjNOhgcCAygip8zXwy9BKaUYME"
    "HVoeXT91Ua8oCOjVYEbRhJ6/cWJWl2ZgFappaUdkueASiHJPxGwSzU75Qy+B3iZjOiAN20om+mSjUeOIx1hyDYZyDzBvTjWaCdMn"
    "a4J0pLii6kp5MJj55VVOapkN7I1ZR+JOLVkLHzAjvav5sBCltzM84WJTBsWquGBqxAUkjz0kNCV2xkQP8fP9Yu2b9Uws5yUDoxsY"
    "0ZLOObCn/NJUje6a9WMyOV2A7sbEhpFPEjmxDPAvYZsZrnW5xN2UTERBIWjFf0kNupEemIJckzs1BQt7zMYCdHVfMrFEFNDFmH+G"
    "S3whqPhxxhaP0zRadskrvWANv6hkmsraTzmcEgwnpx2OfxDCMkq62PA5OMlIyE0aiUlZRY8m7ZS6n0RuI4VpR4TXfZGyWpeg4G4S"
    "D8qL85s8122duzRzWHyLJGybX3EaTmS6nYuPUp9EGZNndHr7zXVppf8o9n4KASQNPRUnoirie2IZE7IEZJNwKp/MmsSg9FllknJ1"
    "1YskJa5L/S0lrodluBQWkQMpqjg3qMIRA3FawJkEBeI+auqvTE04q+MmJ5yv0hMsoAEIxok8MQSbS0rG4jIc8FfODSA1nfmRBMkn"
    "9ybjnNYflDDYnBQ/w10Eb6hOPSklyZ/nCqE/jR2MViA06CcI0BD1nZSEv/2un1zoVc+NvoZzfEQA1F7xVHFJ2PeEDECF2pvfeYjF"
    "lz85qbwf1JEAmfb0gue0PBOJ3iQ61MVClugexzKssWHjZ7rIEa6i/C1XOSYah5i1Dmu0UGvQ4t1/9bp4+N3TV7uKdgtvH+/Ca+Uv"
    "+yuJqY1BttmshDSF0wvrccwZRa86bkU92r7qTEqvqMSDx+q8iFzoqsO/D1QX2w7X7+M3P2gC5qMgKn7QiG4GsixhD3e8+p2WnVMk"
    "XX9RPrBl+QvX/r8eM7mgOTnwfjCj5OuzgR+3iGnVP6whmUMQBwMusi+Gh7PB971Zn8KhD7wVJwu4e3PH77fMVN4+fNnV2VLqZBoz"
    "RR46OeSh3Dbv5xNq3n347pHoHFwVP81Ww1vc0EhPCOnUB1bgCCKCqRg5Nb5zi3rSSZXmzRPtZTusHUdfPokWuSVF61b5pLrKjTil"
    "PQ2aTtrZglGfpaOmHPdn3PqZH3VXn4+JGDNLhkeXFPQsXdBGNA4cIR4KmelTnL6owx0OmVM641jCCT4CQagS6Mtm9aVPNWM+1Xu2"
    "lH5ebQ2uDqSxleb1sKlqknmQwuUomQTZACJTd+mDjZo5cHFLIDchf3oDgpbvqWmmbivxebN9cVwwOdWwPILLA7KiuxMDDC5fPbns"
    "e4CqWkIUlUYwbBonczSOh8VS5ofcir4gc5SL+YQu+uERE6djFrfxfkiJA5/2Z00nbt/zOtqwZ0njEGWSgy/VpVUgr0+ZSyTz5Bqd"
    "w97cuzK/eVzAW4tCus4GLtKzbzMESjNTXY6+yVTmPqPu4vUfFHv/NLZO96WhDpZSqyteF659K0q0jvyfSspqiChA4CtNIbS3H8md"
    "8CkneLpMpE5c5g0g+bpipzNLKEbUn4m70BlcDTT0ghDGhJcuJS9UVt50WRMNBSN8w3YkiZIA2bjo2zOmZxMaKh5Vm+cerUtI6KXN"
    "J9ylX9/FrPmNY2Go4kVwya6PJcDQ2kbGM2+aCWhQz3diOIazNEzl5d40FegZHpMauJlJPTxNUgEsCkbvFuizyr1Wlmy53peJtj6B"
    "wK2TcS3uso4G/v8NubtshrWiK22FSVl3Ya6wR6z2IrR+imw0Y7nc5DZLr7jq1VA0NzqUKX7OIf4zmi+LBaORdcpzmIlYRenCUYbj"
    "bjMwp7e4C3PkumIAoOX3u+elWpL/opTw2BzXoHd+SUQMmuoUVsaziFjyHTkayBF9YZCRsCxCh8uYx6KCX1eQ0yxcxM8lqImmUS+i"
    "j4fvKsfXWn3tRJkHO9UEBlrVBYrHqNfGZ5Ukod2FoiS1v8jKklAZ8gURN4m9jr0aQitW3LSMDvi7yJuS+qtQEXyX0tQ+TbAkeQQX"
    "ED91gqLcKcmqcBHW8f2QlB0mkid9+RNeSbLmrobmnFPWtpl7mA56iMcHaQDR4LirRYEcRUp8iB4k1HyUhq4ZZYFc0T3Fp653HigC"
    "bP3EPlWGzqW5rHvBAxZa0r8TIXsjUirvIuZFBUn0DQ/K6xbVeTQ8qST8sfmrSN9LYTi9y7NYNEZBp6Sdl8MroVcWKH/7He7/IFEC"
    "m1bqgzPy9GwgfKv13bXU6tE5RUhFmj7iG5puuRgALMVjFhume0n3EjKyYu/SF6WrVlykOLtdQ1AQQC2jG4ZiSBf6SW0J+7PepYDn"
    "bEHkFJnRJ14b8XC2o+FACp1drmitYf0wmJttwB61g4JagIIoZ2RyJIJ5Y3O9EvfID8nO+DOeR7OVVYNgRiZ8fATZqPxwOi+NKkz6"
    "a7OebZvTU1KK3kuL91UZltWaBXUj7g86oP8qLh3seWESsFrT5ylEfWa3+za0L430BdnTn+Ptls1Ej1FYoKJn41l9G0rG4Xlf6frz"
    "ixFRRxAKqDyAbLY+FByOjsPmkgmWs4OKkBH9tR49JdJl5vAJf3Dat3Ub7u0+Kcji580v4+c79+LnL7+On+/59iyKqkd2MshbNRtU"
    "VVQmU6HFcnrKrJYyCjrSP6TQff/2V038FmcwJMqLAnbQqIeIc4egdmlevSiQ3KnPdnk4IYZy1EXfBBqgX6FbPBocADBoCL/zMQcp"
    "SY1em2zCpRnbfGkUhurxvg9MZ/unhs8nF/0Do9OtRLc7LVCkfmTaQDKs3cmE6ynrKMNyfVXGpJx1tDK3F2WgNDrhasGzD7agU+Nm"
    "MvNlVK7CEQFuqnKbaeLbOtFMvh4E4yDONzsKS3sWlBxWuNnYv+nIUyqT3gZMXL5HB1hl6JOJHp2emZuKyYc9bi7yfb1BpQh/ofJ9"
    "qn3WeY9HoLI1PM2Rg/oupdmtb42prPddNEGoost1P9qBMWRTKRp3Gri6I1AfFNh47DDsIOI8HMIphNSHZmNtbXQK+yD+ToQ+3R7f"
    "D9i6gfZqehVayHQyBCnBTZ5KlW2M1SvcN3i/f9dY0MKhb0HgGUQX4YwjlpVjzdLGaPE2pletRoQK1RCE76pSrpKWW0OTzktGEPm1"
    "KWSIlH2+YKC08ZlMWBpwQ+0NSLC88/wFyWWd6YHVnRBq8q+NrcLa3/7z/1mxVNiI7upiEbFBmdnBrZN/j1q/qBMgHXJYm1MPHKuD"
    "enB6PS5Bai7e8TLoodnEiQzM3O3+aEKxRymOV6RySIJmwgQBmY/afMZ7PDaONtLr9Hy+XGaKfZxYspYTkT999WY4p5zdF+izw4Ft"
    "XZ5FdJog1kYVscKmgxVuLGPwZLAWYYDYUOOPMkqYXMW53GOCMxsJzmQTkhDA2PWHFNU+DPLDc5p/KVe7E1JGBVtGbfPxiwqBnuPB"
    "ia+u8PkRUyN+GIsI9Mh4xPMUq0YKyhHp6cC9wb4Qty3m9l4CtPC0lXKa74ez+QXZUzHwdYtHg1PERCGk9uc7m6QMfTnsk5TtJf2m"
    "xCjEtZLQdUTiAfqnpFit+Hco9sMhCQ7MKTiC4cXJaXH7CrIi5CRKjY65uSeHEGn/ytL3l5QMgmiUq+Z6W38T1G/QErSCkcgxMPl6"
    "5y7t8jFlSf9ynbDRHZDX+mHTffkaX+6aL+v3/LeNe/j4lXykRrgsm75VxrfLNtYqzjl22CTkcAdO2RJa/ZClT25OfsSKbL7+pvON"
    "xTZNNhajYX2Jt7cCNMdIiIeE5v/88uDFw788fbvDV9LR6Ua3qCP+SZosx55sihtgZq46Y4xh494WGCmq+9U1K9/XusqoXq1SnYo1"
    "xMwgvDu+avAQyOJvlSaoWMN3O5qv1C0Vq3RLoZgm0nH/qLdKI1QM5eWq19XfefzwxVOg+73GxjodzA3iivYad+nXeufrr+7y0zo/"
    "6YN8Iqjjpw35Jg+b8nBHS96RRy35pTxtuEbv6rN+BvzQ8/6+G9vVaJk8SFw19EPvsOuTV1yNXvQ+DDgzIUEF5HwqL6JykzOkqMFP"
    "k8sAsfNEsIToqecqYyJx1q78JD72RHoqfIaYGx5092SoJKc83GfQ8o8iLSlJ1GhfbsuwItEVSVQIU/Hd109i2sZJ06+Ub7mi4oF1"
    "6bO4ge0rFwT2VsqdkabGgO0WEfpTJTkwoDhYkKJZEeadzRqc2IgC/TG9/z/++//6vyONMffEkb4zscFHV2sIM3hTrjpagAMS7M9p"
    "+P5GP59MzuSmc1YJWlA0+1RMBo/PMnz6wWhavA5K2s6TE/V8zRSViUZh4w33UEnC4i+b/zjRokKNlyzqcz+kL/LvvGDRgxpAPX41"
    "OQuqBH0F0FcRpb7hIxBrwK9Gy0WUQuWZKo8m/Q+LRJQS4BzOZs4WHltnpJTSTF5X1tCvmh6z8jUMo140SbOieCXhYIbXeYGllJ+7"
    "7Y9O9DyzDxqrMGCj+XJvjz093MAl13PxcCEv23mNBzfZEKPTeWJyaqAKiOoJSe2id7mVqJXcumVJBbcBlFVua7ZmgdjWV6uR2jLY"
    "XVdqawWkvgM/dSZnnVVdTj67KmzXW7YIkqmCTAgokfOjywxahbqVtbS7EIt0Ze9yEt1NkejeIdFBNufO1ejx/NyGXLtxoxlyTznk"
    "jfg1HHS+b+5ClxTRPAobmbzTRtLo71cjhDScNjWLonbftECqzDmx6lRwVSTswrqorixIktPuXyAyb1JZPQzEDIzxoJCV+IV7P5QA"
    "6yZWYfyxK5Y+6QyPZtKBjSrJyaiO6CCTGrjgqXUhQ0DI4F7pgvDyjdfcWPuqXXx9CxfFmIxcST3e+sIGaSNrWqrITDoxIkfnEEcf"
    "Ycii0/mas/iIaWvxT8VXkgQGPAZ/QaNiyjoZN1omMU6OSLkakax4xiJB9GMTqLgjEZbUCVxDlpCIxqUUbyz/ePnw+SsM4Crx7Dis"
    "eINIE0s2xG9FtrMXb6sJZeooA4VNJt2uaGHn54voNywNit8UsMn0Xcgv173zmLkyguorI6jGOw882XjL1OXxL7FEmzeIhfmo7riA"
    "RJA+iiKiM+UWS4hZnIYG4NvAIt/fExiur0OUtvn1FOMpNr6ETO2+lFrfr9j1xYHRF8RDxyz6vGq0wp5CRAqoeJlGx9l1iglhoZHJ"
    "8qWPCE+cvoc128SZbzfI0yl616M6G+txlp8sGLthC0kNvYAZ/BHlWRc1QUWaTV9HjhBO2TU/U1UyNKqS7tr1ivUWi0JdYwREKvg1"
    "HGXXsLr6zkBFjeZe/rD7NAmOnTsvesnGZFTfheAMSGt+zvc/XzpVVV27UFQvBk0B6xvaLy/YnBmBpmduWLIpAs8bXsSZSjYlJlxF"
    "sklrQUMgxki89fNcEhZsViV2VQiIL8ZOfyYm5auITA0Bx6So5zitJkMpjPKINZVYWae1pIGDC0qfU61awrz4yyyn7oxVl4HGsYq5"
    "iPIxCsgVeQdGYMy8ybHxow7JlernYZRQtbeXHsYhr6dbI2BnyoBkkbPePpnMTdwCkA2WathSO7u1TXungEdu+IMW58a6nXFyXJbK"
    "DDak7HvoT7JmWJMtW+EIv2URSu4QV9RpnLEqS/M2g46AZOwqTtAMHnztRoQLInrMKUx2YU7HiCJ6YHg/9oacmEScXvyhie6Lag4u"
    "p+TTgEj2IFCOmwErWIAv3OnKSnJabb6JK4VXkNXhArceIHoCNwM7g5PqTpw9jRieSwWHZloLj6HoGa8cE64U3sIjuZmcSSbXHQom"
    "KVfqE3xGmar/LEpQ3HVjhJJ6YJ/oaNBtev5icDynDTM+wukJ37z+ERfpUvISSyR5HXQIDHK8cAvWqkqkJeTHYs00LkjajnPfH55+"
    "U3816uqibm23ZSvSsOxVgKmKDK4qjt5zt6O6Cala21GpexHpeZVRbJfzVK+tCmRRY1aUnUzrFEMbf46jbsxjvMwWMxxX8CrWdoJB"
    "zStU1umpyaVvFfdIKXeb/kIpQtys6QwC91SzTB0lrtykWUY5q9C9Stzir9QtnlO9klZrqsxJthCrSE4n80aUUbQw+QYw4dMBi+Ka"
    "RjK3d+V1zTSy+yCC2qxU4rIPIpGdK4thMAUaL/GxG1irZl+O+15lnujxj6GwM4u4qH4keQpUNA28wSMPClEsRlAsGe3Q0p4yGnOj"
    "1UoAMQuHTsw24jiXoH1Z1tTBLxGRecdchpm6kCpck87CKDfxKTwr6GZ1HdCc0axKo5FAKJ5ptQ+uZ7rJFhr3qIRuudfkVdIuB0O0"
    "4ZjWSWzhhuMQUA3X6xvhsR2Iem28ylnbnnYgEv4EeSe5TwrkjWzalLVuAncruJOAE+jCH80J4tE63e/ncuezGxv5rjUjRwak25b3"
    "U6+fYGsNGTHncED4DZ/zy0mQbsw6QXVAFJK9LSjrz4vXr/9QvH714i+gqwqXUROeEhR+bKxD9ORFh7T05IMAi4Ahsh/CS4GYr4f8"
    "xnXjOQCrSwF/BhWJa+kncrFh68fiHMZ9pQReJJQ9pcQJNJWbfioqL3sg6Z2pA1LE0Oj0dZOKw3pPZm/zvRuFCfDAGnQllK9wjIrF"
    "9JQzjWgRu8dwjjSzZi6mEwKbOBuJx7p3I9plS7K1wS+tPaVc89hwWsHhG2JeeG68qOiK06FILBv1z/A6G9YxyfSgnBFCD7kBBx9u"
    "+rfF5Sniv/WiBXbB5jvGvMHKYUhh1zykG60NkHEXCl54XYhVjcgNxiW5zJSJPfq7tTijpOp56mTORp5MECvyaQjlqYvleSN5YK1U"
    "g6Pvt6pOShJGsZIxPXaXm9Xa516Nvps0WTJHOlA66VCKskCDUPUYClZYTHiZpMoj2UnMwY9NXcrnt4ndVThrtfXcU3mKEE8kRY+v"
    "XM0YBlgKJrvlWU1wQfpCp4J6HdmhsmHg4SzHebGPcBbxdBG1evYB50LP6WxCB/mU1BdIxNqJHasuJ+OfEH0QCOsErMAFpcA6R8K2"
    "go1RKgjAJ9kNLvlhPYORIcOmt/wY84ucvN8q7bwjKKv7ZV+iGHpWxyLuazTuapDPYyY/a/yWDHxBZeGE9u53ZzygeAI6/HqNotU7"
    "Zsfgon8atUgEuFlAfcYxKYnAoaWMzneguHH8TTYBur0a7OHTLaRaj53FmWIkIx4qbEx1fs+GXLfpLxYYzWfG8BLOYdJWeihIvEdM"
    "Ku6IUg8JtmhLrjO+TZD6SUO04jyQ0eeQmz2ZAErDiRAQhV19MRJ7bW9EJKNeYE/E09i8IxPZvBPpkIVGVOvP40j/694G4RqdLmiD"
    "jDn8p7EMlmEwWaUlncUnEaGfRhKanB/hkLA9jXKpsPXgZcjq38PnWJeWQ1e5KjYfRgTKlb2pHs0W1FreXcS5W6SKucloRH5ooh+L"
    "fL8rPbQ50IrVqIWdqViCbdXqd82KbS2Z8zJIa4Yd8UrIe+v4z2vk6ZpqvHSODLyxD3Af71DQBCtCi5RKLEbDyTIlDEy4mF1cylA3"
    "vmHUscZyap9ZVQzHCD2HqhZg99pVgQm3Ynxry8lGCOU1nCmXOlI6YwOhhw5bauewyIrA2nt6jFAdEPvaDGb1KTcYSPsLx3YcfDyP"
    "xXTAqaFhDTzoaB+cFUet4ijCSEMScqisFCKv9VZdsLHjfn6mx2AN07NC01gPpyps3n27eQ8yODfhyvm0reePWyZTyBchqjINF5hR"
    "pv2YeAmKJhTW4Xk/CqvM17re/H3DO9Je0TyJicPiHvc1JPivhXa8w3KnLl/KnoU0UkK2ygs364CKHtP19mEdWR3F1P8vWCl6TZfU"
    "aVc6Nx4AUBC22TWpr0Z4QsdcA6pQuR6qjOkIBpy3rsI7vkHpRDX9wGlw/c4HFreQsL7f4VFGsbo4F568bzmyoN/hpaClXBc7tQ+w"
    "vvWN4kr2F/eX6yh42tL4bURCoK0y8GhCPZDOC7QAhW8bTZlE4KTlTH/OJxewc/crFmvXTp4mQWdXWo14f8W2rN+JwgI7/3iFnNxi"
    "6E3EyxHjrWUbejGFHMONf3VAIEb4iNIDXq/uwkxAvwUtVbEMdTnlA/OQVImXP5AFBxFr/PstzkJ4fEID6pJEUR8h9pXHN0Qhc711"
    "+e0KEq26NxD3ICeNHUxXwyWfjv4+G/bLI7+IymbfGVo9MmZXkrZVT5FQld1Ai+BpAbEW00zMVd1VemMVHLQkbsFoIeyI0LE8Wlio"
    "jLIujmJ1ruzcKL9xo/zGcWDzG1aSCdEQsbUlyzJbgT4lYmvCgsGXkIYO5xycrfHDeOQeSQ4YCpiPGjNvCUWW0Fr5lgIHXU9nLWP4"
    "0FAX7X+sp8IyhnFEeLU8q+2Dq5vkKuVRvBukJC5ulUf53SixG2MARGSuptrpWju1ctNGbdtURfQwslJrmcw2W1VhSUN0uZDDoS+m"
    "a18gh4Mos3WXVEWdKqi9b9F4lN851H/KnCqfa1ltFu0RlzpX+QrJeaUzJ41RwW8HzWE8OkQxc6OCn7bvUrNg+x6SOtft9ywkADOC"
    "B5Gk5cx3q6DhTSPRBeiBWG4RhWYZjikA0rXdrly67BKCX6ym3G7noJMo803gfyBQQ4ZfKzogebMTK4QoKFkP99eHPxPzDCRZWnVT"
    "bZBEY2QiWH9flFEEGnfBpxXJx239eEd5mBitXntVrBl8ZPS+RPyUI2kWGCsnPmT2P9oHKtIjuDoCwV1WCkg1rJ0rA2n18UD8EclY"
    "syHCH1JkIM/K8QxHt3cMN9tXDY7SK3IfiVBYEC4piwFak5IiRxLRqnRldAmsGi4lzK/K/F2qdWhSZOjwcrlkenLUG7t+RM/Aonki"
    "OTuWknzcG705h+E62RzT2RqdUCrT3hQYUfQC7eKdQ4Ocdsb7KMjTCCtOf/WZqiJNaG+qz64Veul/EiKLxR5a9h0VemfRHL8tB3iP"
    "iHH86CJPeXDgt87+WRNJ4dXRHDmH7ZuL9AWxTd6LAIfaLwVCZpFhFvGaHU41mUqshQqz42GUE49PRLk6PA2WJNxPvp/JNCsYz886"
    "gu6wBIaU8IvAQ2OW0r8iRmiiia9tZp6PKj6rrN8XRf3AZySfoxhF9WPHzDxrqzCjHIa5RkvkFUlGf4HB//D2BZV+T6ddkBk9h6+m"
    "1cruJoBjN7uIgZPbay2cJasHt2tC+iH+ZjV7F0fl9OCR8qOJWb7QKFQhY8mfUjJcSgGqzfFZsqm+5+uJHaXuqOowHgIEVA15Tl0+"
    "YHyVvE2y/HLf2gz+kbeM/Jqa87c3qlOYcWWnLmNs1/l5evKAcSPH9+MC2DVkBsDvd6AY/+ld+PhOVJfI33REOJOoPrLWXGP/m0Zb"
    "Myt0ZZ4P+J+OZluAspSMwodIxljrexFlfTLKN6de6/xcTsbNrOTWlWGXggpB8rNgB6ThxBo/halp82djchpfOnTGh4gG1/x+d/eN"
    "c1cnXfBFKfF6o6jDRVg2Umoi+9bzMeieU861VIJYbTb+vLYzeId1g/KDOjQrvVHJ9jDrHJ5PDm1yqJr1QrHKklmoR1e8GRDMedgJ"
    "3sfADMZKhi47zj1GTsQDQI/PdOfWhYzA3b3JykkNf1Ne9ohpxt8pOkX0Kq+C7FGMQVFsg3Ci/mxvj2lL6M6l67xP15Lk0xsXFG56"
    "/kGv4zG/6ks/zWNwg4jVOC/IGduRCLfLLdHBl2Rk2ac8Zq3IMEXwErAYjZxOY8BivH5tyOI0KdtzJPhqtio7gm+kIhkNyTHeRBai"
    "LqvWVPNFuANVmkLJMuq460XvLnrkYHECOJMGjmNEwhuSt+qBeaikBjfgAafK5PKisdhxpTpEjamVY+oWtvMxJS4Xl47W4WN1UeSw"
    "bq/UJt/RIcBTaEbSkV3MziND22RmrNX9Ilk30WKtdLp+zV6ZfFs6gJIE6Hz8LGqMFx27LE6j3Hg06sK/S+ejX3DHe0gyb/LLiCmi"
    "KxLm4x8/oVoCADxMsr6+k8wi61dPAsijv/7x1LJb4lFfNW7bdbGdqC+oY1WwS7RKKDD4quW7IKToruBEM27bivcyVIcFxUXLZuY6"
    "uSRz68ZS/E74cOmEgTPFFQHjztuIojeYMrqi3HtQAVo9NzcPHmKtaBpR4xoRM630yrs2pYR+E4O5j7V8INucvSfHoQlddBrHslXD"
    "De6yYQCucOLMYR/3fWfz3pdEcE2mQ7rHKUY7Cz4MI6dZLdeETCKkSBLuCaIkUOrsl2++pP0cHKmXPsLcwk6KdAbS28tBf0iZMsk3"
    "kFjFp1fEUCPRBUekYOP6kgLESeBFqi3XGOWiID6OiH7KvUJxG6iTwwExgv1OgYyyJSz7mk7IsPOELkR3t7Wky0tcfxxbjmiYkllN"
    "5OvE0MR4zi+AZvLUBVBrfopAekaN6tUtdcHKUr8djQLxgsbxcidQpy97YyS75LnqVAna3MfwNlKKYM92LqaSizMwIcz7BFdW7YpO"
    "kvzqDEtoFUPFm7ztt0fTL4nPou05QjC590cbnS83n65vPG3cbKFyDRkdvrzVpKUknB30Rt42wWZCdbZBGvQ31fdjfMqb85AsUz4Z"
    "Y+t+mEaslsDrtsBtPQfuv0gT/EV+biV8vmGnQF82TvuNhXz4CYtk1reyLKQ2PCoTPu0wfp6zipfRtJb/IWXtyDCEw9M6JzB+CWis"
    "jijgfEmaS6R1aYZIOzD7EDdO0Sim1VGTNH2+a/lJvGBThdDYyWQug9KJkIT08HxgXx1Pbef09JBrrCMiipNChF1fKIaAtMZLZjzL"
    "7LbFJQn24Sf8m3f84l2MqiuMepatzch/WGaztUD0kS54sh/RGpnVlj0g1P4cqj8yLc/hdpZnKXLfvLtupQEqGmsGrr5mWa8ldXEw"
    "futWRj0V4Kml8hk/dj+naIgX80gsct1zkYd3B2F+F9+77NGCFOT9QvmLIMz3HVBvVRlRDG98OOtoTlMie5Y/Ltybo4t5dms+t3Ar"
    "h1LqR0VB+ynqdYWCDdeL20t33njZ2e/zAzIVDOBqv5l85b8/DvsUoHtr0YoIUK8ihyIhLqPiW7eEpBqMvfwnK+ax8h2Gy6qsR9/Q"
    "GBhpGVWDfDn8MB8Y2PsUqRAu8A7duw+szGcFaY8T86wu2sHqeDr9JEQlqRDgn1sOlDBYjvWvyoQMAbpcHjRwL7b9ty2VOA1yjI2L"
    "e0rEDVdJpEWP8aEh3IVQPv0v1zdgmalIKEcicRgIbpE9UJMlrKG10F7LWa/Fi9HgqFQZinNuyW0l0Rum88qSfLlxN6yG4XGd2hUw"
    "0JvPoQ/DePjsZLXItgJONMnZ2KWAlu0tryDErKhsBQrX4a/40BqwBJ6IWC56Bhtxw7Bc/P28B71ywxDiJZOdCE6E9PFQtYlUYkXW"
    "Nj0gWfHD6oxtDA1ajS3D3S5t8z6h1fTt+pctf+WfMJkam5RXy0O6QdKykobJxgYX49JBXCMrYjKDSlq7u35Hlzgm5yKbcOF8OA8X"
    "tIF9ttsBi0fbAHciMEAx8yr7tYilD+e/undLqBpuPLolKEVAG7nsylOjfMa9KQ4Pop8kCySK/UZs29cQFBeMQYh5IzpX2Uhalg9g"
    "FuspRActRCDZyyQYA7kh8EdD8YhE+jAiDSLpB81AS1XoHn7LdGaWLtPTynRZaNUR/rXSA7YAiVQ4/v4TwhJHyLqlwjGVg+X/Xl5P"
    "6W7cNEXCMBGCmBa61WrZEVWFNvU7fOIYt2SLL08jw3Cm1ZVqJ27BPbyrEv2WOMdSWyWZsIbCcLQL38/iEQo+jUYYcGsdzfLeCQsN"
    "rer3gaDDYUMhr/Snpa0Y/8B1rOELzJ3FMF81HssJ0agN15KM3k6DAgzTOFksE5wC6W6CDYJRw3NiI5HtYPZisIF7aRa7aqk0v8PS"
    "mvde5v8xnvFC4tqU2CrCQ3KC2Eqt1HtV7uCI2ONvo7J6AM3a8cqFzaiV0LSIZ9AwE285aC6AgsVKjiN0yzl8A30J3d4ZMQ+cj0qG"
    "BzvKH2q1KKPSsawq+Q01Ige/vBJlctZm8ioABgFU1Vyl5LExYLVrFCN1lyatsH81Kh2p04tJHXdL01b29CaN7tEtHmSzl728GJQT"
    "upJ3UqYi6/ro4viYZsKHIBKMH3KUHI4aMyAmiOxPGltGR6aSSCa8YHMiV0WPYPxUUnIq9GtI0bMh5kGZf+gFIeH3UKHBHKSMu6yu"
    "sCS0JIuvbCaq8jCQReWhouIp2Us3K7qbAMjlIfllnVl9WnS6KxQiL/GgFZb2I1gPWOQkFvLL7l8O8mMx32wgtnP1uG8FUI31feED"
    "bI2acTIM9CYEaoWMvaoql6q80K+uDbFKa9Z5K4m6SwnRvOpOs+LK2LU88kf16yoI0wdu3GVr5cACMZd5C078kplLIgFVIMABh6yO"
    "AYEUvHhIFbqbCEgZJchHNz9L0zdXhAWMo55hP3RXcnnYzkpqROlyyEr7Q0k2q7T3jSC2cNGQ/NsRG5zqT3s/3vD3YyL/MyjE+RFR"
    "f4eMNAZ965F86HqjC/Y90XczSgfGJBRRNYcip2yyU8UGm7ZSK+pNED62KxW/tMAgiIcVBCOqCmM5xDoyw2MhMxmrteFy2dacOz4m"
    "DYIINYcicxwW3xaVhaLXt261qJVb2+bj3nA/ASaYrAqa/oH0M1+TtX7vQ3Pcum4/v6IhOPM0o8543DRvjL5uIMGTNif2FlRKCHfc"
    "V/Te8yEhIlRnGzGcouOt+zO+fZhcMfw0ucp4w+OBsHPMXSN/8YD3EvxV1TS29ixIaIDtjCksNlzsIjkGPimzwGvQ0vecBolukkEf"
    "3B7dPEMmwgaDX1wga8djlTVSz1xUucN2jd1WJPr1R0rO4G85Xnyo3oczldxGMS6UZIc+a5912eZ+BQ1SBH4cQ0kJ4+XeD5EZZpP9"
    "KlViLQS8URTrNU6+xyXMs7GAjSScQBpPZICwV3TCOfiCwwHEyMD5nydmTjTFV2dLXNShgcFkuxwykaGB2IcqI0xO0GF8cHi2kJc6"
    "1DEE7FHSgbssP0VSABnPEICJ963QU+zGdUPfI58ODY3Wp3M3CsLqmeIJ5G0zVZBy1DKOfUAWz4NWl320nCm28/CWJU13yLGpNFLT"
    "o1V6aBpGkgL5AGIRWjQpJdwCJAsv60saXUIj77lHkNtvmRNyll1JcDSMT8ZDkf5bmVqdza2i7j9aHwFZUhiXIwoVc0ox25GwFgQP"
    "xZFn8o8mbbO62w7vZDtc/3orV+Fb4IJW/bz83lKJHvmC9h1tPWVwRC2XRmSKXZgKEdNyP6rUjNFt8FEOir8KDhVl4LyqC6Tt1Jd8"
    "RB+69+FVFN4jBZX3qabAGxYHscfq2jUSgB3Fg0pUlIkFbBxPLwfKBtX4Sd9X34BaJJUuR+0xEBDjeBQSKpDUU0dn5+hbIvQ5RL+F"
    "a4DD+/Tmek2rFO6EyLma606F6bPJLwO+wo58ysyKhK2KAhNtZTSBhREDZcWuCJy/BEqOI7JHzejRpl2/43fdoe4hLCamcwyTl0PQ"
    "k8HdmfvD7l0V19lDLQF8OBWELFJvNhu+Rz/wK5CvXU2fRDlBglGHSOWPqDgMQey6E6DJxu5xLDPCVPt+dSXmT9OXcxMXvZgBMfpI"
    "XlBwhLrPojV/oVGl8nR4bCh7HPwTtzFSzx4006gcCm0wdHgi3XyjL5uCW08o5DF8epvNUErCbmAwQFH3LEMV7ZlfJU5tgUUagpOG"
    "Ip9zbgTxbrqJcXRLfwW/Y8RGyoY/oZ6TrvyR0h8NyWL1Qf03b5HZFkluyZ4WD4p3En6WqzyTD11q5XJweDYkT1K2TeL3jykiydyK"
    "cbmsiYBn1petGngxt3WZKojBFWlZnbW1A3M9RE1iJ34vItbb0Y765jw0xOYVEk2PW4yAwoqTW/WWcx+9oRgrzXojELcqKGvjmUKN"
    "Oc28uSf5dReiUhEWumTIJZlyibMQbJNZmGh0fYcfVJGQGja9iRTgN3QYLTseFfGpyRC5YNE33luYfleFKhjNYKbiH0lDNz5B9o9C"
    "hDGPe+w1xerhmG9ORcER79gXZPzow/O+ZOwSw1+QXpo6VzumFXleSZ7LEsbTDzogPhZJVMv5hKGXC5A9EqCPog70Rgdk8nlQcnS1"
    "Uvh2oswiU8o5zeiPTcTnmcBHcqip2XAKfiAGSHNts1vk0eTivG/s1MQnknQ7asTGDBLNnxkidusiDO13loYYB/RtYtA8o74Enkff"
    "O094lG/U1k64q06BpNrFwsH1xD8QtisgRZ0apxNIeL3BzZR5MdysBdTEVI/Yz3KISw1BB7qFmVenwbur4TZUneYuaX1GIIiTDszm"
    "ySSX7gobWAu5J9AD8f+D0aGKwD+2IlGXQm8l1I2+f33GaZKMeUU/7HcA3OPj0XRwIjJ/ppzcj458YSI8Ng40ucmorT++FkIJevsF"
    "16TbXwlTPIT2uUR0POB3NemUqUpSBjubP8pE6hu/PNVtDYjiFFGmfF9K4MSA2C1O+zCt7IvRZgU/8AIG44ZwItx94ia/h9RS7HB8"
    "Xn4HKwD0TpnHsNLvOoCKPiuRcOQMAfMugDUCNNqD2Cq8yaDdcVODOtMnjAv3Ec6DVojAwQDyOxYBsAXk0cCiRHlO5sPWacIAkSaG"
    "PGsHSYktmu/Ogvm+M4abDtGjf/VTpLiB0/MPMrZM6nPzMUHegllfT0VJYFHxDYOKWebQr8aacDtH7bbl9gBKvOGWUgtKo2Ki54Ll"
    "hythUSb4G2izFTUDbE3W9QsqmTrMw/H15G8G34rzGGxGMatvVBzi9NJTztfvRh1Tm16IkTlj1L80GKncqhdeBQKpNTTrb8+6/uyy"
    "a/qq7JpzaB5dO4UxvwRV9QgQzeEQtJy42Nc5lJOIB9YHMN0D+S6U9ngCK5UCadbKTwVCP6tQ0JzdlfwbF66a7IOe1JSMiAgGISjo"
    "UERHL/bKx9n4lIAei+JnveNwHvXD8lNnPXW/ZZFWNsgWe+RpvuokvA9g/+Vg3muev7fDey/B+QI8RZh1L5A05+87CeEAmXswM2Rm"
    "wTzSbf///jdU1LcavkkSKJ6/j4RZ75leB3FPrZh4hfJBKBT6IWFm953t07IEFx8Nfb17ejE6LPk6ZvragKkz+khu1ycSq7UZZY1K"
    "SAGN59qqjcVhKQ1DYcT0Bh+MMQkZGhogwo6EKHDacUKTIdst+8db5z686vTOXXY7PCFuwUlPBAtq08KvwYCJyKfRQ6aRhnfgYof7"
    "j+q7QpwlZPe0ZmOIg7pMRXxLRe7TeRrgEJZyR5CRCwtBJVYq9QpXFYTkd5F6p2Ryywp7EQ+zDYMUBHlTqP9jRNpgXI/dliXWqLxf"
    "Lr3ggmR4/3BCEEQwhVWWs0Y/atLiTa6SoCwslZ5c5Q4YtdJQ8bSHqj3c+VadRVX9Qe/wQJBegfx0ENI72K8Jej0GldsvuFhXyVs2"
    "dA0BIxTZ0uydzhsLsSfEiA03LvK/lLvxAOMAKTAwlXlI0tQREeEctoGm0sUf6xc356MrsREICDPBHjbYcMlEYXGoet7hxeZ/ctd+"
    "r1wTnuLGjak444NJBGHXSrMXcBuyT3b2c/bXI4EIgcUrd7i4U3RJcmWKCfpocIzsilyUp9hh19/HdLH1fT/LR+jWwUQN8GRDfAte"
    "koTttf/1x4vh/PW45dfR31d8U5m3QlK4S9iDgBoIzvrO5Som8W9zJ0gGhGhv5xQJrBFxSTZ+i9/63LkI2Uq9o54AHXupWqBxQw5U"
    "mCGMzRlx0qeAnV3K7RHFFxvy8G+Fmag3HN9SvJ4MnECZdA2czIaQVZJId1Bq0l2XqPdweOJEU0Jh2qd+kFpNRt/NhnEQQXsBOGlD"
    "wOD2VliG66tJWitJYQNtGJY6vZrC6U6w4lYd08eKiwAkBosr6RZByzAyvuyfn3hywEXaMQov+qw5IvGrkhTVZVfHBxrpDpN6jBWc"
    "97JIEOQz1j5DFCsM7WJfPe63MKsUEm98LdgWtlQNiH6MmREuqvy6vvIBndJBHl4QqoiHqHRGKQjVg0lb82fhU5L0JYWXXPIdlw1r"
    "O4i4NPNO/ZI4BW/kCahEnV3baPZJNi0Wfc/4IhRowG7h4pNgPDwbFbGTxhTG0RvseJt8+EZccpEZ9K7aUqDVKHOPraKpPaJkPvR9"
    "jaRHjfuUD0rkFWXxgUjpgrMI9AqhwcSvFWIuiXQJYzGnmD6aQO7LUlH4pc8oPYHIPTD3RsflDHbnr8wAVT+mELDSyGHs6A8xIHwq"
    "lBFRCsP34cJC2SgdTANvoE7DB4qJ+xyxx6yxCX+Ik4Ig6yBEbZq0q7WVK+QJlDbDU75QSEXIwYohWxPJhEvHDNyQjL420ZLfm8de"
    "7+WTMKfloEdU3jSTyBD96LDiuPx9Sh7ic4Ajt9lhkgqcWJpQwG7lEuJHZ2YIAiYH+HWGHmC4FcMY/tBEwVQUIOjGiYl+5ei2eNcW"
    "l2ukn48oJpFAhABZCckUQGdlMskRaolM1F0jERajMRD5LnjYYLHsucddtAzlmJsiz/zznV2VPP2I8F5YXgl4K+wjWSOQpfv38Scf"
    "AhjfDgccWX5Dfv0YuyhKBpNtavvb4qt1i3uq6ympsmg5uZLBvPK8UMQqUVq6fKF6eh2ElzTKLkIXJ6dfWA8pVq//SIrB71nNBb0h"
    "8GTB4Vznl05vdUzCFfLn+JGmew/pUbkijDSgLMRDDJsS+R4/dyncDHTUj8lrfzRGZ5Q9ckoYSl2aOK8uTj/9MwfF1UCi1ZrGHl7M"
    "J28hNI5GRdV+T9idlJb3WtJAo17PXd+iC53FRjsu2zB5Qx/h8iAG6Yht3czizdwwjgZkWDvGQhBw+iWDT4RZsLBapP5rfu/ez/z7"
    "GWv/7tGvbyIK/pL2hIGKM6YrdJG9g4Lc0VakR73W8nMTfvm9gpLi5rTtAkvvLbs56EwN5atCKAK74S+DrKFzRFK2olO/lQqJItrM"
    "4QSr09NDLIs1nf+yQ1Rp06SNMkrAQyFUrJTWub3US26DTNSKl3dUi1gr6zRlBWNlIk/nCj8iycRqze4if0wlUYRSEqUuiKULtz4z"
    "5er5QYfao42sFzlrTGrOvBNj9SQZhhU9IhkWD8HLTsQZMyoj2Tkgk+Oilmbl7lrS6woR4j9mYNCyD8qqpQoPx6GxUXDEVaSx62IQ"
    "ViG0p/Nd+5CV6c/r795ZZfPO9lMO/+NiSK0Fvgz856GaVyZsUk5X8ryOIEq6ikijqHo7LZohlwwOyImJkvbWF3nAXMemoDZ1nag4"
    "+kVsKcBkidvs6INw7rkbnyfbLTzeUhsmkWmWaoODMK2xktVvj46klqyAa5i4wmhNNlwmAx94II4Xqb7sWxdSY3VtVmR0YlYvqETs"
    "iTPgFosLQmjwoHqijX3vuKOW6B+z3zoUjQ8JKlh611Ioe0UIl+W210MiFPudBt0kOdS8t4RH33LLE1hXGEmmZOrwGmw8x5N+fZxT"
    "58ToDQ3uNYccoJBGCvosjKNV/M4+7nfM0fE4MWfnwHqefjRtsKsQhkv871jJc9QB8YD4lvyDQIrwFgX0blyBTCEtTkvVNkesp3kg"
    "//q0m/L2Wzj4khwAqXxTjc0KqhozgcqxrtVzVzcpK4LhqMWxpOG+s/mVNAvwa38kIWdTHQ+lyYX1QVl9w9ZmsG6gZAUYeGcyG54M"
    "xxVCKGAuZYCsVNWSDICkvw/BkFJ94cwvkXaECJBVFnfL6xtyIdoSiCMujT3YEM7EjRAiAbj8H2mMCph7HHFqzhYs0WGCO6csIqFd"
    "l1HESlKKck0EGLJvtxB2jC22sFvng5BxvWkF9lzAMdJSJOomyRNWTREmApNFdTosmqjWK4NbMecRwVBeP3v24vmrpw0RoenxjdeT"
    "lugpViTTkYpXoimgdNL1UQgFkm6BzSwsVRdZctACL1ytjpMLpZPXnXkVogti6SPhUSO9wx1h8nx8PKk0aI8029jxjcmeRvYTFnvD"
    "J64vG5GJLyfECWHiRjDkl4B4IfBaeNlsNDV5DG3VBMFxKTSIfA92+D77LQ3Cpb+VbmgMuyRCNYF5NaCdk8jLikArurAQTZCxGsCY"
    "sGgPWV+QuqJUizIvKgUh4Q6BzVXO1ZydIItInawijSzYvXZgeHbK8qaDiWHNYkOML9LArgvpek/YsDWUsQN9xy5ykTGH9QX09rQc"
    "1WQwB+yVnkZssv0h4mVMkEupeLu786b1xQLMNo3ISlg3hBfGhAoXp1rWxsFs2UyEsSPVfAAUSYYPGsfjRjCVwC1M36YL8aZtk77u"
    "DjhhM7ebb9XbjrKVRtfZeqDgLa7i/NYU1Mg2lJ0kYB6K86r41f1tGiwzDeglOcx5bjrGqQuOPd0/pxMEa16KTcXYhF5G5i9dUDo+"
    "BKQv04jx73KyJQzzj0uM3yLbyWrVJCWmWgdtQ6RL+S8XthzZR7qW2a/UuEnqHd9BypRmTbdsN2HtkoyJBMvBFicqR8Kg8UmzzizJ"
    "qrDetSLP51oetyrwlq18ryHTmnIippEGvkawU104oKyk1htiLq5fSzmUa9ZaMF8hXJhiSqc1PHmKiz45D3rQa8ousq9kfOPwRDe+"
    "2n0zL3/jVe7khP0IO7Efy7Ylvm8VS2O79X1gN6kHqf38l4RxNff6a9hRf9a7nRUD818QnOsDSPbQfeiQFubN7j+TNQ+yx+A6nfbY"
    "gh8iG2AP5Lop/hn5o28Xz8DYMmIVuoAOFCWj8vndi1xThF4vNIm0ufmpjVvU4N/+838pfkHb9Lzxt3/76zfaZlmhGvaKfTSFvHAF"
    "hf65XSA7XEJAJMSx9+Lrd2jiB4xhxJwtPAZ7tsh6vpp83i6ezFLzz9dlnh9JHlcvVGksIricQINEmZHGEMQpzK0b929qoiotqdmq"
    "WJNo2AY3Rlq0b/WbVNMP2Wp+95pys0hNe8/O0wjPGl2thgrLx1p+DdrLRART2uVPb16JvrtH/vh0ohlaHLHXCWM17iSyRvclsrC0"
    "BarzTy8eE1y8frRTBLGUcxP4tueVsJPxhNip2eBYxMRYHTTRYhlxIcav242DQ2KdzxqQnW0TgMCUhBLc309r0GL27sfOLgyuP0zV"
    "CwbQh0sPYge6v++KuMGr34KDoZO2wZNm6DKQsbmAI/pabjFa1jPLW/yWj+bjFY1+cUXGVj2iFoksiPVaqm/PkLummt5Lqw7DCb/W"
    "NpLu9aa6bjuhmWZqIS4uLBTSCYZm0KixglbX2lsZ0bbpRijNLarVsuVFMFfr3vvtw3pQ5SZXZXXgjHNZ0pG3wNY4fIn9taT4TW2y"
    "gcLaBf6uYRsaLI/xA6tEE2ETW5DCjKB2/5kxszhA9WRR4hFw3tWYJfUd+M8kU1Jd95+3ZCUyn/7i9Y+IJjSlI0h4JQkotNrKpcGR"
    "knXD2LKpNpWNu+LxKd+0W5kBnJSRr/bDwmLImvvBG7+E9Tbj8Jl2+1cIA3OP3WmTl+HxA2t1ERrBS4HhK+2kkzgVi1fPheKJ1DTX"
    "NvyfZw3/Y62aTwU7T83m5ousj110FBnuAh+Puly1Lh4OUQ2Xk5kaTeEu4SSBTJEMl9gLXs/hoyqpJb5EDNHdGmFPb/9L8/mrNz/s"
    "/uvO0xdPH+/+6+7TP+8+fPv0YesfbxP9SevnF3TeO4EU0Kg4OcoBUsh44oypDu0HPwccfPgPlAFVniCgC09kQE8PQXor7dE3OtsH"
    "f3j6lx1NmBtrbmgZcfadqobJMXhkwzaBtpp4VNBka0yRORqqJrGurimNn8W/prvklRhJ0EsaL3yLm8kIIZgOIpKqQUY0u9v/srex"
    "9s1+WGDkfDXuP/RRiBWhIgsxQSuB4yezEIXQubogf+X8lzdKcdazmOMLAP/eLe4PBhmxCb0EU6usU+Hbbt7KcprULE5I9puYl7WW"
    "Lo1ATBVixyJLkRGzxMFlVGZ/JvN+n1/wVhpQNAVCDueGgWBMt9rBD9O0+b2VmkcSaKsX5uFDKkO91C2vQ5hcNqDLiifUgjScS9Nj"
    "5/BizYVcwZUmmgoHVAhTfgq2LV2oQu7w7EyviW2vswQ+rXgO6T6l7M0pfXQyIbLVpmQN9vCsbv5imS7cGNp4YwZ6FRmsB83XkjWx"
    "WqJVZ5zLvZo1aFdnpKxWnZ3emS+CuG2NXORFty4hQZzXECcKlmBhLa9uVzyUsUhKLYpyRtCx1dIi+6SIJLB2sY1G1oogUDKM29UT"
    "BAyzu7SRYkc4KtWCR18HV8P5M1+iVfehPpyiDynNXiESbpmz+khFXZJx33uo8l82GSp35V42hs7uhw4VRSWRvZal5SKEX0ZDliXD"
    "m8XGLlG5FVmUqm9oZTmvv2bBbbR+WosqL6XKwhjznrcG0nQ5Ejl5PeyQqOEpzdJuMcsknplnF6vXR6kOymH23fKTMA46TOOoVCbF"
    "XiFr1Y+eYAQvhBjHQi3wT2BlIh9PB+f9tpY5gdPgWjkY98VwhuU7ErSPIhsh2Gzx/FiSgTOKfHcxHMylqyZZzheMdvpquCssKJr5"
    "cbj2bNiqZMgCJihteHUfGMWFoGUJS0+FBy6PFOEU8YrzrkMs5hLdAhF6XZgvgdTjH6Dz+AdT0fzr8KL80HVh6vrD2Tw8ccIx1ywo"
    "vMiVSYy5MQZH4PFA/O3eJf9cGgANY22DYj8GoiJ88O9/mOIlhmnfPuGw8v49mmHgaNxq4DUmo8Ub25U3a/YNj6BxkLxKvKokDgTF"
    "R6bsgCHNinNDhh3F+Q6RiQQXuI+fzwej5llIMfjeM6ME5tQCAgvlQx7iK6dGjjvfkc7fh66jLkvXJYpkU70IcbszHcCPU4LFYtwa"
    "3WJ0ABloyV9pLe56tObq/KlXPcuZJqMlcx8jP2SflDVT22dkvStBpRLHMypO8dKgqYmDoIDFANcCApF+AiDcbxYm62+G6la1TUeH"
    "miZRXMiQG8oU9MaD+A7wtmJJ1ALbMgXdjr3wREegrtd1egKnJaAGGpkVKE+a2AZRsbhUIed+O1jhAXe1ZLPmSkLDyxofocWsvq7q"
    "W6gX9tZg7UplNE9mLghETBMBp+nFA5xLrtKcfhYYCnhjS2VqpSSjHRHJJAz7ycShaCbjXfS6KIOB7HGc3lt3rBp4Ae+BxBwryjjM"
    "Rw2MVfKurP9sKxhfNO9oLZ0icuo4yQGk5ofDZuPN651d0fQoNEBy0+MFJDzZx/o5XKxw7DCyg2WHmB08e/zsgXpxph91bmQM5Jbp"
    "V5vJR6HK5BBRvsFrTAxoZY8AgKTlG2o0JLl7O8pZm+ZXyQ1LG4jymfiUtDVTtAZfZgfNfllY4O1sGdC1xkA622hQHCszIJ5W4cEv"
    "TpfhWmxHkdtACqTJOwEtyHUhJ6UhoR2hVkNAqTinSYpNCVdPItNIbxpspmvN8CZ15t5G9PHeRptb27BpPNo2osWErMJJOrm5DuS8"
    "aTKQ6triM9ux6FnD8zauuTBKOVYfIzevyLA43pcqpkYQESHlgvuqkzCZ6AoOaee9KcRw15ipQxxFXuqNlrrCULrscUnrNjLM0aKA"
    "De6CKDqgEPORGsQMIWMEzzW26nac6D70EWFYZAYfgKxE4EQmOSX4p+aiIMoAOWqAGOj0EKkpFxQjGRqjRqBxS5esaYQ5A9D/6pCT"
    "Yj2+Y7fDFbttkBHHXzUbWc3kyd06G/R0Yr33opjwmtIuXRJnRA5fzEQZxmoKJphHPL7Vboia05zB0YqMIjwtyaE/LmS76hbzeivn"
    "q5iMo3j0Dt11t5LSU5wPjsZ5OqDgJAEzFHV0jINDJJKTiHZuBA6V58BSTCIq1z5sdKhTKiSckMo9NL6n47o8+pqMxaq2n6rhV9PK"
    "V5Xyue2mbOGeNNSIi2yJ0YrAMNzscj4qtLG3O2msq0VQY6MRY5t0aau2NDISPYHRtrHSboW6N9LKi81xYIWwBkISAeKYno3qSzL1"
    "xBbdA5+4BDD48jZs202pAN2Ps950yRTChpHJytyOIf6CgWbBGRD32eBc7yGpwKYsb5dtggVKSa40fj88jm+Sh8+u2cbpfD49ODoZ"
    "WnH6+bCcm/VmjYQ9FfwihB6IyxEfK8nL7nD+srvt4t5+4vkxttkZCcsQeTlGmPpDuH0z9x5iTMDLgJHPf9p5/YpuSCzf8PhDE2NM"
    "Yj3cULKptP5bAXv5GA1FRddi5ZFoOBkv2ZAM46QuPPSb36qQBpaC2y7EQOHUKWLRMe3QT7HmCLqUYOwx7fALZ+8Bvkg+NhGDH2Eg"
    "GlC0NeTNLYigiTuDsakzs2moeqkRdQbbEBvzVPuh9pJeycAGCT3u2+owytGXiInK7S8spsYnsgL3jSW6Gn42EhsRi80f8q8movSI"
    "xAcWdZXEaYIW1HEix2qFmnp5+BeRy04dV4TuWwsyldazC4ZZEI4m9ucuZl5n/pt5kNxlqEo92hE9QVHYL+CpICuJsRbFJlBvEANB"
    "srNNBywNCa4rj5zN01q18cHjLtiQejImZcSo2eB+YjMtTaWAALdDicZZSncaO+PBT+MfSVjJmvRL+lZStqq+mOBD9Kl+Vf1OmsQy"
    "wI8hl9QSsK2YBSvDo+zqetBW6LBpgjuCkeVAfTdh6m9SMES7wcEicxlssHE4tl9IA2r873FbBBDI2RNhxX+efCCWjvRhJEcO6tFe"
    "PyiYexyW4ow4Dv9O2A86EMNY8xJip86tgYuLJ0DNQtr4CPwZDfMxG6W85YSM7eIt57K95JAUxLBZ6xcYvzQHxtZl1mGCeq14C+bu"
    "LVky2RJ/4RKQQ4cC50wjMXtYviNnrStiDa9orz7Qvx8i1hAlVXN3VdzeRk2yD/K/pKGNoNnGwuQYMX5AdAJJx4MOm29pRJt3Wi3v"
    "0LehcQfaXObDwjKtyOYWfWAsiGJPmVcfFIj941NX8izW+BMWYL3zNV2rGxTu3mVpQM6PXyD2UvnViO57RE85Ho7hc6L6B07h41MD"
    "MILQbh8UsKjFr99bwWk3xNZRAcCvIizC9EsnKlrDRMvEd9jDDnLCJNZRU0V6LJHm1LWixlYbYnUvng77lZS1U8uX9PqL2OvanWzk"
    "pxR0EclM0E9VFaVjrdfYO/M1pRHuw7kznkzWTIMnaJZiK8qRibHA0Ve+Pib1DPGlWE8rdr/yqeGLZJFYdRhWiI91HPZm4WSxwlXl"
    "vEwz7N227p0275vec81cTMHI6INX+TcgOPAveWLwf63IMsQGIzvOwXtObmH6RLE0UpQzUlsgUxHTCdgzQjK2Xy9T4dP3i9ijq1wU"
    "IhU1AFMfD4+HzzhpU8ZgwvXEQW2HwK15Ix365u7ew/8wmIwA8DADfmbz68DwsKK/FsGTQUUTDSE3EcndmbAnrBEDj0Gr8nsj3Ozc"
    "aRtEBUxFJbaCmDKGauMh7aO73DjM61N4YCHU6CKpWWbY63YMikA+K+Af5sH+YmqgPgcbmCFRwwTwF9UjnMNE3gYCznzirlSgNlh5"
    "MUKuhko2lnUQqqbhkterImInPq0NDIKt8lZ6Z5x/BoAhzb9Hsj77dWM/Zh3D7qDC/iJZ8/tWi2MfnfbGMegtAjrzlABf0HoGNvOz"
    "hsAWO8AtZ/X3Wez7rN0SNfg9Obdew+o9S4yfog2OsibENZ6ZoN6KumK5xW/qiNHvQY9iZDUkGLRVIisFnukgH8F9mVDNUeZtzfSn"
    "AqKkV9UuV3sdjim6c02ntQpvSaHIem6fJyHWnIcSK4+kZv6SJez8YhZhAjUyM55T6lfkDUPYuTXADznsXG9bvcYhnWIQgG4AdHJJ"
    "cex8RaC5asd1Xa0v7Gqx9Tjj+syxduLhxFBZw/4mX1azVZbh1EY4wzaKtENXd9nol+Y3yOYUiHdvyZhgwXQK6KgzS8sqTDjqH2lo"
    "Tnp0/DqwfnpEYdEn4zSTfK5MM9WvILbSo/PJYXMvkSxmFC/7UMdAykfv4Bw/lLglt38uIfD72KoYvQRpl1iDReGLxbK0mYTlEsUC"
    "hOyJoLpiTi0RiuhmimLpL858d1WJqxy50qMjmj5bXvZZpEvFbQGBz4ezUarvpQNHA6hxS2erOojUZYwsY3nY77tH38IxPBKMYZAM"
    "geUvXc+wodz3RCpVysGjPSn3HYLCJwWbKDkaHHDAeCx0X0LMs/O9LJ68EI0PATIrfCpfdt6QY8UONRh9MWIxDGAHkdQjmU/QNJX4"
    "ZsuSId0bCgcxqytP3w+mKGAqvR5/T374pZmjKz4ZH5ziU8vGJzFVVlCV1IzKdP8Ybyo7weUk2xddjqH0G0r0FBUWZQK9FfUBfsQb"
    "SAZJ5HDbr27hkXzQ4AhJrTdEqlWrTHuSj7ta/unVlCjRao0Bv8/X2RmePDzvzUbRZsn0ScMw7p0f9PCZQUUCpHdNMHIZZVmS85Cd"
    "XDwJ/5mlnqeSzcsvG7nwH0y1DEswWVbahO6atJxwFIUEE7nSRFr7ihNkeI0dVNVvLlcAgmamv5YFAWkpI9h0ReAX8/pivkKoPoE0"
    "Ch9xOsnsOcP+wYi/8qawNpY3ZhxN7vhl76hafdQ7qtnK/g8lw3dSoTy9mIOJPrhARu6aqjzz3P7pp9q9863/xk1EP9fcxkrXlf3U"
    "wdftqOxT3XHGLplD7R+TQ4oPr8d12yya5szZ5mrHx7X1jo8XV3w1uaxBsNKAHnrRrB57verhfPxkRmbOYaLOketB+J0oDA8jBacq"
    "Ng9F6dYuFIXhjcNmrPGE6nQ/jJs8qP807FWnq10evKdgDJjw/Ggqc8aPqHp+n1x9v1PRi7B24txAzSDmsA8zS7YXvKDPhiQEKZsW"
    "fij+y6Q/yKBsl69n4dGl6kSf5Wsj7lh2b6XSTr+2GpJQ1tbMHn6uWHvuEY2z7uC7b7UnH03/xkPPfVzz1NtuKwfeDbr2xFOBZ9Oy"
    "CkYujsAD87tb3I1C/14D/0N8QUYJmdPt7RUWgg8ayKMl1PdIyT0kKMJKaXL11bYhsXVIzQQiS3OnJFfFvOhmSRMxHAl/pKrxn8Yp"
    "jFEH11i4hxf9nVnm0utd9IeTg3J2tHjZqHp+2aS+XzjzGC8dNZAhyv0AmDbPnaSe1MPUEgOMZsTW1GYIs9yNZLS9shZWvMTx/phs"
    "Vd6CYzLlbzz2YJVxxTxFy1tS6EswJGrqIPWcqUPF0MEvLUl1y/rFxddoefFiMVTBGehToIoBZXj+5LBuNCVpLEgifdA/9LmkH+Q+"
    "kr7v3nra7M6yVstMY8AXG3FTLyYX/WSIBpjO6SuGEJxZOPBY8hkTX7tTabZ2iFzNjk9fUO6VBMxjfiuBc/qYvzKoKkW7IclCDfUh"
    "DYy5iAGfHyFOeDIoz2qqXd3ZPOB4gabOn0dq/rmgTmytKCfxGclpMidRU2ZqgWxAuQaqlWpwCXHRGBQO2d5wXhmKADUbXkk0IiSW"
    "YY4eH86pwrnGPCHL9E4hgRsJyfOUqHCnEQiOhxhASm685LZz1D73uYRNQJk84pP6AfPZ53hjpZXn49o2WMxb2lb0Ta4dwff5hsis"
    "OG3Jvco19XjUr1uXAxJWzAcHR6MaskgayNKd2sASslOXto5GMp9rySS34r+NUnI9XZNYSjqv0EtmArUkkwMMSLVSjIEjUMIurWmA"
    "4oDfturgYsV2aGezDY2uVqQncNak0+px2xmPMgK1kt4yNDDDhG7xI66VP2aoGQ5ZeErYbHoPUVAdqx0+17PbaBp81gUlQv+wCjBN"
    "Lw7PfeJmz21TM9fltqOeq6y2rGgdFKH2NfYNrWV2jUipzJ0FCktuK9aX8cbxr6Rmzdbhk9m78BhTeCd0RaxIxfJlRwzAUYZY4hsB"
    "LMCRIEDzXE/tyO05LBGrtbbNvn43zfpXXRNJS1rLXOJ9U1Mu8HqxHwb8ZshC08wdi6/PmMRdlJg6LZg5E66b/G39ivSA4snNCcxe"
    "TggyKVjdQ2wVGZRtSEZ78pR887gT2iTzvnrqgD6uRh28evK80Nix7F+jzuWk50B2TkcCwIiNTiPi7sVEAPjQCnwjjGAGvhGlsIYa"
    "ezwjTcdR77yyjzcQEFY/Ft0UpT8dIydwP7P7A/lSv/HEyDxFYN9l54BVO86XVvQtHETPK2AWR7PNlnMWK2qbaxtLduoJd2jXG/Os"
    "rDhNxkczqeSxNJocyTphLSFoxtePCaiqsjQgICWKmn8gRdJnbO3RxfnZNZtDFSRB642dNcMXbo2eTVhBUG2tvDgcDWtC7tXZXrEl"
    "yIRDdAlT/GgCl3EbwAsJ7oMO74Gauf8AK/eVvL59XWcKT0BsTeWjRhpaxokJ39U7xSYQwyYsxqRs0itN3/5u7vA1/ETzUxKEU8BO"
    "BkcYkBC7IPYjzsKR0plsNL3BV8VHTmztbXBvf8Tcucw4rBsD/MQ1PZ8/6KON/RGf32uFZHFWP8CQNoFsUL+GycQ6WfFurRjahZNP"
    "39IcXBItHzYbwLl9iwKiOCcx7Od0wVk7uUV9O3wD0yDyU15v1afBY0B8QnHtdp9eH55b1wZOBUsHfzIZuB5srQhrDq7rfTgAJiFG"
    "jP2voADWszmZVvcp8TBcGEFXtYUr7k8oRD7rKiggzemgf0Empml9a2twOmrOSxekoa/ppOAMTq8R6JFX3YmWyFK2yeb8LOZoSga9"
    "LkuZ3JeXwzHxjmXTBYJDs08ecmyVvcbLCfZmF8aFjR855eruKf4+m3G61B7/vWiQJQWP3alUROFhkhhD5/AQawAC9CJOE9w757DX"
    "kA7KMrk8Auyu1jtnUvTCvyU1+7z0fRTy3JlelKdNKjuiuTDKoeSoL/EbGVIpjjIZgbNwjVZPSx3wS0aJ5/66l4oPZRiTMSoz1jIv"
    "j4/5beQs0xnPjxEBIAyl8YZj8OC35BCArNEVjOvO6cyczHqjuP6uvo1q+6JxC4NRDzOx1Z/iVVRXCsUVT4lhmR9SLsa48o8Kl1H9"
    "UDY//IPDSdLMo8k8O3ou2fJhlyRSNeLOYJsbusPKBEioao6tL6h5+6cGTt1Pjfv/z/+dBisGPXL+wxi7u4Shc5BiKwJcdiUicIzV"
    "LFgpFJCpRyHvFoEWnTW59NC04oCif8GeSbQbaB/mwt3GVpSYSi2FOPS3SU/Flq+kDkXmmov50YFkBzsgQ1eUCnxN7zFqVql2oH0Z"
    "OUeJI6NfzgVN8qbBDM5cqNXFRcyzwdkfy+EfyOnvy/G/kPM/FAQwFwwwbuxT2qx+7wMPZd/Lsin9BZzmHdHunBfDx1/8J3il/bD7"
    "mD9gmve3OUQthV7CClIUdy5kcoL6CLdUGv4z9zjPVvL6d4iO+8DgvOrnVnC6bHWqyc1BNfNpclSz2HT2zLvldjdSmtXjxqpUSejw"
    "bYElZzKM2EIbdKtAZrNqfVY1NavFuOwoDdFybKxmDgnsvpZM1/hhQ+CBe4GI+qV+0Ek9HhjoxuvXQsT77+l0VfNCYHou7RGsLzle"
    "tS4BBNgcIs1dwmPPVduoac0JIsxLhDXykqV7m1MZ8DAMc82NrsQgsu8GWwQaCqaX40xv3Ag3lfF57u2e7E7OBuNYcpB8iQVp1A5E"
    "WR4hz1FqFSHaxuadL+/e++rrb7oPHz1eo7BiNq+F9MhSsBVkatkxtLZsK3VyNN/VaSwH652HO+bo1AnD/Fqg+AJ9yO4JhdogBq2K"
    "OZMZ/jg4R4Ioe5rd7vjuL6UM2b1sxbVqhqvl4wFTlaVD4hCyJ28Gk+l52uZUXurZnp+8vhy73fdlJvxOs/5QkSnTVqkGtXH/1YR5"
    "VRoEgqdMkNUDJ4OtJH+i26PXp3uo9BpUn3PeeoW4YWZz9zGFLf3f2q5V4Q4T7a1rcm+4L4alNJNhqsw1uXU4Vq4uBEfDdvX1JVlt"
    "Lx+EltWhvLoYHVJrmY8VhbIDIC6RQKF0u5WUcKCircbNvKU0TGmcgwaXC9c8b5Dfn67LO0CfRvAqdVRm0WTb2uJv/9N/Kdi0Fz8e"
    "og6dlxmMrsmXp9g9JTU1fMpn6FkUgEQZ38YjxxtnuPiePIuY6iZM6b/OB6T/c186/n3JBc9ZnogxdRpRTjaE0RNgU1iW0LcQI94G"
    "oYUubhNWHh5RZEyyR6agmPgOA2+ZInmmg2N0DrRi1Nt0s3aZRiT5BVdnOalH5O547U6mhuOIodqeJh6K3qY5KD/KZZKsNrB3tO9O"
    "LXK57+3JdQJSS255MFx7Dc7KAPIL1xPRXvJWmEu8f8u/qHAaqePMDsObTZyRnxWTYdj7bw99Xpf53hkZlu/T9aC/vAk3aFhA1NyH"
    "irhvEid+NHHQeAmFLbiM0oa1svkN+eLCSqTQTcMSQGXYkzIPGIaeyw7zAkr8fjx/wN19Qa6bJ5M2m/oz5EkhufdRuW3eYlEt9Mpb"
    "WVQuHIFoUybmg6bQAGeEKy+F75GPysjQB5cXzs70FTGEPI/4YgCfKNBgrwQU3hnM3ke4wZUu+QMXR/iXsnv7Nt6TQNfUXumKkzHl"
    "SQr7LUtU6MhXJCiMijf0fU0SIvTY2orbWExAVGhyT2Phw4GjtLjszmg+TSyiIJmgt8YYKhRNVGyuKKvTEIv066/sQFBjZ3CUqUCh"
    "d4ldnDNb1eAY3/Pz0vSTGDu6asHSMe0mVeHHH7IbKiP/NLV96Piaexp12tqKm1m8rc8o4nu8JrKfnAHK0leTXCm1SNQyDCIrnRlo"
    "oJDsrApNTv10gItMmqVwGhNoz6LC2DwSlB3M9GPQPen02Q8hW0VcFEwFMzBV4VUrDelDpQ8wPxqTs9qL44ySSo8gLorX8pCVpxI4"
    "mu/DzXUp+/B4nkIs4+EDDjl9UBpRRqFLNZWzlKyqYOT4kEpZlnPEXWjhOUtAsL3r33TX12MYJbxP9asd4ULIdaYV0FtyAkMFL/vY"
    "+Jr7sxVTw7O4prc82/zSjvI1M/op0qKqkADwC/JTAaSle4SKBHWJf09UcSafjR0ehSzpZsvYlIjOScw7LDnxFaK8OFJIQgOHgyWi"
    "jHJZNT6Slos72j1Z2pUjaVP8R3Xrub+jVQ455ZWb15dzJVYwjpDN/P4wNo0H6nNC1mAcv6VlSU5fV3YkIny+WVzxpfOpyLWsciaS"
    "5usy++OvtrsxTWnDjbPrJQflbiZemAOb6lTUAoxyjK4ZS3hdeRHqpKOlV+VnGypdjN5fpL5K6PkAFYQR4LrEee1JyPzGdKMhMbro"
    "91PG8yDdi49EvF8OBmccq36DI0os+7sPfRLte5fjsbeM6ng+jReCbjWVzeKEYEBh3d7Q0+MLjvzkJsklSkoJPBrUmCxPnePpfMo+"
    "Lg/QZTdtAUnNhv1kizJs0ZWP3vEpQ7iSCWEF9Hd1LjoSv59YNzjAQPmOnxfjshlBJVYlebUDiGpWpHaCfX7szcZx8UjdFcsF62wt"
    "nECYGZNlWuYg841lwczjsm1h06StIu78XD6VFKlxMvcZJ4gHZq9Wk3zwJACP1ljJWv+q854iyF70zmuM9IPTMqe19nuR+DtXoMNH"
    "pD9hG8C8u69EzDgh1E4xgV4fN09mElCV0jUVJ8J40iuLe3gsJxVxf4SUjJayRjTedou6HS18LP4GpCXXTkCwgXk07xKEFUWq5Nhv"
    "Q736uc5zQt8DsvE4IlaEI5/56CJuORq6vF2NM7seyTe4bOkkDRy95qkPAS1SBUfE4psztiqc5QiJBIjQI7V5UxYjGf6J2fy9Bhdh"
    "dcwJwofwE3PLJxzlpeV5a9cmDcqP3s/xAQT4/Mt5lHAEN1kXt6Q+tGFcFDLr/f0oTFHJ5iOhbd8h1XaLGckQZck6bANnpjo3U53D"
    "HR9kGDUu2MnVYnDcc+22w3ZpRMTm7X+RVbrdDrqx8YTCVZMQTbzbG/H4ycAx1W/gnegQtlL3mP7wvUtVy/CzRpE/ODrpwCrCpRUx"
    "AQ6RTsuhCEKH1YCkN79lQ3gNnMqE4uHkytWjXLjaeKPaV6HEbAiAihlRD6L61fCqLyjuXYHYDBz/bbvBcQi7G19Pr7ZOB5zohX/3"
    "jo4IY64dTc4nsy6tTnNtTV61Fo0XtLoZqzwmkt8BazNlOW7WDJIZgqQfm2+5D9NVFmDDyiI5Kn1ECstK5xaFpaUmt3U8slM2F/22"
    "W2507BECermh+DGeTYMFf/187NfIKSpK9BxNl6OuhbWUyBu1KyZRfxr3E3G71qCRS30XHbnBACN9WIi5eZ9dWIvXr7zcPW2RYDmJ"
    "oJs0TgVqWm+41p89C83flnJLpi+Hu+EAgA7wZe1aUMooOuMOsTKYOKwRQ8q8BkpqVBaIK+M3mh95xqXGg83NN8h/N/Zr1Bk5cKiu"
    "SFPxUg0I67KQR3bBgYfdIZxdjC2qcWGUn0wQsR9mCk1k5EY0AqSnbNwnIg6vPdDGO+02Z6UhFMMjf7jKvovsbA+XbtdbNiNDfnA6"
    "83/79/9qOq9kPve3C+NcWHOz5cugrbeWIyVEDW+sEr69TQg745RIJWLUcgqlN4mfgw77A10qekRvZmmSuiiJI0Q1zYdI5GDEsJ4E"
    "LkH8yOG4xznrNRNHiCtFwg8N0y/k2pznWTGwCCRMuDyXUzAIeu0KleewAP6aCGqK4kNGfu2GJ1YfTSbInqhu+Jmel2+EseH8wLF0"
    "oJhZ4cZdibBFk3twbUUYu34c547dfsDMCFVTIb+jPFDcEDWTob6z5RIqnAlsGDVsJ0TUmgxDH01OA1ozVhVXqAnUJ2xu3uPNWkmx"
    "6hihNW2DrDRhAFWVU/QRlI+LMpRW5JThfvFLOStd1t0E7AMEJrUERige7D13gtqcDzVtlvJpM0q8Ve1xjerykEYIPGcPqF6CXTeX"
    "VxNPlwrQ25No0EKTl/xB9hw3sVb8XVYBlrV9uxqyXblVKMqz4XRKRkZ2ZLbbT8PI2Mb7eicf4AH9PuEcGkJkE4Lzd1cSPb4GnUnk"
    "UmkM0YIjQxgGsVsJjDEsQWMswFTLcUR6VhpU6W2eakNr2WOifCWv78lWpMxU2+33Di5aPhWbuRj5/Ipt/5Ke9Lh5yowjxgttxmfZ"
    "Hrw6Mp4X5WQ2pWPHN9P9RaT4lAoG0uDE0AVCBpmpZWlzSz9xAhAEuI4r3SzCLbJNwf1uJnR94743DJX+i7oDMOa8dUySmh7A2Sls"
    "f3tbZtyIBlZdHVQXkOGGEro7pqbMIkuQfJPCAWPWKGY4adBio00bW2Dh4lPvtiHJzKfrvwAUlu0ES7V0bb91NLkZrOAFk+9BPrlR"
    "+6wP6apumT4qxB4OcnSca8o0rGxZl1YOd1SiejlTBEdQBkPKQ0kykD7bveNBL34ItAOrfgslHG5vBANLS++sFCszZKcG8mbTEEXm"
    "t8m0AOYsKvQh84de0TiKpAsNpgaDF8/kckG413Loo73eoJJVU01MNhIX7d2icrlwryUle9nnRbJiIdSPPNHe29HkglZTEYSUJRyx"
    "rCTwjRGH9jmUsROS8DCwH4sDGEpkj8H71EgrLJjL0oO2WHCCfhSeQn49DFcDXMSSsuH4O57Jp6L+2TRDUMWlrWB55ZnzuPxJv3LS"
    "ypXWQdtX+Ri3FK+IhaL8OaqkBQJURcwA5ZsPVy3yvrMNFJd+IOl0KH8yec7ANsq71WZUOmxwzM5I2wuZj+bNvUjAtADMGWHuF2F8"
    "Nw0Ycl8t6dIMcRsTiEIhL0YL1WC+UQznFY411V1ygspje/g5Sujxb0YBYSWORaih4ocks5pTDGRko6xaEMtnecvbnQNK1UZuWzRs"
    "b1JOhRPQdZaZAwIgG/w6rG7ILpQQSnHb+OJ6oE9vhniUW3F9VY1/9KLRCtzmfNbQxN7xvm2cjcp4BcJFbzhTp6TvpsNJd8nJRlsM"
    "+FW9J0RTUHqm+OAaIL0kLPlvvamQ32ABYLYzgDzcN1dT78OC7unrfnTZ9D7EeB58+S16m02wQApWZMcB3gQQxJLQCN+eea1RKCm3"
    "js9d699D2EAsJeXH3ghthK9kxgG/Q4ypjMZkpbO0HTusPw49L4K/6EZINog4xP0G59U0iiQd45DHmIB5kqp4YeM4Ntp6dI5uhKcl"
    "zTOIXYwXgRh9jjaZnsMm98qzxy4XFUR9IgR8wIauF2MJPuDlXiDB8JmSQ5Gl6NGps2cVbJQT+fK/XZYve2NWjm6kmMh3NGajW6OT"
    "Ho6jLHIX446TA4Wc0PQyscOgpsa07dZ/IvIJ54FyPGixG9BnpEKhcNjyTJivC1GcfbPFDdDVyFrw4bjCN1YdwN2q3aZhNpYnTQs+"
    "3t4TFis76xyTMcmgLymz5LflIlk/5z8ECYxNQIak4IsaarUsOxL57S723WXYJs9dwBnLGfR3B04+B7yF81MgQPqwtdDTN+N4nO65"
    "3i35TWf42YoTWVeG+wkNmuEHCvKjIN0KwNvEfdHdca3oC4mlkODJXzkZe9eZ2MFE5QOsX0jwVkkg2Q4x2dnXUNACotawElqvRAm8"
    "UW81lGQrYesJiaWQeN87APbtZh2taBiRD1E352yksfncJsbuNN2cE4dpNvgGdes9iqrlu3lHomQowXC8m7cvd+ULYzTerbEu17JZ"
    "m3LXYWQs3c0bVpP7orOU7mbNqf2gvJl0t2ATq+fk9p8zqiZoWm+pKbUbSWQx3c1ZVmv7MI/uZm2o/TiCyXC3YlScFJpPuok9cbIl"
    "kQFwt8ZauF1Exr/dGjthLSYGv92sXbAWgXlvN2MB7FfLmvR2a6x/6TawlrzJpkSGv35HNumoRza9Sa3IBNjXWm97qsfa2nazRsDt"
    "wlr0duuMf5N9qFrydvOmv+0iseHt1ln8BrhNTHe7xa1aW1+26nWDSg13u3V2vu2iYobbNVmM2tJhzs4Xq+sXIbIw7VbtUP2MKual"
    "yTZGFqnhOMrFEmi4jIOqdtHi8CGRB+p2UV88bTLxBGhxrBJ6dVBpM/CKrnbsCYGqsZPDdsZfIm6h4iJjJmU8YLaLRYWrTdZOKmoz"
    "P6HauuncQnWnEqwKX8m1I3Eov5ZTcy2tKbaNjba9phcEc1kGQb9+ogP0Qh+WrYWezJVIQUaIIPqc1cLJ2KBFdmF/W9iiKh34cXFS"
    "xH8wFqmF8GEwqajJjjj3vA79vBadqOEtTpEskapmuHR0CxaAQhPxqvzqKSBQhN47G2bSSg/FPtJC0eCtcXTTSxpvrS+PQW/45M3l"
    "i4+UUi6Y1mGkFWaOxic78EoTLffO12ZSXT4mNDqBGocZoPgCuHMTps+etCxvsfgk3eZVQyIjDdMLF1/NlLaQh6ufhcTm4KzH4IvP"
    "mDc77HFuxOr0fMG//ftfTf7yALBfLOPNFowEveY6jQ5EnidLts7J+yqBvXy8JonyIG4DZDVSkvnHxjfFazLk2lzfvNfqivKNPKnn"
    "7AItvkS3JE0am4CTJXU5HMFLWYdWFhq7CZC/8+L17sEfnr96siN2ttOfDyS+CsXH/JmPIwIOsWW/f0FPd9j6VoJJy+eH+K1F+b0v"
    "hQkcsJOg9wr2T8JRre+3KyZRksuS6xJ0+pr629dDGUpCPRgdiCSyscNPhT5Fg74rJsNMhMBe2P1YNog+hXUpD0DmoPSTCa+JPtmB"
    "HJI1+1mY6SM8ZqbqS+pcpFw6sZqx6JLL7HTN5cEt+l11tx5BkjgTh+vw27XPEk4PAI9fPH/6ahe8aMEA0OVwbQQ83eJv//bvESgA"
    "0AhR/O3f/g+y14NnM3zJ2KUZtvzkEo/kfFSuhctU4SNuzkFKaKmRn62QxrKgi0ZEjUDfHSCLjpZruHAQFDfgYCkq6eEoKeshys6d"
    "fLnH0bwvgQMQvad2NgGO4g4CRIXBGFiKCwu0bECKQY9/xa+NuzwiCfmEPfEQxXij5ZvLL8NhjyOhLtsLD3nZ3aTF0fpCZbP1unF/"
    "SkKv4dMfCCgl7apeJgEXLdHOOjPRM5ddjij8UHnvbsWgDgMZUKTdQdyhQXcWlcUIxeOLcPT2vZT+zJjEGJwNpYG4WinK3ly3KBuG"
    "D7h1OW6b4PY2ovfAR2hKhCAcrqgJAklKEjSERwP8qSzato5fUC63E58p+GFtZZdgJ7Fn7OMlObiGNAy3wkvKVeeehF2jSH6UjyFe"
    "XYwFd6Ta8/HwcAMnvk4reetUMweGmIE0tKlJ01cdBMVB5YCDw3Jiw01pVAxO6wK1GBy5SQZGOITWev6B7n8iOMNgea1JQEmNeAuq"
    "5OsefdxPUiSWE2fluQZq8RIvmz4G4q3+HjA//UPBLNYgcqSfm7QaRHA+6UEmeAtGfL8rvooYldAvQGLvsr9fYYlQ5DXbP5fNkhM+"
    "QXvRf8G5OnQVKq2JF1t96o86e+1pYhfkdmsVe+1pNqNJbJjzhbOSSuL8cG/sDANRcWNhX2b+VevwjE+VutSt4lO1gnEtOy5NRGlY"
    "6+kIIGqLN6S8fxDBL79rRRkx1QEVY92lKHGJ19byjf1iZaeN6Xluu3OuG2H3A+pJ4iD5PQ/m5sZFs2JgyhNHBEVZFmchbm00Y8+P"
    "2KprNfPROVle+7kSq3j/VoHB+6ZXr0zwc//tADPMGPdfYxBHk+mH+4/pj22mgj+DIfDG9eZI6Pu+BMCtuAHEeUQ9hPE2VDJCK6Q2"
    "+LPozeQdNGXiK9fkTfUXwnyq+VAc/yJns5XGSXcd/0hILgHtvDPSMAPSamB6KLaUgEPoSiOvl+ml9Zio83V5opc3aCLflsC0RbYJ"
    "bh4Sem+80pkmXieJ1WIugZNbAiCA9Hg7r+CgtvRv4pWZVRwy2dS39+HJ8PgYCkzSFpCMmow3ML6NRQ54U/a+88ahs8i7LjIkxVh8"
    "ueP0xpBOF7umsRJjgWsajYXcsOYTZwNa2/u82rtMlRAYsUDXG9XuRBicEhRHX1xJYNkO3Lx8tMZumW1kN8SdviuGw6x9FIMxj+Tq"
    "XLWm/ekqkDo/ZSt3Bp8KrM4YhRgAdUeRLEdJ+DjkOX02TynrpjTtI8tAxjeJljaMN+ui9EkeRpZgzrgYmVMmOuVrRAzVum9hl3uN"
    "ys7aN76+r20GdZi1UNEtcBZQh7H9E94dgtyt2Mieq0VOxDQcZs1pzxveQsdFH0giD6wWYSRjd3OUje9QYRCy4RXM0B2nEByUBpfs"
    "EBWL3hw+JF7t8pSsN6o37CphHRpT9gYSz+nxrVuePwkfjIFpeabSw9DqO6IjB8dVNN3U/PXEp1CKCF9M4hCrZiF4C91Zj+zDbow9"
    "rxKIRk1uf51JgpghYH4Bn9LHPUSo50mPk3dkqiLpyY9k9UMceorETDHuENnRM8ESFI8TvUhKtnPEZPzQaXjzFTvyVG3hDM2WQnQP"
    "RzJW0dRRUNusFvRD3lg3DDtpLSsjC4PizdpAoBvZ2WaD91fdCcHu+VmT0dpJpwBJA0HMJguiyhZiBTT8eR1vxAdWTRb7GxI//znb"
    "q6WzUHsWtr7qb7igLTQqiNfjE03fKybpNcs3wyFNoHIzmihNjvcP7q0k+GFe62LmXU5I9sOBEPSVn+Kmn2IoTrPbXHVgoI7/gzb2"
    "Tt3GYgyYXNNOuJCRRWfSz/pOfmPvrLyxd/zG3jGWUyZczWIxisSbqeLJujA3Lsh7fRShK0xO3P0o0jvkM0cuqg2NdssMjedx1NpK"
    "xm3B8s6qu08dpmA5GrI76G9fitiDjfdNcfCRs+gUvklszt3BzsM+sz88NAgnoFWDlSbe8kv2fqT+Q7Gqh6Snex40Win4pMK0T7k2"
    "b1TXoAJX117YBY1is2gZ2Y8jG/io7Vx7bQOVCYO9ilrAi4TzuTQDuxQPGfFglf67xaUdmGefqofBm2XOAtygKdoPB+3cpDiUI1gZ"
    "c2zNGkiXsnU+MIupqjSCUzCJjNnllX3HIpv4hS5Ul+6GGrqwezE8JrzvreF+xrGhErHK6zV3LJXeRVzk2aDPzBWk38xrNX9tQFi+"
    "trG5tvllQ0J48YqfIjRyryzANJIklbi0GQJmwfJeHd9gaKAkh3JvqNyykj+S1hIFD0ExYdls0hr6hJO4u77e5f//GSvSh8U8JYPg"
    "Epylxj3g2I4DJdMneun5zms1oTdXxMZ6KxFcO+68R0oaA8RsQUXuXqQiaaIHxcmH6aBoCcznXvoZCSi+vvfl4K7JomOCjCH0QOx3"
    "gzXjBe3hxuwPJET1EFG1gRkpXJwIEea0crwn+1updJwIBCQgkMjZ8VRdSDMDiwhWTSOxoauT9lrqs9CGpbFNsYPCmSN8Fl8XOIao"
    "uIc/wWV+Y98i/plYdfsjnwr8z/ZRQMEGUgU4LogOqsUClQLaKGd6yuf8ItzoYq95hlXjf9B6N9dHbAfgaWC0lU0AorhH55vuw7bP"
    "0bIM4YGka7ozIMIRgvbi222e25bTcGDyfcy8VRk8x4mY+ZB31dFCz4HBkstHDEHeAQzh4AjChgXnzAMpxseRvXrW7nOtDlZalR5b"
    "mgCxibu254wbWgUrZklcwTHZQ86R2//yU//XLz+u0d9N/fuPtzswU2mKLAhubgsKzY06yASz5ahbE3I0l0YYEHj5vsiJ4NzMWfyG"
    "H3POeWLY9THJd7/ZNDTsD1M0+s1m4RAc0OQJyabuULiH8fyUjkeFkYq8yPze/lwgwBr9820qUaSXt27FFPbPooWjOILUCRlaDraS"
    "I+Wa2Pt5P2TYw3RurSBxZAczIHCFMBwu+nvfAV+YvxS7r+9xoeOfbhEkeA2CTBdIn91Alb8EYEzoJXuQLVukj2YzMYn7SBNX2QV6"
    "l6hkceGcny9pPLlI/eJH2MGBRtcfDMEQTGcwRvErzrft8nrJ0WckGs59ct/0ZH2/JSGQLjT59ncL4/hboXVcPDk120zkXE6QfX3q"
    "ZLHDH8mif4PHH9VmW77zvgVhyO551ll/Y9fv8b5xmpgsLjvfr9rn+hnlGJ0+wtnRKTBoRBGubLA7UjRyPVT4BaS0pbhTsCVbjLDB"
    "qHjKygF3Oc0qKBhYT89o/WSmfjJ1sUgrpOmC3f8UMedekCXv1wk7A6CLb+GtwzzoLACLjRxJXzPZ4NjT70v5ceTKrLSU8B+EEGaD"
    "QRHTqAxx8wkF7cFTUzKfbTuPQSo/JjEaZtWymqUvbI4OT65SEXNHM1H/jJDNX8ialGlTMkoA49lYFy0dJ1jE7cEf6T5XCnVts1J4"
    "LiYK6MOUCr6l/nqhFWWag64Y+flt8fW6e7h1q50hIiyZxgsUO1D/f+1923ZbyZHle30FhLZHgEWCpG6uAkvkUqmkKk1LKq6SbK8e"
    "mtYCcaFQxM04oES2pNd+n/HDPM5nzAfMn/QXzCdM7IjIzMg8eXChWB6vnvHqLoHn5O3kJTKuO3zTQ2l2SE1O5JD0ETiNO0ur3bq2"
    "k4cOZ9hsxpdTv+8kQX9uxNGmZ6tNwEk2WaWnXt/hBHAqcPbq8vGWsbz3OdFCfc5T0c1SD/vtuGezDmeMFxs3+HvfYIpKKxLrtVFp"
    "13asIMsC+/Y2yknimlE6zmbA2bZpCkV4XKrhiJ2j1lIdOQT2DJou93do+lsGoCt3RE6pkkFykkzMY6aWBAWjtgnv9bkpjm7kJ0vZ"
    "fEY18yT4+rqX/Af0WJfEXo2Btlc01wLkLaHo3gAy77UBcD2C7noouMsg/xK4CovPez303KWguLw3NkHHHV0THXd0A+i4oA5/D3Tc"
    "0Y2j4xojPBrHMVsCkErmrXedGSBKxP5uvFnXSXOVc7lDWqvgbXfu3F71xC9zgnNJs66LjZrMMtLPhongT67DoCJk8FH9/m5m1kfi"
    "grhs2q2NhbXjf1+A4tE/FkJxAwT9MDv3jgLg3JNUa/e8/GkW4+5ubjVQLCS1jZfEBKE9qr9U7ARoWi4AZNsZgwiSLZMDJnitjt78"
    "F0TgLhADnDp38AXk1DFYsPaSM/UPjEHs6PevBEQcOUVaB3U53chdkQ099E7HhWNknFf3Vu2C2QFK8zzktDMNKuMSDfOVVB8PTa6X"
    "aG7K3jSSdYdjpXOOVxPOL2n2IXuJq5/VLm9IPUAXwpsUcNu995BUKG3NiXw72qZRuR58z3uFT59s9msUnhDvENmgnBV3itA2jN3T"
    "Fo5UqR+UtiCP+6Jy12keeuTd02jzEiI4ZtV+Af7O75p47AdUsAoTvCjPSX4XFhnYb7v9Gs0y5LOJ+TmW7XbCdEdAJS2t6Y7qKchk"
    "pvIa+JKYaTFoOaqq6ZGW8BGEximBJgFLc61PAZBKaH4VOe2OCVkgHeRbfmiI6r0sUQ2Fs6TVAn/GRFa+y1FJmg5y+bli4b8PFc6k"
    "15mzQWzLWbKgE6DRIqcte1e0ah/x7+faR4iy9A92N/3DE/VZpzgIBhLngkHapyYyj9fh43TyOQunWqqEaDWpwtWpY3oS6iY1QjyN"
    "djMYmLIJdvm/4NaB3DQOF1GIZqznIMzl3mTeNwm3DMqY//0//vY/EWMz7BLF66vyRa8yby3064GonShoJ6G+FOS2MXAv1Xk7npJJ"
    "jfan+QvMBF3iyE1Ix1XAviHkkij4jpQZb7kriZ3RUKd6fSUJ553N9R30btWxftM57+fmBWF8806DoE1dhDCMKuXd6KfMzt+HDpwf"
    "oL8Zpvz7WjKHjFx3Mf+xgk7w6h7JN+SRd2u2qTIjEuZ6Bf8h8yLsRzkfNQ8ZrRiIKcmmJfXEbd4W8DBTpOHTMld9n7nWMRQlTF1u"
    "ohr9s4rZSYB9e86r0aFmL2V0emtE8FTIE1X8n0z7XyvnXJe09lfK30ToOX7Xvn7XYfhU3nQA8SQ/pT7yRZ+Svpc3XiAZRCtfQM50"
    "5PXiVEu31V1Z9z7AH8ZImkpCOUFSnIdmyCHzAuAwmdwN6UQXGFi0c9/+VY74CGOoThIiX9QwH9Os4g2kpaSPRyv7qB/INDTCDDSX"
    "5wzJiWHCHK7PFsr4NKAwYQ8fJpeq/xwXfxhyPt7bZZVK9HoZY1ir2EhgDsedyZVj5hImUUGq448tMj76SlKqbhuCY66x0o3zmWnf"
    "eqvshVtl32xTpHliMGdOLM5WbOUShkVIURH/T6LNmOuXmRGLTrg7PI91SqZQ3gqQ52IZwLi/OY5GLVBSeD/b7XTmVIpciHRaP6m0"
    "yB9gkm8ZXoxK80Bs6TvuZhf9ofzecjHGrjHOk5EZ9hIBJgSM5KmO3jB5Ul9ePk97ci8zLIT9g27D/mhAZvs+O9ZcFETOmvVsKpga"
    "z2xC2qcrSPs0UhRNnQir12YVTZ+WlUTVxDydeitZBG1GLHk0vzjbzoggJHPZdiRwnbZSALXoFBKO/0ETqzNgC+fjgRsAoE7AtYhC"
    "8c386qbz8YzWyMcjFGZFPp4+7mRiEWHsOO5zBpZcIg7RAaMQ0XXYRchJqF1z93yoXMoEcu3QGraoOHcw7w2LBCKAMX02xHzAtsmA"
    "JRy+SVClZD2Sg8J7nsyh78kOJh4ANQcfUWCjXgGLLIrYMaawXwcOe7QeHPZoIzhsZ+qpRMMeZdGwWbmcw8K2xn0WqU7hU1iwdzGk"
    "JHZB3jGZAPhyJF3QZEQnQ48EhWTopFP9K9JTT3rGQDTVcTMgAwNzsgZqqzaxL2L3zjj6hCuJmEHTY/7Ct01ZP2Yf1ibHsftdhJDN"
    "Ve6epNjbE3pm6xjdF2cT0Ir3ThijwCMCe1aCGtB3++aNPncw3Kw6UxVOCA7wc8Kld6Nh3LIaCLx0A9dLL0l9zj5ejj4He10JaBwk"
    "cD9GAa/yC67GZB44DHTWzMHVwzy4qMcsS90o/Mjh9rw/W+A8Oz6pccEuUHs14AgqsiDSBYCjY+WYDaR4PlnmHkNXMI+AT9/FemUv"
    "Tuqxgb7qS0pHR5CWQf+ZDGGBg3uMoCje5Y/4lpwM90jmLyLc4w+dRNEqqSvi/UIfYb19om2tZbxikEg72vwtb1Jp3Tj74oEoPXmn"
    "xijzYS9TsZK/eBwwYANb3rs+FJLRAyZO3LgD3mUMGV75gcl4pHW6QqDg3QrFjfryPV0t7+VsJgeQKw9GhILTiJrleVhrhxvp3R98"
    "oz1JfdPBicZPTjQPWxl6POrBiTFJJ5l54GnIznncsZn4MvL5rwfrLwoW5+ESPoW9nDMf5nwXsx99b7dqL5bn8UvyCUQNqaAgjHE1"
    "fSQnG+uO5SHRHGdOMwj5nm9OsOepM9uvk7Vg9CVZC0ZR1gLPb6yftGD0RVkLRv9PpC0YmbQF3nsnm7Ugv+2uExK9dDwkCPF40CqJ"
    "L+zECcYi55JoykBxG4X+lLdNgLaUHS+Ykc0tPhuPoi+R2dsQabLBymN7aCGVvhbMyVi7z2le2qJtjss4U7SWEFOfYlY2fQaFoCom"
    "T6Bzd+d7/Z6wMLjiHbK/fFAm9wBWdYfmnDEs8ZckMoCOcAUcstqEWFDlYt03+FkCMu4qhpr8K5CzVdhrCSoe47hlZ9X9DHPI2hn+"
    "2OXQm+ofx0odBL9hJqsxu+LYwl9mZ5lsVLMo/4RTXgzHZ5EpAn2SsDxaWNghp2e+XbI+Ru+KeZcRQDrt4ZiI+c4vs/7Z/imFqD+8"
    "v8UQGBiZujxlEsFZJ7mZuFwbxv3Q7imnWLOcRZVurel/erzW6WXkF8heXbGmkRSG9QOvE4N6KSgdaSqp+1vxUstaef2x9RObdkEP"
    "3w9JYrxtMVOvxDENHiN1A9Q05/NqlAKRCw6PdCOVDXZe5G6GYyxaA3OQo5zINmXf7XL3pYl6E7SmrIlrvFFIXrrFGVi3aWfPriqH"
    "eYXffmLlmKw5rfXl7R6Gn+2vluvRS+0cwhAk6irSrLCDoCBsThVbvi2+OEzXAgrmO4LrpXAnZmUYDYYhxFpqWOL22kGdjJKa/3U6"
    "Cea8VqzLa+a3xJLPvu5u6WZVfGpyjC4IWBzTtRYl37gzx/d0gDyBgC0XEiRFyOSBqWomm9Fo38vbsQqIRs7zErBrqx3Q+/fXwTX+"
    "6Z/dAuOnupTqHiXgAN1HEClF7xk0Gj7svnSLpClquxw/2ZKxqkc1XV7nScxmFzqBLg2bnnfPyxeGhd3szhHryMeOPjdOYrtqnqht"
    "NZzS1ruFDo2lNZq8qMl4Em+FVoBnFjYBBQ3A+ud3GDKtQLkhm4gPpB4iUovgw/iImTPePc84e7rvVqa07vDD+cbW9t74Zx5eVXrV"
    "/NH69Txzj3Tm3DYo9Mrnt02jw+cssM1UIyBZ6aJFnnPkRmmVZTntMs8Rjrt0cecSyXq91S11Zdb6mktd1aQhtEQI+BggiA4Y2sQm"
    "+h3gF79zCg0+h/Mkax4PDIcRC4JW8U14W70lzuXMcg4qmTj2BzBryLmo2rLQr7Vdd4fKrih9YagYL/2viXWeKOxF7tlYau4uk1r5"
    "pojk1i7G3i1D4Tv55043K8ByQxBwPM3LgVOdrhpLZSTa6ZIRnVaOiJOZzi+yAp2VEcLm+VhbKWTw3pVMNF1ONFBKQmOyGXAzZ2mS"
    "pc8JYIGVc03odiEGoaE3XufULYVEZTvrXBnPnnb0M5w2dyTl7NFfjvF9BPqsdzrnhNIT2wyR3uyUxWaaOPqorGXh4OtyLNEW78NI"
    "LgOoiMcd4KqTqyiQKEHVioFSArN06eInAl1kGz4Y4kfZjF4CKrxzvPXn4uTOjie+3xHCZ5+C581haMliM7FcksyKlM6igzEXH62Q"
    "zGm0PFdIejZQux6W86nOuwY+MkVsvH755kjXYov8bs+GhDNIcRA1l9kFWwz7AalNWtHp9Wl2eMhLEqpgWTojhPQlWXSqPiZc4KXv"
    "UQKPz/GlSICTr8kNNQxz1Vpk0BWGvTi+CwvtdWUhi3r4DCx+TXKGu9h20vIw6IGj+vR9iHNvsz+eGLuR+EEEAtpbY3/aWjVKIgaL"
    "bJ+0zzgUzM/E3lH+Oz/bZMW0u5m/snsqTIQZbuKhwrD+fCyIe7jgUTEa3MSdYN1nNISYyYIZ2W6OsJ1p7W3PGAkNLwxBTdPMu+lw"
    "ZCyk/Io4fJYUJ0G4ahn41UDUviOVegp9+8HxU0tqLMOC/ODyRLpb8thTY1xCRHMBL+/P61YtHAT5LSThpGqD0Xjo3yXm8TDYNCh0"
    "df55W1fq0YCfsbl6o0w7fKcuJhrhbJSO3aBx1KTf0scLzvC9/9WNZbx5MZ2eR2lu1kxyA9M7BRKPh4Ul8VPm44icIHaMeqMHhPP/"
    "YHdXppj+X8/9qvQ5PzwtZc/pyhWwMlvOTdwdIQdSxyn/5GeV7q9rYyktPVPVO8DhmrnE8WtId+j4Glx+Wu8JdmHMgTCVIUaCtiwR"
    "zjb7is9boPwQAUNGJ1aI4bFl8UFkBEukK3F+hIdEwa0LsDlCY1CDXWEeF7Zj5tZnyg3xNUNMDRsryFABpIYGUUIZkrY0nEswaHC7"
    "3mEXe3eNSmWcP80lb2cG5yfSNMrExPJHd+M4uS6aCTrYrnciPgiPgmswq3e807ArjOsexkui3/qLRcTZfPieIZyhtIe46quhTOxh"
    "xu2uCK37R8zr9NkQTiFqN4uLwctTKY0I8GThyeq61GELLEgFKDD3aK9r6iBia7zZr6cGv2HPXJ1hEAwGWViJNePeohg8T5ybLJ1A"
    "mj/KvkxUmU9SnxGgWOsXKfXK7JxZiv7aC7H+DXaDl5WmZ8PHqGySzdR27TxtYuGSedoO2doyRqnVaduWqJAy8G7QUbhjei216FeV"
    "yh5GhFuu4LHyTCL8pExppOfhpjfU7UVKvaclbZ5qfKrUefK6Sp/3j0fgfHnil2AVb8BjbovNF46LjID/rHMhOxxGsFIf2duxzTHw"
    "W+qnJU2xE2GbQ9xDbu5z8g7cEt9H/IHMc0szfLuNfuuWIxVRWm+HpGVAOLYgO/TFkJpouzZPT36TOLYxPgqyuKHlcAzw17F9BPBD"
    "xkTAttz7PfKhKzGJIXzdOvoUWNy+8zvYELAU/sEbTpL38lytYamamwiY3Lotg4UTj2aFi2sbr2TiwdgveQskYe7zFYyd+rekL8zD"
    "52r8w7GfR59tTCYdHrbulc0/Rm/vPojexikU6f29XQc5l5bSPIJ399r3H+TKRLnNqNQDGsdJnMN+5XpKJlO6jzj5+Kb7nuZ5XjBd"
    "Ou0SxP3Zu+Ev5+PJ7K80tRfvP1xe/evde/cfPPz9199QC5zLDPnrLgYKd/UHspt+/Xg+p6RZe/d13A46vzu/momhXh+Miyf8iEG/"
    "ZMB/BNtRNKjBFMDKoEzRWw+NyDBTc8Aa8sCP6R0Q+H4rf2oxoxkshpwqREGKwO9qGiisjnDJiOHEn1A0WFz9ABVz/JfO9r/ubn9D"
    "jBlAbyilmIGR2f60/Rt+bMHH7+6adj2rpTmeyQPGZiFGGQKPZJgvHq7D/JrHFR1bU824lEomXMwrgNVcnBKc2fBUI3nZ8koDcpcw"
    "suNCYeiYNb6o+zhm8Z67WaVDSNwbqR1UhP7/qoe1VA9OZRBpDP5vSfuda4j4LNh72wTL7+SO7opKanuOTKmU3V1gNDSmDoK2LKmP"
    "r1Rs+btJ7P8RBPYmI7ldV9iOjvINC9xry9ubquSWCt1fInOnAykL3pGonZexQZarZOrNcrmP6bN+pVzuUIbeqcjljm7DlqtMXs7F"
    "IA6PBfylTY3md6LMF6NPCDWvoW6PmQpJ9eAhbOq1d+KPpQU17a7hJmszAk7fa1gC7ki4cGZc8zXjHFZKfzIiI9B5aOJcknHsDDRK"
    "qSfzrBxd3uNhRYQdRRmTrxEV/74/6BBVbxhRhJ4qHiij1uXQDy8jUzaynlxyTgiR9S5bIu2JFHfJXuBkWOS6+Ft+BQHwMgD2OUHO"
    "G1vZhq2DI1M1gwMSL98n05kBH9N0b2JV7uI4CoQ9XH6RrYXmcptjs9/1RwQqWijWLkf+1t/WSfVLbV5i8bllZipg/nLd9giLdNbv"
    "xS7JkRrCop7gsolCsnwk1lROX61hIsnbNfIuYNQC2L0YxJ+yUstn9YY9MoI2A4M6Ei/fKlTKy/g8TQ2OfC1S5Fw2K9D3xfcfTMH8"
    "8aKxK1ZOmqImxedB4UEZnM9PrGVgKvBk9MLglCVQiNPYTHl9xRf248VIDrhu07bfr+uyT7FrAZ3/Cg2b9x8v2i7Rc9bxW5IUmaQA"
    "NAqXAXbpgPSNO8hCZZlln0Kk2HckXeZqywm90CXqRPBU9pgOOQK0QsPEB3ykNxzafUoQxvM6x3Qs0yzR2yVuk4YwmVTa5Gw96TMK"
    "/Xw6cimwqV+Kb512z79bTDaUCKjqbEhxb7OLhRWJRJahN/oplTEbphE/15CnXpLH7UgjP0wHA7oWU5Bsen2j9La89XjSdtgZgzcg"
    "9djOfnn2Vgtbyn5kuqGOooWR5dhoGxka4zZTmP8v20rRF1SvdWaRStcjTyW5s22+05Ysy5St8h+X8RT118OzCRwqLohUsNQsJ4F+"
    "wL1XbiJyWo4mfMmZXcUXBGUdL2yxvgdfyjVjsMs3JkmuCwSxC3Gk76SPfEu3rOheK1itMLSymoEUmDmvO0/6RjJ5BXcmk5rOm6Ow"
    "XzR9HPzcef+C+FwT9+120avO+5uWRKizpYLIeZUwMcFYgiyh1gsBoJL4Vsi+TzrjP9Jmo0Fy+GcuYE1rEop931d7SX+Uo0D9xGgV"
    "kJV9l5mAV/aI5pUYiPgWcJtFd6f+tflxDL6B8TShUSgoDIVIFHahHMXvEnvYGZXL6rBIIJMSoQ5HqqmiprreQgoQlGCo+eYdiV5A"
    "DKyuNiCb0tuFKxeqQmlbXesDvX07okeT7lXU45+w+UMwW64mFXgLrRRYOoNswKdT3M+KZ9CSR604IHjfjnqqFW9NgjQ08eN0yRxR"
    "aM7bLnjDrx+EGt9dFFfVVU7p7dtZl+FQv9Fa7F7htPUKJa+49FUuLxaQ/NZZ6/1wviA0k0zM21kk00gCxzNWtXDCjvCH4FzTn/zD"
    "Cigi6jHM+VNiLSkovpks0Mvh0rXFCqngig96EKjB7J0vL5eJwcfnBYwatgna5Y2BsERCvnctukPfFgKR+xrBESQ0kWBySjzsORRx"
    "wFlo+hAVKhi3+ISKz/8078xWuM+Fjprl+tE+SzcksRM0hclW1OYc7x4Vf8zrWEQ1tLwInAXZaLJ7P38zoa7cPAHKjLJF/g2T4t+l"
    "rcjVa26zW5mi/cW6nCqJswWN/PlkMC3fnAykRKlAsNFYYyHbQ+uE7v4w670Wv98ViyX1L2acuGS/5kg4fG6novBnfKBRh8wyM0b3"
    "8tvzYua3p9R3TgQU5wkMihlsIGzeoZ+nF3RI35INwciKOtDHF8A2MCtIxTsXGumXrBsV/5kaNdvedJO0qwXjU5AOhWT4/nwHLcSV"
    "I7/m5HSZ16XG2ekZL/mQQVJbeswmSGt9cUq3IMcLNjO9rHvsbOfNimaWnT4qmN1z1G7/si+RV0jdJUgs/Ey3Hbs29wiNAc7buhUE"
    "Qk08mvlmHsumbc0o05fo4+1ebhE8OaPYwTcaiz/ukFewNlYYz45b2FxuLMjom+8YQ7otI4WWBV4lKMwW4k4NO6DHmiAYmMi8rHUL"
    "Mh10+61aAMf6Ybj4keAXeYdx1Q/9U2haWckK+xhuDh0lawf9QP1svS8dU2gXKdW0Jr4DB4bcNgvBS5UktPSVTvdMquff7TSXKON2"
    "/vJusZgVh21NfXcJMPJL7K8z+sILyqs0He+g0csoTon1wgbLTLPgTmioo1EhEFa0q92YCYGyw3iUnQ+dKwFCRFoulXEc/BD7TZKm"
    "lGjDQE7FBMHK6uZFbAQ75pPqzc4jnOZdcZwlrBbYHdrmvxTwUIf2I95DrRDiSkhHLpkMbBwMrsYzKaaj8BazHuEICF3OqgUiCau/"
    "+JXlfytguby0jpttlzhehzrgeNe2gNU8G03JeyHH9nqcgsC1tgPATRXTy1A3rmbMuCa1S4xvVDXhXpO6lvNNqinr2s6xuq5UzJi2"
    "l/G1ccPeVJCMJubXPNzPA1ebmdqkluGCfYWvfQ3H0yaVLCPsa33zwOlgKtU8lYpS4YlZRpefbcM6r833+jgzZX/pnzz3a+wT1YPN"
    "sgkq/lIQWCbn+inpVzldIi6Bdp5F2GJ63M4xBCEKzkTx5K50H12FDltyYz+qLSm5n4ZiL7lctVUYJeZvXds2VRpnUEcR5nMgXjdK"
    "TA/HznAhvn1cocDsSHCNGb//03ScznHl9tFLDM471MSaa5uXULb8Kn4GPrqbWCOuJHOK6aBy1mxuksBufe2zuqIQsQnvANcEqZZ5"
    "agkmk/6Pnr8ikx7dAOS+ch/XztdkT6FrsIis+DxJMjD6rzdpx2tblliatmIweJgKifiCtSwJMG5zOFvEo7zsk2m9LO2gg8YSgacZ"
    "huzeh/5KzUVICNZyxDvCeXAgUpO6HBZvRSgI2c5e6zXmLBQr91xJvSgdVW453xS0wXXwG7zRDvUwYWEOS8OoHfmdUcDyqAJeF2wf"
    "a8G9UpxNg8OFMAnVrYj6uudb6hBap9fxtiT8u2oqqokmJaVwatN+pVnIZa5Im99IN2o1+EEuvTFjkFCGSGsjXkZJGsJIZWL0pxcF"
    "SydO0dGIkjZ4lU/JkMmBdah73BP1EAyXjfgB4/ZxYmO/EDQHZ2EgSUJAc39696XqOzXKDuhSSfMA+BqV7pcljEM6JaSJU6egszgL"
    "XJyEARdxKcOJu6CxRf7p/pOvv3/2LMordzbwNaM8PPSIfKbgBBFaCrhNy/K5cXqW0igM5pPvF89KScjsKHg/MC+S9rgxuPPZxawS"
    "2/klvIMvFPN/GDIChgSWBuX/3//tv2aBp68zJnJwnSwfFUrYcZW3H7mCLxnr37JjbUyygNQ+wR9xwtuS5O/h/dmluJyxiKogxewX"
    "I97aez5lYRFjD1kctPbas9ODA/fcz08MyH0gINzhk66Dg/2D6ImR54/OI7w7SGDt9j38MnCY2Gkkh2Qd04UbBrM+WwYpGRa+Epb6"
    "DLDUx8twsM8IB/ukhKUaSbarvvBali5d7mXudsGQdZrLrk3HV6AcGVYzaw/jIvv2hDiwR5yRrdruVu4dgCCRPs6ZuDy/lx8Gn8dV"
    "A5FC+aHcubmhUAZHHkm5qapxoYYgX35eZqgIIXbFe9J79dfNAW83wkDNyLDE9Bl9IPwF/G3ZCRkUdoRysOYUzDx6/5kfhFze+KtF"
    "fNWUoY1KFmYa8xtcQUFPq1XEb3nfyYH+aaf3uECNxiD++OEYYG2bWyklovvSBRbGw4mkHJ4CFDU+A0f0337tyes/ShtTuGhPp4wB"
    "gblz8Svedh0baMv8tHyFRAYW79vS6lLHcB3Ic65IfJc4W7MraXoFuMe5i4Be9sFGWjdv522cvkKzxfkQvnXtqABg1tvQ0dG2TSsd"
    "WKTrgR9MM78Jgmy2pofU2t4WLFmTWfwm3EtYN4iYThEyq11LfppsS4J54LWwq+O8zPR/yacF/y37P01EUuO0ZxSBMzpXf07K5JOW"
    "Va5farxEBZVAt3w6E9UH0J+EzP54Po5tEAEMtz96QtDqC+u9Z2VR15xP6h3DHYka4zsa7HedWK7g7Ai+8UCDCG/vtSYaBw7PqVSN"
    "jC0QECkSoMhY63LFM1Y2Py9a07tfq76mVLVTbKPpU2p6q1aqjiPgx83Zx8PEg/oS30Wesog4mc5+FPcNN0N0XvV5g+19Hmu7GPbg"
    "Hza6GJOSgEO0GTAIqDXvQIzoB5TSRVCdy1yWDEbCPPosNjLiY5QHl4vtTz+POiQZ6W9E9ozdH8hCrj9fk8LUPSYP9cERQq/07z9M"
    "uqEgbaj+wreMUj9Nor8kfA4j6IAvXIXMYmy5wvjuRg7JzPgVyNpNDCUKMRMv1ia/24/+84sh2fsS0E8T+8lVAkqVxp8dxkkKJY9S"
    "hbgbA1dKv8c9ySITa/0aDcoGB2eqzkhUdJBzB9Pwmz+oUrYeOidhGXUIY3BJo10sg76XcAZ9mXqy+3xUPy7GI0bXzWbl06bCffKa"
    "E0PI5DtYafuspqTBTHmzMi+fth5L8KM1MvKNksCc0bL8euGwynlxDowZfg1ZpOriea1T47VBvppVTWih/aRIUdHylm/VcQ9xPeu9"
    "EM88bQpxFTU2M0yz3IBLsd0NUQKyNd06vGhM8yMbXGgvpiRxAxKkQmov1c/hr7qT18z9sXjtqzWmXqkcXU3kKhHfS/tV95Ljm0Es"
    "k7ul1LUQb+ndQIkJbqseTz6cPaZXNftQ8fXto8hmsHIUyUSuyZok0xVdVNYCOvoeGU+v26wi30cNvtq0wWi1qqcj6uTxtYLYc26H"
    "2dSxY7BcDLGaV0fGRNn7ucauY1VrGoM0gBl4PJuNrhoii5HHgGiMkyC2LKukAhgiyBTZLPq2Mmuq37mDXrdlcCxVUAtt/GdLo+8L"
    "F4ZfVAc9GC6URuzjousfKXkxGH1pvte8Wf9evwWY59hcqDtz+vERS8zVIt2ZxSxA2GVHAaE401cqwcVNOkf2RLALa63yPplea8Q6"
    "s5awR5mkP3sFlqLWnolzQ+q34Dsqfz1tENZcpModzWpBr4VtfApfgnoznkyeuvSsCUe3/om2X+ljwJhS8Ldyc9HHtupJj8o3fmGX"
    "4sPOs8veJfA+sVPsg4CNdQMNHX2YV0sxXACsp7mBvvCQFud0MdJ+GlOThh/ikLfp5NDyQ/JsMDikGYhLq08fJQC05amof9xkMMtY"
    "Wne012gDTJEKzfDpAXXv+M90EGnvSbd24cQw7PgyP7E/TBtMiBBUiCL7WMNb00n5Wq6sousihzcaIvZAPEp+Uh6oUZIUnNskAsVZ"
    "QVhnKs9YugpvOh1fm23n10Vymp6/AkCGQwUPgf5lfPDqoEDBNGoBwIDau3NHuRSAZDOPr+9dJL2NEczMquCNmknFAzenGC8mk+TW"
    "ejrFjRizG0HO7OLTdpDdVnVkylqt0ZqaICZ/dK2AdYYo7X63Jv1+7y3vGnE/oBf7G1xDTirdjFgJCYmajPn2jVW1LqUjK2jFImB+"
    "G90ZEyOfIzLHEkk2497U7K6ES/pCqZXDw7FMjM+yjgjbrAwJGBoaMjTZLvkX5jbJE8n9Nvn7ZKvzELdkPKQQ6vVPMkC8t7j8CvJt"
    "qLSqEkCn3VMmzXdqpiE+Fl6oZepr31aSXzAH2prkmGVR3dHm2psQ11w4MCUOUHNE240oNxzlO7jNMrH+yuRzlJhofCt8J9j61iA3"
    "2vmUSWxfIZEZrfMDwaaQBuqC00hTOYraDt/tYDoEGU7jvFO/kIb1RfJQPvxn5AOTi/+l9zsOOeujpb80rYrpAho7HZHjQ3Opk4pw"
    "cHxE6crB1G25meKbyuBqxH4hGZ6/shVzpn+ZnuIK4DWKNRqLNfwG3ZXE+2SCnf2Hn58/mZJFYEKEpbGAlQprvuPsnWRcoELEODGi"
    "m72oSjQ1cjOcnredTlipJZLjuAD6z2U9kYus9BcwhoiPzR6MItqUeGcuZLeAtGcaaKF8qRZJGD1fn/OiTEnmNnsGXY2s8XFsi1y2"
    "q6rdcvXiyzLcivXyhRgbUJJPXeeC9DO94qI0OEV8ZxIM3+5uHGyb3GqkXd1MwApXW5oTT/XK8+Himmw9tMLDbmdk+XpJNWR5eleq"
    "JFKIyvl6XReoG8kTGWmNOyiLMkG9fc2+qf5b5ifNAGzXhWe94U0ProsSS4OMUs33kOPxiLM1dEad+Tge4GDF8LIsB1f8afIjEoWv"
    "Eb7CTIhPHxpNjur6v3RDBNnyD5NxaU+UlkSNCtcPqt5KTU7CIiQuuY4PcsrHQIZijaSojk7T8LGuMBUY/GkaLCZfwCSAbTKHNYXe"
    "gkRbz5z3ksqtpBGNBuC8AFePoc7SGdGRZQmCb7S/dRRbPWc2UgEsK5avUGwlekkl5OK75Mzp6jBqZcXYepvRYd5IfLu3Mq6v/zGZ"
    "TYMOqOh2Zn1OhR3bGW/lUaTI8MD+q8cIbZIsqDl18HLjM1DhxiTQDmdke6wwNz97/vTF968hf4h7Ia3yO83IwHozTtegLF1dXSOQ"
    "TrEviRyUMtRPrFoHGRbKLquofPSuwY3Z1GjM3AqScHfGIGvcDbJ7hVezX0ZkCuS39+89uMt8OoJKE9M1BwhS941McAZANfFp8kuV"
    "gvjpIp1msIts1STlIF7wZ2qZmARu1di3QqFx4zGQZIvgt34v5lduuWQBc/bt1PgDk+7Fv8Yg49fNpAuKdiORA9PcYMWOWJcbbu4d"
    "S/Jtjd76hyyChQniNssuxThBESl+JyZGJ9P65sqS6TzrvcsuXI5icWN3YLBczMVnkWbLuizeNp4w8Ll0voj0oG6yEyYZOxc9V25y"
    "MTbul9/uLHqlogcZ91seivewTeyVc+uMa6JVH7nR8oIdaln8wf7rEm9W9lN9xdHw0H+4ccIzGSO9vcZI9TspjG8ahs0ntjxsGUp5"
    "2Hvf3G3tPfy6tdeiXOrFrD8a8RF4pGbFaLTPj64/Vjc8ISQMD6Z/MERhecD8LjfinyDbZnyd1x2bmrXdgISgxQ7ceFRqDj+Pjx1l"
    "qB/hXxLYjplU0YM3T47kb6VPKMNOC/WTk0SOnFYgWpZt5FOo4vxh4OQkoIOgCDwQ8RXgUofWSyQ+HlRg7yQxrOfQKNUHmRs5WOPA"
    "0Ak7xVpkN6JQbnKHpk3GnuqP6g8fPLj3ILPWKFp1pvSq0C/PnKEjKvDl+1Kuscxxx/PcycXz9bp1nuHocLszIp1bu9tnO1AShIAP"
    "pOSqYVD+SlXi4v7mtVbm3visx5tYy6ZjdKMRH/W9r2eX+wT5TZHI8rvTxdi2JUSR6HZje1seNSsndZl3OvVNDur6RYlLejRcYfFK"
    "81m8pwyuGCltovuEIckjld+IEaLkU4/quxRxcPc+/V+d0xtgLckWjghritijSbyY03W2eCKBGvJ0W9u827rvH9Gh7RNjhjFfENLy"
    "wbezDt2blMv55cPaw9He3dre3Zd7X9foj9re1/Udmg0a3IHJmou5oKTpIdm2eFby/dWMr7twk22TEZf6wq01HcFn/lH9G3LWN9Og"
    "+RJkO2pj7j7j/uqxmsd50ZEnXOLkgiFImcAhG/+9Csc/7z4Yuf6Fu180M57T8Y6EbjAg9VWebYf0/20LBoFmAfOQLVunTANB/FoV"
    "T9GW8iohZLvIOKal84BYh0mP2Sv6xMKqXJS1XTITCoHPFaV/w62lHNodOJcbRwbhvmRAX6XLunH4xGKejS5YzI8d63UCJdbAlsr4"
    "VQ3qkXqeY6OynuhmYo7vLOa5thCa1XTe7PO4jfnxIAq2YARmAenyVPLQfI8GcLYz4RnJOfQKXGUsBRFvMc8IxmA0m9Z6MhHXdCqM"
    "X09JI0hL8HpIeCOTM3vouRwJdPg36/fqDj7JclwGWqzJ4hVJc9r5E+Lie9xO08r0aHxg5oG2OQ0mlhZvH0c38MntEnJRfKPupy0z"
    "B7m0YWaNyw0bcYUZ3mW0xmmGlu7pL4CGo7umOkOtO3lLQz5CxEd6cvd88g9zRvm/JHlLEIKH9xiQprz29LJLeuUdgmjpIwtjY9E5"
    "3XZZKaGdw7VVSFFGxCUuHLjrSCIKCJbJYrrGZHHh6skSTiNMmJx1fhp9PfZt+Wl6/D1JkaI6+aFuBYExtGPApGMxzxhB5ZSRyoTW"
    "f3Y67cx738N8HBJbRM/Z/xM/GsLSpQEiqNfAD+9nW//zou6cbNm/Gy99gok/zw//PPnNjiSYCFUmvkrTDxnrTTleh5MOwQ8XRARG"
    "/W1ePF6LlSjR4DjY0pT077NbMGINdy2VVLbnejY5OD84jh5LlhsFZZA3s+nMulpFxQ9qPBOEEFD8roHj/UnuzeafT3eGAhYgncB6"
    "hYKN4ewTy5Sl16674t1wwGpamqR3EphEmyDgMDNoEcWBLbkcGCqDyohiyi/GwMwh07AnuVKOQkpZGVNZUYHnlKcr1lVgDbEweOlX"
    "YRHuAkML5DPucCrzveiyiK5AX8xbxbmPzIDeg2X/Jc01IaDa7huPMS1ku/OhYHibmvtREdNC/03wIZTaS5P2LnHi5aPajgixbnGp"
    "jSZr41T11q7tkNSbvmWdnVOehc58LJ7t0Uk23KkTa6jfvzT2Pl19uuoXn6CA/XT5yb1s/sZ2l7RO7ALaPpHPTdEBdFHpWqX4gif6"
    "hZjCbx+F/YNEDzyrsjAmQvgglIogHaIGqbqTY8Ms8ozs5xiOiGPPbKfocFZzhrUo9E2Y46RqvcYh8HeSA591c0hdHumS+Znz9Gxi"
    "KapQMEZDT7so9nY36CWXs2hvV3MVbT4EjgCrzgS89ENFtW1X8F6pI724VwEWOu19LKJsai0b9i55TKS77lxpnKdzJ1pbX+vCqL3u"
    "OqUt1ItGpURHjNm/R8u01959TAYnjQRSJ9r5FcpxtLrlq4gaP36mCn3fjngQlxpSVWKop9p/r2YLlggqHT1UQgiy5557q4FvTqwH"
    "m7Wm2jAUYdBhRcEPjaohIszRVJFOw7eZD/Kmilu3Ap0N7+Osf/7xuEOYXGQL63SlYftJZLV+O+4T1F+vzRQv/C1lS8gshh1zq57z"
    "6Fq2Odl2EslribJjXTDQvOwfwkKWWzjZtKkP2v58ZTxK+8b7pWQEM0Mp4dLE/iuPOUCYjZ5EuPNRxP5FnqDX+HaCsw/5ohkHntpm"
    "KPWVbpwSVmy5leRVZjkvHWpOxCERSTm+FObtRPkayAZ+1S/lV5xRGxGUR51JX7RMJp2St4qn92WMuG/2zg1A7kcRwCGCyo1RLEcf"
    "44DVTL6gsDNqrd7obJukxYKs5Z3TbMYg45O2yMWPeZMAmbRzjDapHPsq2jC5rQwtc/N+LHNNB2Sufip1MmhPslGgM3VcQSecYm+2"
    "1GtlxgF7PE/7EeXgkTGp5K5AOQYASXxNf6k/b6asjK+pGoif8Relc4LeOCg8q0zu2VW4jpJikVVSyHLKNqcV9HtkyRLlXBrhEcC7"
    "G0XKMVfB1bgV4NJK3jJBHYIco0F9uZrP+cwaDwDwEvYXY2eB2VRNBtKlMkTmxoS6fGpZYLw4nfQldQ9/EYVRdkZv3VOTfI8/ioE0"
    "edI9kAH8LaS0v4AypR65Qt6DmQMOyxXnDLtbAi0OtUNsVmt3h6wTdFBalLnUZfBxS46l46vTkrD0gkjBVI0+aKP4RL9hLAMc9ZRr"
    "aVqU3dGYa3aeTjiV+D0PbKw4odSeH9X4GNbEzcS3MZy9mQK7czizh2UWuEd6oeyMk8Bb7sDMnBADanHfA+ZxtqDISLFbneP0vooL"
    "EcvLAIl7W/cCQCLlOmVW8Q5+kZbk7oMHmf5q3Nuk9jt6/xDXMhePNLeuTsnAQNo9molZw0blHJNB4+CAeqOP+0/oc6umT/Yepk++"
    "9g8m8uNEzbnigRd5dWAhsK6RxNCRq9BvZxuYt8U6Vrx9OulVB+11msHBxjnDcKQbNS4SLW0DTkPO8FCS9rHu0GQYpofROYPuphW0"
    "bTyEjtkEIevrvWb4VsUjJvdcQzKgoNSN1qGPwek+pRvOPTsFe12YUy7XIPPdpQ+Cg7//mCFjZNN0DHvxh/RXNQF/++UNfFsrHIfE"
    "Udv7/B1gQcCruqhGUWlcCKNCeooi+NagGXmFDfswO5AO8LwxXVIQbKXiRxNHWXvZueSt3JHQgTBCPqR0+Q4vdV8c8R8pXizI2ffC"
    "pZoTeYHkhBa1d/7qYhyB9sr5HhI+8yvKuTKGeYQr7VmF37l2/US0Vq46SVacQNQIWvsWPcxy4DmKwBORUIW5VyQ4zzH9eMyXWB5p"
    "fGTQbjp/MnecC32qoijGm4t8LcmeNH7ndoYPOpRJnoaTWdvIHy1Hgz7yZ7VlTj5XWH5jbsnisMHQEwjJluel51raKuCD1a3MXc8d"
    "Qx9H61rFOPl6Ml/izvvDZbjtl6IuwMrUeG0uRf9Ai3TZyngWtuvyyonb9cO65m+NeU8dhFeUP/T6dOwLREVItkJx0bBlt1EW40F6"
    "oFpDvVcjky9CDwggvukmrTRL0pVQOWcIwEQdO4INPvypZD13hxE/cbLw7w/OcVM20Sqolmq7cnlbWBbCH8aNIujc3n4G5S0IO1xT"
    "KL9MMTwdErW/igLr4tXjQiMRU5R7tObGDLPvh/oDxtW5li96svmzG12Ed31QgTUW9hX4xHRzwqQT3opS2QfFy72KW5QczphS5KLi"
    "HcmoCIm3Xg0t456Ql6fdF6VblwkIrIqaqYCv9drPfT6HSAkNG+ZoeN7XWDOe2xppNYyeOXCK4CHJGr5AgomawcByrGVNrtUtfsIG"
    "QfvgaKhpOBCsC+Rv2gE/IeotF05upUeU5ZPk1rmKsbUkdNCHssRl1OxImsEuHSv4Fk+m28UCCcEqgo1DtBPSMTSyycZt3EL43J5T"
    "LfPIIwS3Xmt+MZlA0UO7J+XpwfU3o5k0UQpmMrZqD0xIgbfb+CninWknl53Wbc/0FxM0/k2DGsCXykWROuEpKIvihZKYDOax+APr"
    "Hcap1zQ6vMtrOPd0N/JmiXJoRJqfqnTajnpiY/3z81ffv/3p5++f/swe7y9JOu5o/luOH01+kVJ0Qoog6Apqje9ePmni1QuG7MYv"
    "RPhdLKTCkYuhI5M/qRlJCLziIpxeTpWp9e87dJCdKo/e/pHwwqbm7xdPv0cwHqkaiym3+viiN7QFHv/R/PFKz40+ib3tSf/X+2kO"
    "bJRzx1iC7wkT4Pnu85CNeegM5Ie0KYjKDhNhAo0+gRTfOLeKB6Vj0WwGSPMxHpuI6J2/yOSquHXeDEW1bilJn0459pQ+8VMfKtsu"
    "/Gp84in/xBP9iab3E8/oJz+Pn2SBMmOhbIHR8a9zfG09I8tBtua7geVai7IQNCx5arDEaMKfOZztS3rejKM+rT55//cXRaQCkgep"
    "dwVOzkRc3qDQKAVWWjl00kJpE5HplRNU98dhzqUvKEng3Gf+woWh1F0YZ/Muq7uuMe2ox/6BVEtT2lvHxkyvMZ84ie37H5Dg/ZF+"
    "Hvo9YvR3di2UZ2R1aWGHa65Gss5ss76JeY9nTNQo4G/EbANIX0OO804tFJWcVK8FmpOkDcmaR1IWbWC6T+rLoMvpE9jlN4yQG2Og"
    "T40jIL9bj5qGRPHcqvheKS3QZ1IeQeoRojM7a5sWhjMJS5ZJcGKOp9QOm/pbxpr2UfCYSec27l+4YcMDTjJa0wckFeVFUtU7rW+I"
    "S/1q6hkH3jSt2nOBD9Q8a7PRxdlZv8eeVCEJm1Y5tFjVldrDeAPJXbTZEUoQEbiJCg2kMHRc0Yhvv5ELEVejKP0sypw9Arh70a5w"
    "tWlCCpfCW+iA9y9NSIpwGIb15XSYjhUBSkRNr30vdvLF3wZGSo8csPkHrwYwF63+QHgC4mYsd2A1v0zOei1dnyKoROPPXxb+GrgS"
    "A4yXnbhQMir4pEM8yWhFLxWd0I1z9kU1ef3VvZQ9QVUyYq91njlhsg5JUbN412KH9cbe7i4pIHstTD4YDynDx+m3OFqGRaTjuPeA"
    "H9Z3rUffXLDHHnFZ+a2sm8tyZku7zKUR+xlrVDFwxMiLlXsOl0eJWuHTUw/GyZhkMfZPiQ2NGoOMUfiGXkyn3I7ihKE+U3OhBuYG"
    "kjtledPEH0wWw8GVb/25PnCYCaVWXVR4Q+gN3NaEJQE0Q2CEaFTNuG9uvxGWky8i142uwJ2A/ayLiyc7+kBq0kK+cHeRyUFXQ9ty"
    "STkI6XBlQQdGJIC+pcsbrTD013W4dP4+J/M3X0Th1vppXT5IOGwALqLZmSH9C/cFEMSWwBVVTCnfJtG7payC+W6dPHw1UFTOnCHd"
    "zWk0MVu4IYrK2eCbPJrIBlu4ovJNU6FVj0UzrUl02f1+q0n0Mo9g1KhPz2X3UcAI5eBza9bWRY8rZDpEzsAzJgvSw2A4GRbvsDyy"
    "ox/7lJB8URM3hIbfjUF2Q1l2IJB0i9GK6+EVaR5JtrgR+ncAjumD6JYRmkp7/sqfbc7irhcyJ5uk64dDvRfTVj2igq/5u8rwpQtW"
    "F7Aw6E4cIjTUwGTbp0ZIu0749N13ASKXERlkM5Wu7IENzx20uCauiP0IZZfCDkTXSW39LMblQALpmb2AMxRRVZvnL6bi7IgaiURg"
    "xzEgnixYRPYeftO6++C+M4zs7ifujdgTrk2nL72f6kvT5vl4tVRGlZ3Nx94/crtftaLmHkBV88kHlB8M9e/UkxfbsNA5JWiULxKJ"
    "wy4jPr6u+EqmekILzBtPCWg3CTGoMdiIoLxgX/SGDCk9WQQrpPrY+53SZmQnj+k05CDZwPS2GNYpbCpnwQpn34B+kJi30J2nmTWl"
    "6FV/0apHrPTpHNz7s+GldH82fN837CodnuQ+hBmtTwdGLEdQttGJlQ9qJNx+7d//7b9Rqff3gVlDiE+LIQ0Mzx733oMS9/QPUiUB"
    "go1ThQ4v+2i5uSUpE/Q0OeUEDef5UfQBjbCJD/3XuP152bpUaagpX4f0x9HHiajkPpE1mIDWGh78dIrwGCSQpc902Ux99loSEa6+"
    "3RkeUKpXJBYjaJXvfyQNqFytW/QQoQEFT2ahaWvp43RYoTmaRKZWUEjyMefByZjOSPPX8nQ8XrB/IV2mKJ2QzRZwCry4gPjCJrm6"
    "TU9ZrKAtCqU9eURQSSuFoLbvcRxINk7BStciRQqMiiauE5aEroEQY6/VhEkuhw5K4TIxSQgQs9RGCwIaA6SxjuRsvEWkVY8Gof91"
    "mLvUavBUobeUBg8LF/lth+Tl0g5R14Yh0cB49wrgY/R4EjL21drllyAcxmdISXunJ6zvcSylsRagqa/F5BNLoKwlgBgdFGKuEge5"
    "LoYLhNsyWh3NfJcEIyd0D1pd/9RboCI49NBSXFi0EvDrPkQtKzhLBqlmhsV1fG16Pa34tovJ+QTQJu5LKPLZAXoyIRUqQUeYfPuJ"
    "G2HdCiU3IKJ88Aep6gTsZjyz02JZ39PCTsO0yH9eAzfoYPEBSQMr8fbZSljdE7+pFe+7ocPLpDdz16JHIjnLs+ddOuzLzPjcjX5p"
    "Q5AuZcuu3G2bjVXcu6SxwJrQmN4PO+lw6uPexEHms9fF8jHUDx7rDdgrLa+o2GC9o65od/gNfnwSlVH+Fd+t576UWk37ehNubNfb"
    "VyFBWkJUKtp4PEK+oquaL2sPom0gn4qt7ShVRfPPJzB3CRl0Yyypq2T5KDsT6az6H2LFk4uLC5St6WYIYeO1TEPIBW3PJSdZJ7tb"
    "mSEeglWuH7DDu+eG0v69JnIxvy0kxxJZlrg8CAvdcvXbkimvhKyQABkMZwFQYaB6RgW0cLQ9i2fQEHKfTdAXIAgiFAHx36yVe7tp"
    "1IO8FtX1VwabqX8rD2J2W+ro30a5qYO1wxkg0wqNhoCO/Hkz7RNdohMXdOCRNtkdQb9Vbnvt7ZVxLUjuHrwse1qxZoCL2g4Pavd4"
    "nVwikUiLax9kIUXMUIXqaM4SJUFe+UsUZNMJcoPI9hzjlmTaHF9ApaGjGXA8hFs0+t10wFN6P5MjQU+QivKTrx0MSKCl0Y6Hoys3"
    "9CmPPOwiaWmDOSxvR2pFk8QTRWc7OQ1sMF686CzCKxXMWHxaObNu83jrB/HYkQpkHzw5dC3IJz66qh/on8lybLIFgobDLGMMepFk"
    "h1EWlgScDdhf4T4rdLKPXRDcl7VGSgtmjXpDUpH0WVVyqG56BUPzgnY2Y9e+wiTuVcVFidUYOFYjcM/OyHtecywFc5fKjVH0jDRO"
    "UOO4osMfNp9vpPcAhF+Csy+1yGWHxDczmg55jBodQ7A8k4votvnzlE+zdn16Qu/0d+ckCu7hr359MSaAyVQkwTASieS8hM9bwas7"
    "Y7KbEhAvz+e2I9u2oYphpnBs/td/93qD84hlqN6Zydcs21D8ddn9xH8Gbr5p3Z5ey37N4LnMWAJ6Piu8UUdn6PF83qFc3/MpaZJp"
    "B2JGW5C1G8tCVJyUKNH+x3rNn7T1Dm+Tba/Rdpc2Obc5N8ewVF0L+5cLehjO6hHue+Kf6L80waUx35narANdyEDLHF0sDLQM8VGs"
    "TyNdCZNevPXQlPZlpvE8qIxXILKQeZ25Tec07poz8wRRmTsycMRsi+XR2DcWfTjI/Wu58MXYErMVsDG8mF5TKr4RRi5nqbyE5rJf"
    "2tQ82AAq6797Y9j+6cS5Fkam0ZtYlgyJ7gay1DVrxFmzwiRUnoITKRsFYeWOexwaFNyokHDSp+2KXeXszuxBYPvI6Snb/N8tNRax"
    "93LJmEwBw0qB5P1zbzULJRbiYvZ2zOGSwe+7UN+zyPfbOsFzjkw2hIgLGA9Pt4dmEoqN5lXhm+qch+pVuLM9txkrnOwib8EbTKYU"
    "G7PXTtxV9o6LDsS1W9NgOducn+Ivz3f0MQeEku8+/h5vh1/3k/J7YKfr2snkhS0tcIXzYEJ6mNpvHJ8/K+JbyuUpmuXzFHHyrPlM"
    "N302hIB48eczc5wbDb+bEfKmv8XZolmts2K2EU05NWltEFgx4zCMkcZsV4jhCvmruSE0o/lzSGXF3GisO7PaIHAfL6A4Jx2scK00"
    "h6T428op+YId6sQZ876bTslzdxILqhF6F0fKU+uuJx5V2RZogwrW0d8lhjGMWkXBJHjeSZD1l4+fiHmdH0gUh1W2PPLq60P1NfQ6"
    "m7ov7sS7R168q0fyF/gUJn9c48SPYu35An3hDccLJxgFzCqJQyWS37LyLfjJRV6f/KHmAUuZDVvcuHLax8af8zD8VVhVXOI3aoQc"
    "qfQ69Bi1LB643Cz/5BLYBF4LyoYgrwZFSXmStBR566IUP7DOinrciyPs+x351E/uYz7ZifmkH/Ob3NckujkXhhS0SLLHXPTRzEcc"
    "gWjQO7+IW4LqMFiN6mDXOgD+NPhTiKD4XfxhOuIPZrjNciRTvpkSsnYKbDERYNWlINvKCq0RtBDIqmQ3SYMVnvh0Ouw3tDxQQZku"
    "0FG6ZoXrkmdkDD33jxhci6yjOCEtyjwtpur6P33ogFnlENw/QcBSpoBVA6Q42+EC/LoIru2aYY4ti/y+cUq+Tsi3IA48tWc//ViT"
    "dObgS4DqgFF8buK/JJHSPM4WB/QLLBD+BQjowVf/Bz3wFUXHjAoA"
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
