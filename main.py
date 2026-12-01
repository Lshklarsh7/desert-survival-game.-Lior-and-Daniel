"""
SANDBOUND  -  a 3D desert survival game

A sandstorm wrecked your caravan in an endless desert. Scorpions, armoured
beetles, vultures, sword-swinging raiders, bandit riflemen and bandaged ghouls
roam the dunes - they only notice you up close, but more come the longer you
last. Build walls and shelters out of sandstone blocks and wooden doors, loot
the old ruins, find water, and survive as long as you can. Your health never
comes back on its own.

Hotbar (keys 1-6 or the mouse wheel)
  1 Sandstone blocks   left click: place      right click: remove
  2 Water flask        left click: drink      (refills at an oasis)
  3 Revolver           left click: shoot      R: reload
  4 Rifle              left click: shoot      right click: aim    R: reload
  5 Healing bottles    left click: drink to regenerate health
  6 Wooden doors       left click: place      right click: pick up

Other controls
  W A S D - walk     Mouse - look     Shift - sprint     Space - jump     Ctrl (hold) - crouch
  E - open / close a door             F11 - fullscreen / window     Esc - pause
  G - fire the rescue flare you find on day 10: a helicopter flies you out and you've beaten the game

The game needs the Ursina 3D engine and Pillow. If they're missing they are
installed automatically the first time the game starts.
"""

import os
import sys
import math
import time
import random
import subprocess
import importlib
import importlib.util
import tempfile
import wave
import struct
import threading
from array import array
from itertools import chain
from pathlib import Path


# --------------------------------------------------------------------------
#  Bootstrap: install Ursina (3D engine) + Pillow (graphics) if missing
# --------------------------------------------------------------------------
def _ensure_packages():
    needed = [pip_name for module, pip_name in (("ursina", "ursina"), ("PIL", "pillow"))
              if importlib.util.find_spec(module) is None]
    if not needed:
        return
    print("Sandbound needs: %s - installing now (one time only, this can take a minute)..." % ", ".join(needed))
    commands = [[sys.executable, "-m", "pip", "install", *needed],
                [sys.executable, "-m", "pip", "install", "--user", *needed]]
    for command in commands:
        try:
            subprocess.check_call(command)
            break
        except (subprocess.CalledProcessError, OSError):
            continue
    else:
        try:   # pip itself may be missing - bring it back with Python's built-in installer
            # noinspection SpellCheckingInspection
            subprocess.check_call([sys.executable, "-m", "ensurepip", "--upgrade"])
            subprocess.check_call(commands[0])
        except (subprocess.CalledProcessError, OSError):
            print("Automatic install failed. Please run:  pip install ursina pillow")
            sys.exit(1)
    import site
    user_site = site.getusersitepackages()
    if user_site not in sys.path:
        sys.path.append(user_site)
    importlib.invalidate_caches()
    print("Done - starting Sandbound!")


_ensure_packages()

from panda3d.core import loadPrcFileData                                 # noqa: E402
# Hush two harmless start-up warnings that come from inside ursina itself (not from this game):
# ursina changes the "paste-emit-keystrokes" default, and one of its bundled PNGs has an odd colour profile.
loadPrcFileData("", "notify-level-prc error\nnotify-level-png error")
# (no multisample anti-aliasing: on many graphics drivers it doubled the memory use and halved the frame rate)

from PIL import Image, ImageDraw, ImageFont, ImageFilter, ImageChops    # noqa: E402
from ursina import (Ursina, Entity, Text, Vec2, Vec3, Vec4, color, camera, window,  # noqa: E402
                    held_keys, scene, Texture, Mesh, Audio, Shader, invoke, Button, curve, destroy, InputField,
                    application)
import json                                                              # noqa: E402
import queue                                                             # noqa: E402
import socket                                                            # noqa: E402
import traceback                                                         # noqa: E402
from ursina.shaders.unlit_shader import unlit_shader                     # noqa: E402
from panda3d.core import (SamplerState, TransparencyAttrib, ColorBlendAttrib, WindowProperties,  # noqa: E402
                          NodePath, DepthOffsetAttrib, GeomVertexArrayFormat,
                          GeomVertexFormat, GeomVertexData, GeomTriangles, Geom, GeomNode, InternalName)
from panda3d.core import Texture as PandaTexture                         # noqa: E402
# noinspection PyPackageRequirements
from direct.showbase import ShowBaseGlobal    # noqa: E402  ("direct" is part of panda3d, in requirements.txt)

LANCZOS = Image.Resampling.LANCZOS
BICUBIC = Image.Resampling.BICUBIC
CLOCK = ShowBaseGlobal.globalClock


# --------------------------------------------------------------------------
#  Constants
# --------------------------------------------------------------------------
WORLD_HALF = 640            # the desert spans from -WORLD_HALF to +WORLD_HALF on x and z
CHUNK = 64.0                # the world is built and drawn in square chunks this wide
CHUNK_CELLS = 16
CELL = CHUNK / CHUNK_CELLS
CHUNK_RANGE = int(WORLD_HALF // CHUNK)
VIEW_DIST = 240.0           # chunks further than this are not drawn
UNLOAD_DIST = 520.0         # ...and further than this their meshes are freed (rebuilt if you come back)
STREAM_SLICE = 0.005        # seconds per frame spent building new ground (keeps fast bike rides smooth)
FOG_END = 215.0             # ...and the fog hides the edge
SHOW_DIST = FOG_END + CHUNK * 0.72   # a chunk whose centre is further than this is wholly inside the fog
LIMIT = WORLD_HALF - 45     # how far the player may roam
GRID = 8.0                  # collision grid cell size
SUNBURN_RATE = 1.1          # sunburn per second in the full midday sun (bad burns start hurting at 60)
# friendly animals: feed one a healing bottle (right click with the bottle in hand) and it follows you
PETS = {
    "rabbit": dict(name="desert rabbit", land="desert", speed=5.5, gap=2.2),
    "snake": dict(name="snake", land="desert", speed=3.0, gap=2.2),
    "roadrunner": dict(name="greater roadrunner", land="badlands", speed=6.5, gap=2.5),
    "coyote": dict(name="coyote", land="badlands", speed=6.0, gap=2.8),
    "bison": dict(name="bison", land="badlands", speed=3.6, gap=4.5),
}
GIVE_UP_TIME = 2.2          # seconds from DIE on the Esc menu to the end
FLARE_DAY = 10              # live this long and you find a rescue flare: fire it (G) and a helicopter flies you out
PET_WILD = 4                # wild animals around you at a time (in the land you're in)
PET_MAX = 4                 # how many can follow you at once
PET_FEED_REACH = 5.0        # how close you must be to feed one
FLAT_CELL = 128.0
BLOCK = 1.0                 # building block size (1 m cubes)
BLOCK_HP = 4.0
REACH = 7.0                 # how far away you can build
DAY_LENGTH = 480.0          # seconds for a whole day and night
HAZE = (0.97, 0.82, 0.62)
STORM_HAZE = (0.70, 0.47, 0.28)
ZENITH = (0.30, 0.52, 0.86)
MOUSE_SENS = 0.12           # degrees per pixel
# the player's own settings (the SETTINGS and SOUND pages of the main menu), kept in settings.json by the game
SETTINGS_FILE = Path(__file__).resolve().parent / "settings.json"
SETTINGS = {"mouse": 1.0, "invert": False, "fov": 78, "fullscreen": True, "fps": False, "bob": True, "shake": True,
            "master": 100, "music": 100, "effects": 100, "ambience": 100}
# each page's rows: (key, label, lowest, highest, step) - or (key, label) for an on / off switch
SETTING_ROWS = {
    "settings": (("mouse", "Mouse sensitivity", 0.25, 3.0, 0.25), ("invert", "Invert mouse up / down"),
                 ("fov", "Field of view", 60, 100, 2), ("fullscreen", "Fullscreen  (F11)"),
                 ("fps", "Show FPS and RAM use"), ("bob", "View bobbing when walking"), ("shake", "Screen shake")),
    "sound": (("master", "Master volume", 0, 100, 10), ("music", "Music", 0, 100, 10),
              ("effects", "Sound effects", 0, 100, 10), ("ambience", "Wind and crowds", 0, 100, 10)),
}


def load_settings():
    """Read settings.json (anything missing, broken or out of range keeps its default)."""
    try:
        saved = json.loads(SETTINGS_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return
    if not isinstance(saved, dict):
        return
    for rows in SETTING_ROWS.values():
        for row in rows:
            key, value = row[0], saved.get(row[0])
            if len(row) == 2 and isinstance(value, bool):
                SETTINGS[key] = value
            elif len(row) == 5 and isinstance(value, (int, float)) and not isinstance(value, bool):
                SETTINGS[key] = clamp(value, row[2], row[3])


def save_settings():
    try:
        SETTINGS_FILE.write_text(json.dumps(SETTINGS, indent=1), encoding="utf-8")
    except OSError as err:
        print("Could not save the settings:", err)


def memory_use():
    """(bytes of RAM this game is using, bytes of RAM the computer has) - or None if it can't be told."""
    try:
        if sys.platform == "win32":
            import ctypes
            from ctypes import wintypes

            class Counters(ctypes.Structure):              # PROCESS_MEMORY_COUNTERS
                _fields_ = [("cb", wintypes.DWORD), ("faults", wintypes.DWORD)] + [
                    (name, ctypes.c_size_t) for name in ("peak", "working", "quota_peak_paged", "quota_paged",
                                                         "quota_peak_nonpaged", "quota_nonpaged", "pagefile",
                                                         "peak_pagefile")]

            class Status(ctypes.Structure):                # MEMORYSTATUSEX
                _fields_ = [("length", wintypes.DWORD), ("load", wintypes.DWORD)] + [
                    (name, ctypes.c_ulonglong) for name in ("total", "free", "total_page", "free_page",
                                                            "total_virtual", "free_virtual", "free_extended")]

            kernel = ctypes.windll.kernel32
            kernel.GetCurrentProcess.restype = wintypes.HANDLE
            kernel.K32GetProcessMemoryInfo.argtypes = (wintypes.HANDLE, ctypes.c_void_p, wintypes.DWORD)
            kernel.GlobalMemoryStatusEx.argtypes = (ctypes.c_void_p,)
            counters = Counters()
            counters.cb = ctypes.sizeof(counters)
            status = Status()
            status.length = ctypes.sizeof(status)
            if (kernel.K32GetProcessMemoryInfo(kernel.GetCurrentProcess(), ctypes.byref(counters), counters.cb)
                    and kernel.GlobalMemoryStatusEx(ctypes.byref(status))):
                return counters.working, status.total
            return None
        page = os.sysconf("SC_PAGE_SIZE")
        total = page * os.sysconf("SC_PHYS_PAGES")
        with open("/proc/self/statm") as statm:            # (Linux: pages in RAM is the second number)
            return int(statm.read().split()[1]) * page, total
    except (OSError, ValueError, AttributeError, IndexError):
        return None


def setting_text(row):
    """How a setting reads on its page: 'On', '70%', '1.25x' or '84'."""
    value = SETTINGS[row[0]]
    if len(row) == 2:
        return "On" if value else "Off"
    if row[0] == "mouse":
        return "%.2fx" % value
    if row[3] == 100 and row[2] == 0:
        return "%d%%" % value
    return "%d" % value


CAMP_POS = (8.0, -6.0)
SLOTS = ["blocks", "flask", "pistol", "rifle", "bottle", "blade"]        # the hotbar
ITEMS = SLOTS + ["door", "bed"]       # everything you can hold: doors and beds are built from the blocks slot
BUILDS = ("block", "door", "bed")     # what the blocks slot places (press 1 again to switch)
SLOT_KEYS = [str(k + 1) for k in range(len(SLOTS))]
# the melee weapon you pick at the start: arc is the half-angle (degrees) it reaches around your aim
BLADES = {
    "knife": {"name": "Hunting knife", "damage": 1.0, "cooldown": 0.4, "reach": 2.6, "arc": 35, "targets": 1,
              "hit_delay": 0.13, "about": "Fast stabs"},
    "cutlass": {"name": "Cutlass", "damage": 2.0, "cooldown": 0.85, "reach": 3.4, "arc": 55, "targets": 2,
                "hit_delay": 0.27, "about": "Wide slashes, hits two"},
}
# building blocks: key -> (name, texture, tint)
BLOCK_TYPES = {
    "sandstone": ("Sandstone", "brick", (0.95, 0.82, 0.62)),
    "red_brick": ("Red brick", "brick", (0.88, 0.44, 0.34)),
    "marble": ("White marble", "rock", (1.0, 0.98, 0.94)),
    "planks": ("Wood planks", "planks", (1.0, 1.0, 1.0)),
    "dark_wood": ("Dark wood", "planks", (0.55, 0.42, 0.34)),
    "stone": ("Grey stone", "rock", (0.70, 0.70, 0.72)),
    "basalt": ("Basalt", "rock", (0.32, 0.32, 0.36)),
    "terracotta": ("Terracotta", "rock", (0.94, 0.56, 0.36)),
    "turquoise": ("Turquoise tile", "brick", (0.38, 0.80, 0.80)),
    "gold": ("Gold", "brick", (1.0, 0.80, 0.28)),
}
START_BLOCKS = {"sandstone": 30, "planks": 10, "red_brick": 4, "marble": 4, "dark_wood": 4, "stone": 4,
                "basalt": 3, "terracotta": 3, "turquoise": 3, "gold": 2}
SENSE_RANGE = {"scorpion": 20.0, "beetle": 16.0, "giant": 24.0, "vulture": 28.0, "roc": 400.0,
               "biker": 48.0, "worm": 400.0,
               "raider": 24.0, "gunman": 32.0, "ghoul": 14.0, "archer": 38.0,
               "pharaoh": 18.0, "bandit_king": 26.0, "cave_mother": 18.0, "scorpion_king": 24.0, "mummy": 16.0,
               "native": 0.0, "trader": 0.0, "patron": 0.0, "buddy": 0.0,   # friendly folk never hunt anyone
               "outlaw": 52.0}
BOSS_NAMES = {"pharaoh": "The Pharaoh's Guardian", "bandit_king": "The Bandit King",
              "cave_mother": "The Cave Matriarch", "scorpion_king": "The Scorpion King"}
ENEMY_DAMAGE = 1.7          # every enemy hit is scaled by this
ENEMY_SPEED = 1.3           # every enemy moves this much faster than its base speed
BOSS_SPEED = 1.3            # ...and bosses get this on top
BIKE_MAX_SPEED = 28.0       # a stolen motorcycle's top speed (m/s)
BIKE_REVERSE = 7.0
# the motorcycles bandits ride: the plain red bike and three rarer, faster ones (a gang's leader always has one)
#   top: your top speed (m/s)  accel: how fast it picks up speed  rider: how much faster a bandit on it rides
BIKES = {
    "bike": dict(name="Desert Bike", top=BIKE_MAX_SPEED, accel=16.0, rider=1.0,
                 frame=(0.62, 0.10, 0.08), trim=(0.78, 0.78, 0.82), glow=None),
    "scrambler": dict(name="Dune Scrambler", top=34.0, accel=19.0, rider=1.1,
                      frame=(0.93, 0.55, 0.08), trim=(0.20, 0.20, 0.22), glow=None),
    "racer": dict(name="Sand Racer", top=40.0, accel=23.0, rider=1.2,
                  frame=(0.10, 0.35, 0.80), trim=(0.92, 0.92, 0.95), glow=None),
    "phantom": dict(name="Night Phantom", top=47.0, accel=28.0, rider=1.3,
                    frame=(0.09, 0.08, 0.11), trim=(0.45, 0.42, 0.50), glow=(0.3, 1.0, 0.55)),
}
FAST_BIKES = ("scrambler", "racer", "phantom")
# animals you can ride like a motorcycle (no engine, legs instead of wheels; you sit higher up)
MOUNTS = {"horse": dict(name="Horse", top=18.0, accel=9.0, seat=0.65),     # seat: sitting up in the saddle
          "camel": dict(name="Camel", top=12.0, accel=5.0, seat=1.65)}     # ...or high up on the hump
RIDERS = ("biker", "outlaw", "buddy")   # people who ride: bandits, mounted outlaws and your hired biker
CAMELS = 14                     # camels wandering the desert at random spots (plus one near the start)
# everything traders sell, paid for in fabrics: id -> (name, price, what it does, icon, icon tint)
WARES = {
    "stew": ("Bowl of stew", 3, "+30 health, +15 water", "bottle", (0.85, 0.55, 0.3)),
    "tea": ("Mint tea", 2, "+40 water", "flask", (0.5, 0.9, 0.5)),
    "ammo": ("Box of bullets", 5, "+12 revolver, +4 rifle rounds", "pistol", (1, 1, 1)),
    "ammo_big": ("Crate of bullets", 12, "+36 revolver, +12 rifle rounds", "rifle", (1, 1, 1)),
    "healing": ("Healing potion", 4, "+1 healing bottle", "bottle", (1, 1, 1)),
    "healing3": ("Three healing potions", 10, "+3 healing bottles", "bottle", (1, 0.8, 0.8)),
    "adrenaline": ("Adrenaline potion", 7, "drink now: run, shoot and reload faster", "bottle", (1.0, 0.7, 0.2)),
    "elixir": ("Desert elixir", 14, "adrenaline rush + 50 health", "bottle", (0.8, 0.4, 1.0)),
    "water": ("Water potion", 3, "+50 water and a full flask", "flask", (0.6, 0.85, 1.0)),
    "flask": ("Flask refill", 2, "fill your flask to the brim", "flask", (1, 1, 1)),
    "buddy": ("Biker buddy", 15, "a hired gun rides with you for 3 min", "rifle", (0.5, 0.9, 1.0)),
    "buddy_long": ("Veteran biker", 26, "a hired gun rides with you for 6 min", "sniper", (0.5, 0.9, 1.0)),
    "sandstone": ("Sandstone blocks", 3, "+10 sandstone", "blocks", (0.93, 0.79, 0.55)),
    "marble": ("Marble blocks", 5, "+6 marble", "blocks", (0.95, 0.94, 0.92)),
    "gold": ("Gold blocks", 8, "+4 gold", "blocks", (1.0, 0.8, 0.28)),
    "planks": ("Planks", 3, "+10 planks", "blocks", (0.62, 0.42, 0.24)),
    "door": ("Door", 4, "+1 door (3 blocks tall)", "door", (1, 1, 1)),
    "bed": ("Bed", 6, "+1 bed - sleep through the night", "bed", (1, 1, 1)),
    "bike": ("Desert Bike", 20, "a motorcycle, waiting outside", "pistol", (0.9, 0.3, 0.25)),
    "racer": ("Sand Racer", 35, "a fast racing motorcycle, waiting outside", "pistol", (0.3, 0.5, 1.0)),
    "salve": ("Aloe salve", 3, "heals all sunburn", "bottle", (0.5, 1.0, 0.6)),
    "cloak": ("Shade cloak", 9, "no sunburn for 5 minutes", "blade", (0.95, 0.9, 0.75)),
    # gun attachments: each one fits both your guns, for the rest of the run
    "ext_mag": ("Extended magazines", 12, "+50% rounds per magazine", "pistol", (0.7, 0.7, 0.8)),
    "barrel": ("Long barrels", 14, "+30% damage and range", "rifle", (0.6, 0.6, 0.7)),
    "laser": ("Laser sights", 10, "half the recoil - steady aim", "pistol", (1.0, 0.3, 0.25)),
    "loader": ("Speed loaders", 11, "reload 40% faster", "pistol", (0.85, 0.6, 0.35)),
    "trigger": ("Hair triggers", 13, "shoot 30% faster", "pistol", (1.0, 0.8, 0.3)),
    # upgrades for your main bike (claim one with B): each can be bought 3 times
    "engine": ("Tuned engine", 15, "main bike: +15% top speed, quicker pick-up", "rifle", (1.0, 0.55, 0.2)),
    "springs": ("Big springs", 12, "main bike: jumps 30% higher", "blocks", (0.6, 0.85, 1.0)),
    "frame": ("Steel frame", 10, "main bike: crashes hurt 30% less", "blocks", (0.55, 0.55, 0.6)),
}
GUN_MODS = ("ext_mag", "barrel", "laser", "loader", "trigger")
BIKE_TUNES = ("engine", "springs", "frame")
TUNE_MAX = 3               # each bike upgrade can be fitted this many times
# the ten kinds of trader: what each sells, how he looks (robe, apron, hat colour, hat shape) and what he shouts
TRADER_ROLES = {
    "cook": dict(title="Cook", wares=("stew", "tea"), robe=(0.92, 0.90, 0.86), apron=(0.98, 0.98, 0.96),
                 hat=(0.98, 0.98, 0.96), hat_shape="chef",
                 lines=("Hot stew - one bowl will put you right!", "Mint tea, cold as a cave!")),
    "gunsmith": dict(title="Gunsmith", wares=("ammo", "ammo_big"), robe=(0.26, 0.24, 0.24), apron=(0.36, 0.24, 0.14),
                     hat=(0.14, 0.12, 0.10), hat_shape="wide",
                     lines=("Bullets! Every calibre!", "Never run dry in a gunfight!")),
    "healer": dict(title="Healer", wares=("healing", "healing3"), robe=(0.85, 0.82, 0.70), apron=(0.70, 0.18, 0.15),
                   hat=(0.85, 0.82, 0.70), hat_shape="turban",
                   lines=("Potions to mend any wound!", "Bitten? Stung? Shot? I can help!")),
    "alchemist": dict(title="Alchemist", wares=("adrenaline", "elixir"), robe=(0.32, 0.18, 0.45),
                      apron=(0.20, 0.12, 0.28), hat=(0.25, 0.12, 0.35), hat_shape="cone",
                      lines=("Elixirs! Feel the fire in your veins!", "One sip and you'll outrun a sandworm!")),
    "water_seller": dict(title="Water seller", wares=("water", "flask"), robe=(0.20, 0.42, 0.62),
                         apron=(0.75, 0.85, 0.92), hat=(0.20, 0.42, 0.62), hat_shape="turban",
                         lines=("Water! Clean spring water!", "Fill your flask before the dunes!")),
    "mercenary": dict(title="Hired guns", wares=("buddy", "buddy_long"), robe=(0.30, 0.22, 0.14),
                      apron=(0.14, 0.40, 0.46), hat=(0.22, 0.16, 0.10), hat_shape="wide",
                      lines=("Need a gun at your back?", "My riders never miss!")),
    "mason": dict(title="Stonemason", wares=("sandstone", "marble", "gold"), robe=(0.62, 0.56, 0.46),
                  apron=(0.52, 0.48, 0.42), hat=(0.70, 0.64, 0.52), hat_shape="cap",
                  lines=("Stone for your walls!", "Build a house the storms can't touch!")),
    "carpenter": dict(title="Carpenter", wares=("planks", "door", "bed"), robe=(0.55, 0.40, 0.25),
                      apron=(0.72, 0.58, 0.38), hat=(0.40, 0.28, 0.16), hat_shape="cap",
                      lines=("Doors! Beds! Good strong planks!", "Sleep soft tonight, friend!")),
    "mechanic": dict(title="Mechanic", wares=("bike", "racer"), robe=(0.28, 0.32, 0.38), apron=(0.18, 0.18, 0.20),
                     hat=(0.60, 0.15, 0.12), hat_shape="cap",
                     lines=("Motorcycles! Fresh off the bench!", "Fastest wheels in the badlands!")),
    "tailor": dict(title="Tailor", wares=("salve", "cloak"), robe=(0.78, 0.30, 0.45), apron=(0.95, 0.85, 0.55),
                   hat=(0.95, 0.85, 0.55), hat_shape="bowler",
                   lines=("Cloaks to keep the sun off!", "Burned? My salve soothes it!")),
    "armorer": dict(title="Armorer", wares=("barrel", "laser", "ext_mag"), robe=(0.30, 0.30, 0.34),
                    apron=(0.15, 0.15, 0.17), hat=(0.45, 0.12, 0.10), hat_shape="cap",
                    lines=("Longer barrels! Bigger magazines!", "A laser on your gun and you'll never miss!")),
    "tinkerer": dict(title="Gun tinkerer", wares=("loader", "trigger", "ext_mag"), robe=(0.55, 0.45, 0.30),
                     apron=(0.30, 0.22, 0.14), hat=(0.25, 0.20, 0.15), hat_shape="bowler",
                     lines=("Faster reloads, faster triggers!", "Let me tune that iron of yours!")),
    "bike_tuner": dict(title="Bike tuner", wares=("engine", "springs", "frame"), robe=(0.22, 0.30, 0.42),
                       apron=(0.12, 0.12, 0.14), hat=(0.95, 0.60, 0.10), hat_shape="cap",
                       lines=("Bring me your bike - I'll make it fly!", "More power! Bigger springs!")),
}
ROLE_NAMES = tuple(TRADER_ROLES)
SHADE_TIME = 300.0         # seconds a shade cloak keeps the sun off you
MARKET_HALF = 22.0         # the underground market is a hall this many metres each way from its centre
MARKET_DEPTH = 10.0        # ...dug this deep under the badlands
AI_NEAR = 60.0             # creatures further than this from every player think 10 times a second, not every frame
BLEED_OUT = 120.0         # co-op: seconds a downed player waits for their partner before crawling back alone
GIFT_REACH = 25.0          # ...and how close your partner must be to get a copy of a healing bottle you find
REVIVE_REACH = 10         # ...and how close (metres) the partner must be to press H and revive them
BUDDY_TIME = 180.0       # seconds a hired biker buddy rides with you
BUDDY_RANGE = 32.0         # ...and how far away he spots and shoots enemies
BAR_LINES = ("\"Sit down, stranger. The whiskey's warm but the shade is free.\"",
             "\"Saw a gang of bikers out east this morning. Keep your head down.\"",
             "\"They say the old mines out in the badlands still hold gold.\"",
             "\"A buddy with a fast bike is worth more than a full canteen.\"",
             "\"Don't drink from the oasis after dark - something lives in there.\"",
             "\"Fabrics? You'll find 'em on every bandit you put down.\"")
MELEE_LINES = {"scorpion": "Stung by a scorpion!", "giant": "A GIANT scorpion strikes!",
               "beetle": "A beetle rams you!", "raider": "A raider's scimitar cuts you!",
               "ghoul": "A ghoul claws at you!", "gunman": "A bandit clubs you with his rifle!",
               "mummy": "A mummy's wrapped hands close around your throat!",
               "archer": "An archer strikes you with his bow!",
               "pharaoh": "The Guardian's cursed grip burns you!",
               "bandit_king": "The Bandit King's blade bites deep!",
               "cave_mother": "The Matriarch rams you against the rock!",
               "scorpion_king": "The Scorpion King's stinger pierces you!"}
HAWKER_LINES = ("Fresh dates! Sweet as honey!", "Saffron! Cumin! Best prices!", "Rugs! Finest weave in the badlands!",
                "Copper pots, cheap today!", "Cold mint tea here!", "Silver bracelets! Look, look!",
                "Lamp oil, rope, canteens!", "Hot stew - one fabric a bowl!")
SHOPPER_CHAT = ("Too expensive!", "Did you hear about the gang?", "Ha! That's a good one.", "Look at this rug...",
                "My camel ran off again.", "Two bowls of stew, please.", "Nice and cool down here.",
                "I'll give you half.", "Have you seen my brother?", "Mmm, smells good!")
MARKET_LINES = ("\"Saffron, cumin, dried dates - best prices under the rock!\"",
                "\"It's cool down here even at noon. That's why we dug.\"",
                "\"No guns drawn in the market, friend. Nobody gets hurt down here.\"",
                "\"The fountain's fed by a spring deep under the badlands. Drink up.\"",
                "\"Traders come from all over the badlands to sell here.\"")
TORCH_REACH = 18.0         # metres the weapon flashlight's visible beam reaches
BOOST_TIME = 25           # seconds an adrenaline shot lasts
BOOST_SPEED = 1.45         # ...you run this much faster
BOOST_HASTE = 0.6          # ...and shots, slashes and reloads take this fraction of the time
GANG_HOURS = (0.33, 0.62)  # a gang rides in once a day, at a random time between these (0.5 = noon)
GANG_SIZE = (3, 5)          # motorcycle bandits ride in gangs of this many
GANG_STAY = 60.0           # seconds a motorcycle gang (and the bikes it leaves) stays before riding off
WORM_FIRST = 180.0          # seconds out on open sand before the first sandworm can come
WORM_GAP = (240.0, 360.0)   # ...and between sandworms after that
HOME_BLOCKS = 12            # this many of your blocks within HOME_RADIUS (or any roof) makes it "home"
HOME_RADIUS = 6.0
BALLOON_HEIGHT = 34.0       # balloons float well above the circling vultures
CACTUS_DAMAGE = 6.0
DEATH_CAUSES = {"scorpion": "Stung to death by a scorpion", "giant": "Crushed by a giant scorpion",
                "beetle": "Gored by an armoured beetle", "vulture": "Torn apart by a vulture",
                "raider": "Cut down by a raider's scimitar", "ghoul": "Dragged down by a ghoul",
                "gunman": "Clubbed to death by a bandit rifleman",
                "pharaoh": "Slain by the Pharaoh's Guardian", "bandit_king": "Executed by the Bandit King",
                "cave_mother": "Crushed by the Cave Matriarch", "scorpion_king": "Stung by the Scorpion King",
                "roc": "Dropped from the sky by the giant vulture",
                "biker": "Gunned down by a motorcycle bandit", "worm": "Swallowed by a sandworm",
                "outlaw": "Ridden down by the Red Rock Outlaws",
                "archer": "Shot full of arrows by a village archer",
                "mummy": "Strangled by a mummy's bandages"}
BODY_RADIUS = {"scorpion": 1.1, "beetle": 1.5, "giant": 2.4, "vulture": 0.9, "roc": 3.0, "biker": 0.9, "worm": 0.1,
               "raider": 0.45, "gunman": 0.45, "ghoul": 0.5, "archer": 0.45,
               "pharaoh": 0.6, "bandit_king": 0.5, "cave_mother": 1.9, "scorpion_king": 2.1, "mummy": 0.5,
               "native": 0.45, "trader": 0.45, "patron": 0.45, "buddy": 0.9, "outlaw": 1.0}
ENEMY_SHINE = {"beetle": 0.7, "cave_mother": 0.8, "scorpion": 0.45, "giant": 0.5, "scorpion_king": 0.9,
               "pharaoh": 0.35, "bandit_king": 0.2, "biker": 0.25}     # how glossy each creature looks
DOOR_HP = 6.0
DOOR_HEIGHT = 3             # blocks
LOSE_TRACK = 2.5            # they give up once you are this many sensing ranges away
FLASK_MAX = 4
# every gun you can pick in the start menu; the chosen ones fill the "pistol" and "rifle" hotbar slots
GUNS = {
    "revolver": {"name": "Revolver", "about": "Quick shots, 6 rounds", "damage": 1.0, "cooldown": 0.28, "mag": 6,
                 "reload": 1.3, "range": 110.0, "kick": 1.0, "zoom": 0.0, "volume": 1.0},
    "deagle": {"name": "Desert Eagle", "about": "Heavy hits, 7 rounds", "damage": 1.8, "cooldown": 0.5, "mag": 7,
               "reload": 1.6, "range": 130.0, "kick": 1.7, "zoom": 0.0, "volume": 1.0},
    "rifle": {"name": "Hunting rifle", "about": "Reliable, 5 rounds", "damage": 3.0, "cooldown": 0.95, "mag": 5,
              "reload": 2.1, "range": 190.0, "kick": 1.8, "zoom": 48.0, "volume": 1.0},
    "sniper": {"name": "Sniper rifle", "about": "Huge damage, 4 rounds", "damage": 5.0, "cooldown": 1.6, "mag": 4,
               "reload": 2.7, "range": 320.0, "kick": 2.4, "zoom": 62.0, "volume": 1.0},
}
# what you look like (your arms in first person, your legs and boots when you look down) - picked at the start
#   skin, sleeve (forearms), trim (cuffs, buckle), glove (None = bare hands), shirt, belt, pants, boots,
#   robe (None, or the colour of a long robe over the legs)
OUTFITS = {
    "nomad": dict(name="Nomad", skin=(0.55, 0.38, 0.26), sleeve=(0.17, 0.23, 0.47), trim=(0.86, 0.78, 0.60),
                  glove=None, shirt=(0.17, 0.23, 0.47), belt=(0.86, 0.78, 0.60), pants=(0.30, 0.26, 0.22),
                  boots=(0.38, 0.25, 0.14), robe=(0.17, 0.23, 0.47)),
    "explorer": dict(name="Explorer", skin=(0.88, 0.70, 0.57), sleeve=(0.86, 0.70, 0.57), trim=(0.70, 0.60, 0.40),
                     glove=None, shirt=(0.76, 0.66, 0.44), belt=(0.32, 0.21, 0.11), pants=(0.47, 0.34, 0.21),
                     boots=(0.26, 0.17, 0.10), robe=None),             # rolled-up sleeves: bare forearms
    "guard": dict(name="Caravan Guard", skin=(0.38, 0.25, 0.17), sleeve=(0.60, 0.13, 0.11), trim=(0.92, 0.74, 0.30),
                  glove=(0.38, 0.24, 0.13), shirt=(0.60, 0.13, 0.11), belt=(0.38, 0.24, 0.13),
                  pants=(0.18, 0.16, 0.15), boots=(0.12, 0.10, 0.09), robe=None),
    "ranger": dict(name="Ranger", skin=(0.70, 0.52, 0.38), sleeve=(0.34, 0.40, 0.24), trim=(0.22, 0.24, 0.15),
                   glove=(0.13, 0.13, 0.14), shirt=(0.34, 0.40, 0.24), belt=(0.20, 0.18, 0.14),
                   pants=(0.68, 0.60, 0.44), boots=(0.50, 0.38, 0.24), robe=None),
    "wraith": dict(name="Sand Wraith", skin=(0.62, 0.45, 0.32), sleeve=(0.13, 0.13, 0.15), trim=(0.86, 0.68, 0.30),
                   glove=(0.80, 0.74, 0.62), shirt=(0.13, 0.13, 0.15), belt=(0.86, 0.68, 0.30),
                   pants=(0.10, 0.10, 0.12), boots=(0.08, 0.08, 0.09), robe=(0.13, 0.13, 0.15)),   # wrapped hands
}
LOADOUT_CHOICES = {"pistol": ("revolver", "deagle"), "rifle": ("rifle", "sniper"), "blade": ("knife", "cutlass"),
                   "outfit": tuple(OUTFITS)}
WEAPONS = {"pistol": dict(GUNS["revolver"]), "rifle": dict(GUNS["rifle"])}    # replaced by the start-menu choice
SLOT_HINTS = {
    "blocks": "Left click: place a block     Right click: remove     1 again: door / bed     E: block type",
    "flask": "Left click: drink     (stand in an oasis to refill)",
    "pistol": "Left click: shoot     R: reload",
    "rifle": "Left click: shoot     Right click: aim     R: reload",
    "bottle": "Left click: drink to regenerate health     Right click: feed a friendly animal (it follows you)",
    "door": "Left click: place a door     Right click: pick it up     F: open / close",
    "bed": "Left click at night: sleep until morning (the bed falls apart)     Bosses drop beds",
    "blade": "Left click: slash     Never runs out of ammo",
}
LOOT = {
    "ruin": {"blocks": 16, "doors": 1, "bottles": 0, "pistol": 6, "rifle": 2, "flask": 0},
    "temple": {"blocks": 24, "doors": 1, "bottles": 1, "pistol": 10, "rifle": 4, "flask": 0},
    "pyramid": {"blocks": 30, "doors": 1, "bottles": 2, "pistol": 14, "rifle": 6, "flask": 2},
    "bandits": {"blocks": 8, "doors": 0, "bottles": 0, "pistol": 14, "rifle": 6, "flask": 0},
    "balloon": {"blocks": 10, "doors": 1, "bottles": 1, "pistol": 4, "rifle": 2, "flask": 4},
    "village": {"blocks": 14, "doors": 1, "bottles": 1, "pistol": 8, "rifle": 3, "flask": 2},
}
LOOT_TITLES = {"ruin": "Ruin treasure!", "temple": "Temple treasure!", "pyramid": "The pharaoh's burial treasure!",
               "bandits": "The bandits' stash!",
               "balloon": "Balloon supplies!", "village": "The village storehouse!"}


def rgb(c, a=1.0):
    return color.rgba(c[0], c[1], c[2], a)


def mix(a, b, t):
    return tuple(a[i] + (b[i] - a[i]) * t for i in range(len(a)))


def smooth_step(t):
    t = max(0.0, min(1.0, t))
    return t * t * (3 - 2 * t)


def keyframe(keys, u):
    """Smoothly blend between (time, (x, y, z)) keys at time u."""
    if u <= keys[0][0]:
        return Vec3(*keys[0][1])
    for (t0, a), (t1, b) in zip(keys, keys[1:]):
        if u <= t1:
            k = smooth_step((u - t0) / max(t1 - t0, 1e-6))
            return Vec3(*(a[i] + (b[i] - a[i]) * k for i in range(3)))
    return Vec3(*keys[-1][1])


def clamp(v, lo, hi):
    return max(lo, min(hi, v))


def set_text(text_entity, value):
    """Re-building text geometry is slow, so only do it when the text really changes."""
    if text_entity.text != value:
        text_entity.text = value


def set_visible(node: NodePath, visible: bool):
    """Show or hide a render node."""
    # Panda3D's bundled type stubs list NodePath methods as unbound functions; this call is correct.
    # noinspection PyArgumentList
    node.node().setOverallHidden(not visible)


def alpha_blend(node: NodePath) -> NodePath:
    node.setTransparency(TransparencyAttrib.MAlpha)
    return node


def additive(node: NodePath) -> NodePath:
    """Glows add light instead of veiling what's behind them."""
    # Panda3D's bundled type stubs get ColorBlendAttrib.make's overloads wrong; this call is correct.
    # noinspection PyArgumentList
    node.setAttrib(ColorBlendAttrib.make(ColorBlendAttrib.MAdd, ColorBlendAttrib.OIncomingAlpha,
                                         ColorBlendAttrib.OOne))
    node.setDepthWrite(False)
    node.setBin("transparent", 10)
    return node


def glowing(node: NodePath, fog: bool = False) -> NodePath:
    """Self-lit (ignores the sun). fog=False also makes it shine through fog."""
    node.setShaderInput("lit", 0.0)
    node.setShaderInput("no_fog", 0.0 if fog else 1.0)
    return node


# --------------------------------------------------------------------------
#  Pillow-made textures & UI art
# --------------------------------------------------------------------------
_FONTS = {}


def font(size, bold=False):
    key = (size, bold)
    if key not in _FONTS:
        # noinspection SpellCheckingInspection
        names = (["georgiab.ttf", "DejaVuSerif-Bold.ttf", "timesbd.ttf", "arialbd.ttf"] if bold else []) + \
                ["georgia.ttf", "DejaVuSerif.ttf", "times.ttf", "arial.ttf", "DejaVuSans.ttf"]
        found = None
        for name in names:
            try:
                found = ImageFont.truetype(name, size)
                break
            except OSError:
                continue
        _FONTS[key] = found or ImageFont.load_default(size)
    return _FONTS[key]


def draw_text(draw, xy, text, size, fill, bold=False, anchor="la", shadow=None):
    fnt = font(size, bold)
    if shadow:
        draw.text((xy[0] + 2, xy[1] + 3), text, font=fnt, fill=shadow, anchor=anchor)
    draw.text(xy, text, font=fnt, fill=fill, anchor=anchor)


def panda_texture(img, mip=True):
    img = img.convert("RGBA")
    tex = PandaTexture()
    tex.setup2dTexture(img.width, img.height, PandaTexture.TUnsignedByte, PandaTexture.FRgba)
    tex.setRamImageAs(img.transpose(Image.Transpose.FLIP_TOP_BOTTOM).tobytes(), "RGBA")
    tex.setMinfilter(SamplerState.FT_linear_mipmap_linear if mip else SamplerState.FT_linear)
    tex.setMagfilter(SamplerState.FT_linear)
    if mip:
        tex.setAnisotropicDegree(8)       # sand and stone stay crisp when seen at a low angle
    return tex


# --------------------------------------------------------------------------
#  Two-player co-op: a direct connection between two computers, joined with a lobby code
# --------------------------------------------------------------------------
NET_PORT = 47820            # the host listens on the first free port from here (up to NET_PORT + 15)
NET_RATE = 1 / 15           # seconds between state updates sent to your partner
CODE_ALPHABET = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"     # no I, L, O or U - easy to read out loud


def lobby_code(ip, port):
    """An address and port packed into 8 letters, like 4K2M-9QXA."""
    number = int.from_bytes(bytes(int(part) for part in ip.split(".")) + bytes([port - NET_PORT]), "big")
    text = ""
    for _ in range(8):
        text = CODE_ALPHABET[number % 32] + text
        number //= 32
    return text[:4] + "-" + text[4:]


def read_code(text):
    """What a typed lobby code means: ("online", room, relay) for a 6-letter online code, or ("direct", ip, port)
    for an 8-letter same-network code. (Forgiving about dashes, spaces, case, O/0 and I/L/1.)"""
    clean = text.upper().replace("-", "").replace(" ", "").replace("O", "0").replace("I", "1").replace("L", "1")
    if len(clean) == 6 and all(ch in CODE_ALPHABET for ch in clean[:5]) and clean[5].isdigit() \
            and int(clean[5]) < len(RELAY_BROKERS):
        return "online", clean[:5], int(clean[5])
    ip, port = parse_code(clean)
    return "direct", ip, port


def parse_code(text):
    """The address and port inside a same-network lobby code."""
    clean = text.upper().replace("-", "").replace(" ", "").replace("O", "0").replace("I", "1").replace("L", "1")
    if len(clean) != 8 or any(ch not in CODE_ALPHABET for ch in clean):
        raise ValueError("an online code looks like K7Q-M21, a same-network code like 4K2M-9QXA")
    number = 0
    for ch in clean:
        number = number * 32 + CODE_ALPHABET.index(ch)
    raw = number.to_bytes(5, "big")
    return ".".join(str(b) for b in raw[:4]), NET_PORT + raw[4]


def network_label(ip):
    """What kind of network an address is on, so the host knows which code to give."""
    a, b = (int(part) for part in ip.split(".")[:2])
    if a == 192 and b == 168 or a == 10 or a == 172 and 16 <= b <= 31:
        return "same Wi-Fi / home network"
    if a == 26:
        return "Radmin VPN"
    if a == 25:
        return "Hamachi"
    if a == 100 and 64 <= b <= 127:
        return "Tailscale / ZeroTier VPN"
    return "internet (needs port forwarding)"


def local_addresses():
    """This computer's own IPv4 addresses (home network first, then VPNs)."""
    found = set()
    try:
        found.update(socket.gethostbyname_ex(socket.gethostname())[2])
    except OSError:
        pass
    try:
        probe = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        probe.connect(("192.0.2.1", 9))                  # picks the main network (sends nothing)
        found.add(probe.getsockname()[0])
        probe.close()
    except OSError:
        pass
    order = ("same", "Radmin", "Tailscale", "Hamachi", "internet")
    found = [ip for ip in found if not ip.startswith(("127.", "169.254.", "0."))]
    return sorted(found, key=lambda ip: next(k for k, word in enumerate(order) if network_label(ip).startswith(word)))


class Net:
    """One connection to your partner: newline-separated JSON messages over TCP, read on a background thread."""

    def __init__(self):
        self.listener = None
        self.peer = None
        self.port = None
        self.alive = False
        self.error = None
        self.inbox = queue.Queue()
        self.lock = threading.Lock()

    def host(self):
        """Start waiting for a partner. Returns the port, or None if no port could be opened."""
        for port in range(NET_PORT, NET_PORT + 16):
            server = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            try:
                server.bind(("", port))
            except OSError:
                server.close()
                continue
            server.listen(1)
            self.listener, self.port = server, port
            threading.Thread(target=self._accept, daemon=True).start()
            return port
        self.error = "no free network port"
        return None

    def _accept(self):
        try:
            conn, _ = self.listener.accept()
        except OSError:
            return
        self._attach(conn)

    def join(self, ip, port):
        def connect():
            try:
                conn = socket.create_connection((ip, port), timeout=6)
            except OSError as err:
                self.error = "couldn't reach the host (%s)" % (err.strerror or err)
                return
            self._attach(conn)
        threading.Thread(target=connect, daemon=True).start()

    def _attach(self, conn):
        conn.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        conn.settimeout(None)
        self.peer = conn
        self.alive = True
        threading.Thread(target=self._read, daemon=True).start()

    def _read(self):
        buffer = b""
        try:
            while True:
                data = self.peer.recv(65536)
                if not data:
                    break
                buffer += data
                while b"\n" in buffer:
                    line, buffer = buffer.split(b"\n", 1)
                    try:
                        self.inbox.put(json.loads(line))
                    except ValueError:
                        continue                         # (a garbled line - skip just that one)
        except OSError:
            pass
        self.alive = False
        self.inbox.put({"t": "bye"})

    def send(self, message):
        if not self.alive:
            return
        data = (json.dumps(message, separators=(",", ":")) + "\n").encode()
        with self.lock:
            try:
                self.peer.sendall(data)
            except OSError:
                self.alive = False

    def poll(self):
        messages = []
        while True:
            try:
                messages.append(self.inbox.get_nowait())
            except queue.Empty:
                return messages

    def close(self):
        self.alive = False
        for sock in (self.peer, self.listener):
            if sock is not None:
                try:
                    sock.close()
                except OSError:
                    pass


RELAY_BROKERS = ("broker.hivemq.com", "broker.emqx.io", "test.mosquitto.org")   # free public MQTT relays
RELAY_TOPIC = "sandbound/v1/%s/%s"   # room, direction ("h2g" host to guest / "g2h" guest to host)
RELAY_TIMEOUT = 20.0                # seconds without a word from your partner before they count as gone


def online_code(room, broker):
    return room[:3] + "-" + room[3:] + str(broker)


class RelayLink:
    """One connection to one public MQTT relay (a tiny MQTT 3.1.1 client: connect, subscribe, publish, ping).
    It reconnects by itself if the relay drops it, and hands every message it receives to its Relay."""

    def __init__(self, owner, index):
        self.owner = owner
        self.index = index
        self.sock = None
        self.ready = False
        self.dead = False                # gave up (couldn't connect, or couldn't get back after a drop)
        self.lock = threading.Lock()
        self.pinged = 0.0

    def start(self):
        threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        while not self.owner.closing:
            if not any(self._connect() for _ in self._waits()):
                break
            try:
                self._read_packets()
            except (OSError, ValueError):
                pass
            self.ready = False
        self.ready = False
        self.dead = True

    @staticmethod
    def _waits():
        for pause in (0.0, 0.5, 1.0, 2.0, 4.0):
            time.sleep(pause)
            yield pause

    def _connect(self):
        if self.owner.closing:
            return False
        try:
            address = socket.getaddrinfo(RELAY_BROKERS[self.index], 1883, socket.AF_INET, socket.SOCK_STREAM)[0][4]
            sock = socket.create_connection(address, timeout=6)     # (IPv4: skips slow IPv6 attempts)
            client = ("sandbound-" + "".join(random.choice("0123456789abcdef") for _ in range(12))).encode()
            body = b"\x00\x04MQTT\x04\x02\x00\x3c" + len(client).to_bytes(2, "big") + client
            sock.sendall(b"\x10" + self._length(len(body)) + body)
            if sock.recv(4)[:1] != b"\x20":
                raise OSError("the relay refused the connection")
            topic = self.owner.in_topic.encode()
            body = b"\x00\x01" + len(topic).to_bytes(2, "big") + topic + b"\x00"
            sock.sendall(b"\x82" + self._length(len(body)) + body)
            sock.settimeout(None)
        except OSError:
            return False
        self.sock = sock
        self.pinged = time.time()
        self.ready = True
        return True

    @staticmethod
    def _length(n):
        out = b""
        while True:
            byte, n = n % 128, n // 128
            out += bytes([byte | (0x80 if n else 0)])
            if not n:
                return out

    def _recv_exact(self, n):
        data = b""
        while len(data) < n:
            chunk = self.sock.recv(n - len(data))
            if not chunk:
                raise OSError("closed")
            data += chunk
        return data

    def _read_packets(self):
        while True:
            kind = self._recv_exact(1)[0] >> 4
            length, shift = 0, 0
            while True:
                byte = self._recv_exact(1)[0]
                length += (byte & 0x7F) << shift
                shift += 7
                if not byte & 0x80:
                    break
            body = self._recv_exact(length) if length else b""
            if kind == 3:                                        # PUBLISH: a message from your partner
                topic_len = int.from_bytes(body[:2], "big")
                try:
                    message = json.loads(body[2 + topic_len:])
                except ValueError:
                    continue                                     # (garbled - skip just this one)
                if isinstance(message, dict):
                    self.owner.receive(message)

    def publish(self, payload):
        topic = self.owner.out_topic.encode()
        body = len(topic).to_bytes(2, "big") + topic + payload
        with self.lock:
            try:
                self.sock.sendall(b"\x30" + self._length(len(body)) + body)
            except (OSError, AttributeError):
                self.ready = False

    def ping(self, now):
        if self.ready and now - self.pinged > 20:                # keep the connection open
            self.pinged = now
            with self.lock:
                try:
                    self.sock.sendall(b"\xc0\x00")
                except OSError:
                    self.ready = False

    def close(self):
        with self.lock:
            try:
                if self.sock is not None:
                    self.sock.sendall(b"\xe0\x00")               # DISCONNECT
                    self.sock.close()
            except OSError:
                pass
        self.ready = False


class Relay:
    """Online co-op through free public MQTT relays: both games connect out to them, so no shared network, VPN or
    port forwarding is needed. Free relays are not always reliable, so we connect to ALL of them and listen on all;
    we send through one, and if your partner stops confirming what we send, we switch to the next. A dropped
    connection reconnects by itself. Same interface as Net: host / join / send / poll / close, alive and error."""

    SWITCH_AFTER = 2.5                   # seconds without your partner confirming our messages -> try another relay

    def __init__(self):
        self.links = []
        self.current = 0                 # the relay we send through
        self.alive = False               # heard from your partner (and not gone quiet since)
        self.error = None
        self.code = None                 # (host) the online code, once a relay is reached
        self.room = ""
        self.inbox = queue.Queue()
        self.out_topic = self.in_topic = ""
        self.heard = 0.0                 # when we last heard from your partner
        self.seq = 0                     # numbers on our messages...
        self.partner_seq = 0             # ...the newest one your partner sent us...
        self.acked = 0                   # ...and the newest of ours they confirmed
        self.acked_at = 0.0
        self.seen = set()                # message numbers already received (copies come through several relays)
        self.partner_me_seq = 0          # the newest position update from your partner so far
        self.seen_lock = threading.Lock()
        self.switched = 0.0
        self.hello = 0.0
        self.guest = False
        self.closing = False
        self.started = 0.0

    def host(self):
        self.room = "".join(random.choice(CODE_ALPHABET) for _ in range(5))
        self.out_topic, self.in_topic = RELAY_TOPIC % (self.room, "h2g"), RELAY_TOPIC % (self.room, "g2h")
        self._start()

    def join(self, room, _broker=0):
        self.guest = True
        self.room = room
        self.out_topic, self.in_topic = RELAY_TOPIC % (room, "g2h"), RELAY_TOPIC % (room, "h2g")
        self._start()

    def _start(self):
        self.started = time.time()
        self.links = [RelayLink(self, k) for k in range(len(RELAY_BROKERS))]
        for link in self.links:
            link.start()

    @property
    def ready(self):
        return any(link.ready for link in self.links)

    def receive(self, message):
        """(Called from the link threads.) A message from your partner, through any relay."""
        seq, ack = message.pop("q", None), message.pop("k", None)
        if seq is not None:
            with self.seen_lock:
                if seq in self.seen:
                    return                                       # (a copy that came through another relay)
                if message.get("t") == "me":                     # positions: only ever move forward in time
                    if seq <= self.partner_me_seq:
                        return
                    self.partner_me_seq = seq
                self.seen.add(seq)
                if len(self.seen) > 2000:
                    self.seen = {s for s in self.seen if s > seq - 1000}
                self.partner_seq = max(self.partner_seq, seq)
        if ack is not None and ack > self.acked:
            self.acked, self.acked_at = ack, time.time()
        self.heard = time.time()
        self.alive = True
        self.inbox.put(message)

    def send(self, message):
        if self.closing:
            return
        links = self.links
        if not links[self.current].ready:                       # our relay is down: use one that's up
            for step in range(1, len(links) + 1):
                if links[(self.current + step) % len(links)].ready:
                    self.current = (self.current + step) % len(links)
                    break
            else:
                return
        self.seq += 1
        message = dict(message, q=self.seq, k=self.partner_seq)
        payload = json.dumps(message, separators=(",", ":")).encode()
        for link in links:                       # through every relay at once: the first copy to arrive is used, so
            if link.ready:                       # one slow or lossy free relay can't make your partner stutter
                link.publish(payload)

    def poll(self):
        now = time.time()
        for link in self.links:
            link.ping(now)
        if self.room and self.code is None and self.ready:
            self.code = online_code(self.room, 0)
        if self.links and all(link.dead for link in self.links) and not self.error:
            self.error = "couldn't reach the online relays - check your internet connection"
        if self.guest and self.ready and not self.alive and now - self.hello > 1.0:
            self.hello = now                                     # knock until the host answers
            if now - self.switched > 2.0:                        # (through each relay in turn)
                self.switched = now
                self.current = (self.current + 1) % len(self.links)
            self.send({"t": "hello"})
        if self.alive:
            behind = now - max(self.acked_at, self.started)
            if behind > self.SWITCH_AFTER and now - self.switched > self.SWITCH_AFTER:
                self.switched = now                              # they're not getting ours: try the next relay
                self.current = (self.current + 1) % len(self.links)
                self.acked_at = now
            if now - self.heard > RELAY_TIMEOUT:                 # your partner went quiet: gone
                self.alive = False
                self.inbox.put({"t": "bye"})
        messages = []
        while True:
            try:
                messages.append(self.inbox.get_nowait())
            except queue.Empty:
                return messages

    def close(self):
        if self.ready:
            self.send({"t": "bye"})
        self.closing = True
        for link in self.links:
            link.close()
        self.alive = False


def mirage_model(parent) -> NodePath:
    """A false oasis: a pale shimmering pool with palms, see-through, that a parched or sunburnt traveller sees
    far off in the heat (Game.mirage_tick moves it, fades it and makes it waver)."""
    rnd = random.Random(7)
    mb = MeshBuilder()
    mb.add(cylinder_data(32, 20.0, 20.0, 0.15), (0.55, 0.8, 0.98, 1.0), offset=(0, 1.2, 0))    # the cool water
    mb.add(cylinder_data(32, 14.0, 14.0, 0.2), (0.85, 0.95, 1.0, 1.0), offset=(0, 1.22, 0))    # sky glinting on it
    for k in range(4):
        a = k * math.pi / 2 + rnd.uniform(-0.4, 0.4)
        x, z = math.cos(a) * 21, math.sin(a) * 21
        lean, yaw = rnd.uniform(0.15, 0.4), rnd.uniform(0, 2 * math.pi)
        top = (x + math.sin(lean) * math.cos(yaw) * 8, 8.5, z + math.sin(lean) * math.sin(yaw) * 8)
        mb.tube((x, -0.3, z), top, 0.4, 0.3, (0.72, 0.68, 0.66))                  # washed pale by the haze
        for j in range(8):
            b = 2 * math.pi * j / 8
            tip = (top[0] + math.cos(b) * 4, top[1] - 1.4, top[2] + math.sin(b) * 4)
            mb.slab(top, tip, 0.9, 0.08, (0.6, 0.76, 0.7))
    node = alpha_blend(glowing(mb.node(parent), fog=True))
    node.setDepthWrite(False)
    node.setBin("transparent", 5)
    set_visible(node, False)
    return node


def held_items(body):
    """Small models of everything a player can hold, in a person's right hand (one is shown at a time - see
    Game.pose_partner). The arm hangs along local -y, so with the arm raised to aim, -y points forward out of the
    hand (and +z points up): guns and blades lie along -y."""
    hand = next(shoulder for shoulder, side in body.arms if side == 1)
    metal, wood, dark = (0.18, 0.18, 0.2), (0.42, 0.25, 0.12), (0.1, 0.1, 0.11)
    shapes = {}
    mb = MeshBuilder()                                            # a revolver
    mb.box((0, -0.64, 0.0), (0.05, 0.07, 0.15), wood)               # grip
    mb.box((0, -0.68, 0.1), (0.06, 0.16, 0.08), metal)              # cylinder and frame
    mb.tube((0, -0.68, 0.11), (0, -0.95, 0.11), 0.022, 0.02, metal, 6)   # barrel
    shapes["pistol"] = mb
    mb = MeshBuilder()                                            # a long rifle with a wooden stock
    mb.tube((0, -0.5, 0.09), (0, -1.55, 0.09), 0.026, 0.022, dark, 8)    # barrel
    mb.box((0, -0.95, 0.04), (0.06, 0.5, 0.08), wood)               # forestock
    mb.slab((0, -0.55, 0.04), (0, -0.22, -0.04), 0.06, 0.11, wood)  # stock, back against the shoulder
    shapes["rifle"] = mb
    mb = MeshBuilder()                                            # a blade
    mb.box((0, -0.62, 0.05), (0.04, 0.12, 0.05), wood)              # grip
    mb.box((0, -0.69, 0.05), (0.12, 0.03, 0.03), (0.8, 0.62, 0.3))  # guard
    mb.box((0, -0.92, 0.05), (0.015, 0.42, 0.06), (0.8, 0.82, 0.86))     # blade
    shapes["blade"] = mb
    mb = MeshBuilder()                                            # a building block
    mb.box((0, -0.72, 0.12), (0.24, 0.24, 0.24), (0.86, 0.72, 0.5))
    shapes["blocks"] = mb
    mb = MeshBuilder()                                            # the water flask
    mb.ball((0, -0.72, 0.1), (0.16, 0.2, 0.08), (0.55, 0.38, 0.2))
    mb.tube((0, -0.6, 0.1), (0, -0.56, 0.1), 0.025, 0.025, dark, 6)
    shapes["flask"] = mb
    mb = MeshBuilder()                                            # a healing bottle
    mb.ball((0, -0.72, 0.1), (0.12, 0.14, 0.12), (0.85, 0.12, 0.12))
    mb.tube((0, -0.64, 0.1), (0, -0.58, 0.1), 0.025, 0.02, (0.9, 0.85, 0.75), 6)
    shapes["bottle"] = mb
    mb = MeshBuilder()                                            # a door, carried under the arm
    mb.box((0, -0.7, 0.2), (0.06, 0.5, 0.32), (0.55, 0.38, 0.22))
    shapes["door"] = mb
    mb = MeshBuilder()                                            # a rolled-up bed
    mb.tube((-0.12, -0.72, 0.12), (0.12, -0.72, 0.12), 0.09, 0.09, (0.75, 0.18, 0.15), 8)
    shapes["bed"] = mb
    nodes = {}
    for name, shape in shapes.items():
        holder = hand.attachNewNode("held-" + name)
        shape.node(holder)
        set_visible(holder, False)
        nodes[name] = holder
    return nodes


def quiet_entities():
    """Every frame ursina walks every enabled entity (and each one's parents) just to see whether it has an update
    to run. Almost none of ours do: flag those with no update, input or scripts so ursina skips them at once.
    (Run now and then, so entities made later - enemies, traders, bubbles - are flagged too.)"""
    for e in scene.entities:
        if not e.ignore and not callable(getattr(e, "update", None)) and not callable(getattr(e, "input", None)) \
                and not getattr(e, "scripts", None):
            e.ignore = True


def ui_texture(img):
    return Texture(panda_texture(img, False))


def sand_image():
    size = 256
    base = Image.effect_noise((size, size), 30).filter(ImageFilter.GaussianBlur(0.6))
    ripples = Image.new("L", (size, size))
    pixels = ripples.load()
    for y in range(size):
        for x in range(size):
            v = math.sin(2 * math.pi * (y * 6 / size + 0.12 * math.sin(2 * math.pi * x * 2 / size)))
            pixels[x, y] = int(128 + 40 * v)
    lum = ImageChops.add(base, ripples, scale=2.0).point(lambda value: int(212 + (value - 128) * 0.4))
    return Image.merge("RGB", (lum, lum, lum))


def stone_image():
    size = 256
    lum = ImageChops.add(Image.effect_noise((size // 8, size // 8), 50).resize((size, size), BICUBIC),
                         Image.effect_noise((size, size), 22), scale=2.0)
    lum = lum.point(lambda value: int(215 + (value - 128) * 0.45))
    draw = ImageDraw.Draw(lum)
    for y in range(0, size, 64):          # carved block lines
        draw.line([(0, y), (size, y)], fill=160, width=3)
        offset = 0 if (y // 64) % 2 else 64
        for x in range(offset, size, 128):
            draw.line([(x, y), (x, y + 64)], fill=160, width=3)
    return Image.merge("RGB", (lum, lum, lum))


def rock_image():
    """Rough, cracked rock for caves and cliffs."""
    size = 256
    lum = ImageChops.add(Image.effect_noise((size // 16, size // 16), 60).resize((size, size), BICUBIC),
                         Image.effect_noise((size // 4, size // 4), 40).resize((size, size), BICUBIC), scale=2.0)
    lum = ImageChops.add(lum, Image.effect_noise((size, size), 25), scale=2.0)
    lum = lum.point(lambda value: int(205 + (value - 128) * 0.55))
    draw = ImageDraw.Draw(lum)
    rnd = random.Random(9)
    for _ in range(14):                     # cracks
        x, y = rnd.uniform(0, size), rnd.uniform(0, size)
        points = [(x, y)]
        for _ in range(5):
            x += rnd.uniform(-22, 22)
            y += rnd.uniform(-22, 22)
            points.append((x, y))
        draw.line(points, fill=150, width=2)
    return Image.merge("RGB", (lum, lum, lum))


def brick_image():
    """Texture for building blocks: one sandstone block with a chiseled rim."""
    size = 128
    lum = ImageChops.add(Image.effect_noise((size // 8, size // 8), 40).resize((size, size), BICUBIC),
                         Image.effect_noise((size, size), 18), scale=2.0)
    lum = lum.point(lambda value: int(220 + (value - 128) * 0.4))
    draw = ImageDraw.Draw(lum)
    draw.rectangle((0, 0, size - 1, size - 1), outline=150, width=6)
    draw.rectangle((7, 7, size - 8, size - 8), outline=245, width=2)
    draw.line([(0, size // 2), (size, size // 2)], fill=175, width=3)
    draw.line([(size // 2, 0), (size // 2, size // 2)], fill=175, width=3)
    return Image.merge("RGB", (lum, lum, lum))


def glow_image(tint=(255, 230, 170), size=128, power=2.2):
    img = Image.new("RGBA", (size, size))
    pixels = img.load()
    centre = size / 2
    for y in range(size):
        for x in range(size):
            d = min(1.0, math.hypot(x - centre + 0.5, y - centre + 0.5) / centre)
            pixels[x, y] = (tint[0], tint[1], tint[2], int(255 * (1 - d) ** power))
    return img


def vignette_image(tint):
    size = 256
    img = Image.new("RGBA", (size, size))
    pixels = img.load()
    for y in range(size):
        for x in range(size):
            d = math.hypot((x - size / 2) / (size / 2), (y - size / 2) / (size / 2))
            pixels[x, y] = (tint[0], tint[1], tint[2], int(255 * smooth_step((d - 0.55) / 0.75)))
    return img


def fabric_icon(size=64):
    """The fabrics currency: three folded cloths stacked up (red, indigo and cream)."""
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink = (40, 24, 14, 255)
    for k, col in enumerate(((235, 225, 200), (60, 70, 150), (190, 50, 40))):
        y = size * 0.62 - k * size * 0.2
        draw.rounded_rectangle((size * 0.12, y, size * 0.88, y + size * 0.22), size * 0.06, fill=col + (255,),
                               outline=ink, width=2)
        draw.line((size * 0.2, y + size * 0.11, size * 0.8, y + size * 0.11), fill=ink, width=1)   # the fold
    return img


def shadow_image(size=128):
    """A soft round shadow that fades out at the edge (laid flat on the ground under creatures)."""
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    px = img.load()
    for y in range(size):
        for x in range(size):
            r = math.hypot(x - size / 2 + 0.5, y - size / 2 + 0.5) / (size / 2)
            if r < 1:
                px[x, y] = (12, 8, 4, int(150 * (1 - r * r) ** 1.6))
    return img


def puff_image(tint=(235, 200, 150)):
    size = 64
    mask = Image.new("L", (size, size), 0)
    ImageDraw.Draw(mask).ellipse((10, 10, size - 10, size - 10), fill=255)
    img = Image.new("RGBA", (size, size), (tint[0], tint[1], tint[2], 0))
    img.putalpha(mask.filter(ImageFilter.GaussianBlur(8)))
    return img


def splat_image(seed):
    """A blood splatter decal, different for every seed."""
    rnd = random.Random(seed)
    size = 128
    mask = Image.new("L", (size, size), 0)
    draw = ImageDraw.Draw(mask)
    c = size / 2
    for _ in range(9):
        r = rnd.uniform(10, 26)
        ox, oy = rnd.uniform(-16, 16), rnd.uniform(-16, 16)
        draw.ellipse((c + ox - r, c + oy - r * 0.8, c + ox + r, c + oy + r * 0.8), fill=230)
    for _ in range(22):
        a = rnd.uniform(0, 2 * math.pi)
        d = rnd.uniform(24, 58)
        r = rnd.uniform(2, 6)
        draw.ellipse((c + math.cos(a) * d - r, c + math.sin(a) * d - r, c + math.cos(a) * d + r,
                      c + math.sin(a) * d + r), fill=210)
    img = Image.new("RGBA", (size, size), (110, 6, 6, 0))
    img.putalpha(mask.filter(ImageFilter.GaussianBlur(1.2)))
    return img


def crosshair_image():
    size = 128
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    c = size // 2
    for col, w in (((0, 0, 0, 150), 7), ((255, 240, 210, 230), 3)):
        draw.ellipse((c - 26, c - 26, c + 26, c + 26), outline=col, width=w)
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            draw.line([(c + dx * 34, c + dy * 34), (c + dx * 54, c + dy * 54)], fill=col, width=w)
    draw.ellipse((c - 4, c - 4, c + 4, c + 4), fill=(255, 240, 210, 230))
    return img


def hitmarker_image():
    size = 128
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    c = size // 2
    for col, w in (((0, 0, 0, 160), 10), ((255, 60, 40, 255), 5)):
        for dx, dy in ((1, 1), (-1, 1), (1, -1), (-1, -1)):
            draw.line([(c + dx * 16, c + dy * 16), (c + dx * 40, c + dy * 40)], fill=col, width=w)
    return img


def scope_image(aspect):
    h = 720
    w = int(h * aspect)
    img = Image.new("RGBA", (w, h), (0, 0, 0, 255))
    draw = ImageDraw.Draw(img)
    c, r = (w // 2, h // 2), 310
    draw.ellipse((c[0] - r, c[1] - r, c[0] + r, c[1] + r), fill=(0, 0, 0, 0))
    draw.ellipse((c[0] - r, c[1] - r, c[0] + r, c[1] + r), outline=(20, 14, 8, 255), width=14)
    draw.line([(c[0] - r, c[1]), (c[0] - 12, c[1])], fill=(0, 0, 0, 255), width=3)
    draw.line([(c[0] + 12, c[1]), (c[0] + r, c[1])], fill=(0, 0, 0, 255), width=3)
    draw.line([(c[0], c[1] + 12), (c[0], c[1] + r)], fill=(0, 0, 0, 255), width=3)
    draw.line([(c[0], c[1] - r), (c[0], c[1] - 12)], fill=(0, 0, 0, 255), width=2)
    draw.ellipse((c[0] - 3, c[1] - 3, c[0] + 3, c[1] + 3), fill=(200, 30, 20, 255))
    return img


def block_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    c, s = size / 2, size * 0.34
    top = [(c, c - s), (c + s * 0.95, c - s * 0.5), (c, c), (c - s * 0.95, c - s * 0.5)]
    left = [(c - s * 0.95, c - s * 0.5), (c, c), (c, c + s * 1.05), (c - s * 0.95, c + s * 0.55)]
    right = [(c, c), (c + s * 0.95, c - s * 0.5), (c + s * 0.95, c + s * 0.55), (c, c + s * 1.05)]
    ink = (60, 36, 20)
    for face, fill in ((top, (236, 206, 156)), (left, (196, 156, 108)), (right, (160, 122, 82))):
        draw.polygon(face, fill=fill)
        draw.line(face + [face[0]], fill=ink, width=4)
    draw.line([(c - s * 0.95, c + s * 0.02), (c, c + s * 0.52)], fill=ink, width=2)
    draw.line([(c, c + s * 0.52), (c + s * 0.95, c + s * 0.02)], fill=ink, width=2)
    return img


def flask_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    c = size / 2
    draw.arc((c - 40, c - 52, c + 40, c + 10), 200, 340, fill=(90, 60, 34), width=6)      # strap
    draw.ellipse((c - 36, c - 22, c + 36, c + 48), fill=(132, 90, 54), outline=(60, 36, 20), width=5)
    draw.ellipse((c - 26, c - 12, c + 26, c + 38), outline=(176, 130, 80), width=3)
    draw.rectangle((c - 9, c - 40, c + 9, c - 20), fill=(150, 150, 160), outline=(60, 36, 20), width=3)
    draw.rectangle((c - 12, c - 48, c + 12, c - 38), fill=(90, 60, 34), outline=(60, 36, 20), width=3)
    draw.ellipse((c - 18, c, c - 4, c + 14), fill=(120, 190, 235))
    return img


def pistol_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink, steel, dark, wood = (30, 20, 12), (150, 152, 162), (80, 82, 92), (130, 74, 36)
    draw.rectangle((44, 46, 118, 58), fill=steel, outline=ink, width=3)                    # barrel
    draw.rectangle((34, 40, 62, 70), fill=dark, outline=ink, width=3)                      # cylinder
    for y in (48, 56, 64):
        draw.line([(36, y), (60, y)], fill=ink, width=2)
    draw.polygon([(20, 44), (36, 40), (36, 70), (30, 72)], fill=dark, outline=ink)         # frame
    draw.polygon([(22, 66), (36, 68), (28, 108), (10, 104)], fill=wood, outline=ink)       # grip
    draw.arc((34, 60, 58, 88), 0, 180, fill=ink, width=3)                                  # trigger guard
    draw.rectangle((112, 40, 117, 46), fill=ink)                                           # sight
    return img


def rifle_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink, steel, dark, wood = (30, 20, 12), (150, 152, 162), (70, 72, 80), (130, 74, 36)
    draw.polygon([(4, 70), (40, 58), (56, 60), (56, 72), (12, 92)], fill=wood, outline=ink)  # stock
    draw.rectangle((50, 56, 82, 70), fill=dark, outline=ink, width=3)                       # receiver
    draw.rectangle((80, 59, 124, 65), fill=steel, outline=ink, width=2)                     # barrel
    draw.rectangle((54, 44, 84, 52), fill=dark, outline=ink, width=2)                       # scope
    draw.rectangle((50, 42, 56, 54), fill=dark, outline=ink, width=2)
    draw.rectangle((82, 42, 88, 54), fill=dark, outline=ink, width=2)
    draw.line([(66, 70), (70, 80)], fill=ink, width=4)                                      # trigger
    draw.polygon([(84, 66), (110, 66), (108, 72), (84, 72)], fill=wood, outline=ink)        # forestock
    return img


def deagle_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink, steel, shine, dark, grip = (30, 20, 12), (176, 178, 186), (228, 230, 236), (90, 92, 100), (48, 44, 42)
    draw.polygon([(18, 38), (118, 38), (118, 58), (18, 58)], fill=steel, outline=ink)        # heavy slide
    draw.line([(22, 43), (114, 43)], fill=shine, width=3)
    for x in range(26, 50, 6):                                                              # slide serrations
        draw.line([(x, 46), (x, 56)], fill=dark, width=2)
    draw.rectangle((100, 58, 118, 66), fill=dark, outline=ink, width=2)                      # barrel lip
    draw.polygon([(26, 58), (66, 58), (64, 70), (30, 70)], fill=dark, outline=ink)           # frame
    draw.polygon([(26, 66), (50, 66), (40, 112), (14, 108)], fill=grip, outline=ink)        # grip
    draw.arc((44, 60, 72, 90), 0, 180, fill=ink, width=3)                                    # trigger guard
    draw.rectangle((112, 32, 117, 38), fill=ink)                                             # sight
    return img


def sniper_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink, steel, dark, stock = (30, 20, 12), (150, 152, 162), (52, 56, 50), (92, 98, 74)
    draw.polygon([(2, 66), (30, 58), (44, 60), (44, 72), (10, 88), (2, 84)], fill=stock, outline=ink)  # stock
    draw.rectangle((40, 58, 70, 70), fill=dark, outline=ink, width=3)                       # receiver
    draw.rectangle((68, 61, 126, 66), fill=steel, outline=ink, width=2)                     # long barrel
    draw.rectangle((118, 59, 126, 68), fill=dark, outline=ink, width=2)                     # muzzle brake
    draw.rectangle((42, 38, 84, 50), fill=dark, outline=ink, width=2)                       # big scope
    draw.rectangle((36, 36, 44, 52), fill=dark, outline=ink, width=2)
    draw.rectangle((82, 34, 90, 54), fill=dark, outline=ink, width=2)
    draw.line([(52, 50), (52, 58)], fill=ink, width=3)
    draw.line([(76, 50), (76, 58)], fill=ink, width=3)
    draw.line([(96, 66), (88, 86)], fill=ink, width=3)                                      # bipod
    draw.line([(98, 66), (106, 86)], fill=ink, width=3)
    return img


WAYPOINT_COLOURS = [(235, 60, 50), (60, 170, 240), (90, 210, 90), (245, 200, 50), (200, 90, 230), (250, 140, 40),
                    (240, 240, 240), (40, 220, 200)]
MAX_WAYPOINTS = len(WAYPOINT_COLOURS)


def waypoint_icon(tint, size=128):
    """A map pin in the waypoint's colour."""
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    c = size / 2
    ink = (30, 20, 12)
    draw.polygon([(c - 26, c - 10), (c + 26, c - 10), (c, c + 54)], fill=tint, outline=ink)
    draw.ellipse((c - 34, c - 58, c + 34, c + 10), fill=tint, outline=ink, width=5)
    draw.ellipse((c - 13, c - 37, c + 13, c - 11), fill=(255, 250, 235), outline=ink, width=3)
    return img


def knife_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink, steel, shine, wood, brass = (30, 20, 12), (175, 178, 188), (235, 238, 245), (120, 66, 32), (200, 150, 60)
    draw.polygon([(54, 74), (104, 22), (114, 16), (108, 30), (64, 84)], fill=steel, outline=ink)    # blade
    draw.line([(62, 72), (104, 28)], fill=shine, width=3)                                          # edge glint
    draw.polygon([(44, 66), (52, 58), (74, 82), (66, 90)], fill=brass, outline=ink)                # guard
    draw.polygon([(22, 104), (52, 72), (60, 80), (30, 112)], fill=wood, outline=ink)               # handle
    for t in (0.35, 0.65):
        draw.line([(22 + 30 * t + 3, 104 - 32 * t), (30 + 30 * t + 3, 112 - 32 * t)], fill=ink, width=2)
    return img


def cutlass_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink, steel, shine, wood, brass = (30, 20, 12), (175, 178, 188), (235, 238, 245), (110, 60, 30), (205, 155, 60)
    outer = [(40, 82), (70, 52), (96, 30), (116, 16), (122, 12)]          # a curved, widening blade
    inner = [(120, 18), (104, 40), (80, 64), (52, 92)]
    draw.polygon(outer + inner, fill=steel, outline=ink)
    draw.line([(50, 80), (76, 56), (100, 34), (118, 16)], fill=shine, width=3)
    draw.arc((10, 70, 60, 122), 200, 330, fill=brass, width=7)                                   # knuckle guard
    draw.ellipse((34, 76, 58, 100), fill=brass, outline=ink, width=3)                             # cup guard
    draw.polygon([(14, 112), (38, 86), (46, 94), (22, 120)], fill=wood, outline=ink)              # grip
    return img


def bottle_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    c = size / 2
    ink = (40, 10, 10)
    draw.ellipse((c - 34, c - 18, c + 34, c + 48), fill=(205, 34, 46), outline=ink, width=5)
    draw.rectangle((c - 11, c - 44, c + 11, c - 14), fill=(205, 34, 46), outline=ink, width=4)
    draw.rectangle((c - 14, c - 54, c + 14, c - 42), fill=(150, 104, 60), outline=ink, width=3)
    draw.ellipse((c - 22, c - 6, c - 8, c + 14), fill=(255, 170, 170))
    draw.rectangle((c - 4, c + 4, c + 4, c + 30), fill=(255, 240, 240))                    # healing cross
    draw.rectangle((c - 13, c + 13, c + 13, c + 21), fill=(255, 240, 240))
    return img


def chest_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink = (40, 22, 10)
    draw.rounded_rectangle((14, 30, 114, 62), 14, fill=(150, 92, 44), outline=ink, width=5)
    draw.rectangle((14, 60, 114, 104), fill=(132, 80, 38), outline=ink, width=5)
    for x in (34, 94):
        draw.rectangle((x - 5, 30, x + 5, 104), fill=(222, 176, 70), outline=ink, width=2)
    draw.rectangle((56, 52, 72, 72), fill=(240, 200, 80), outline=ink, width=3)
    return img


def bed_icon(size=128):
    """A camp bed with a red blanket and a pillow."""
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink = (40, 22, 10)
    draw.rectangle((12, 40, 24, 104), fill=(130, 80, 40), outline=ink, width=4)       # headboard
    draw.rectangle((14, 70, 116, 90), fill=(120, 74, 36), outline=ink, width=4)       # frame
    draw.rectangle((104, 70, 116, 104), fill=(130, 80, 40), outline=ink, width=4)
    draw.rounded_rectangle((26, 54, 56, 72), 6, fill=(240, 232, 215), outline=ink, width=4)   # pillow
    draw.rounded_rectangle((50, 56, 112, 76), 6, fill=(190, 40, 35), outline=ink, width=4)    # blanket
    return img


def cave_icon(size=128):
    """A rocky mound with a dark cave mouth, for the compass."""
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink = (40, 22, 10)
    draw.polygon([(8, 110), (30, 40), (64, 18), (100, 36), (120, 110)], fill=(150, 112, 80), outline=ink)
    draw.line([(8, 110), (30, 40), (64, 18), (100, 36), (120, 110), (8, 110)], fill=ink, width=5)
    draw.chord((36, 52, 92, 150), 180, 360, fill=(20, 12, 8), outline=ink, width=4)
    return img


def skull_icon(size=128):
    """Boss marker."""
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink = (40, 10, 6)
    draw.ellipse((22, 14, 106, 92), fill=(235, 225, 200), outline=ink, width=5)
    draw.rectangle((42, 80, 86, 112), fill=(235, 225, 200), outline=ink, width=5)
    for x in (46, 82):
        draw.ellipse((x - 14, 42, x + 14, 70), fill=(150, 20, 15))
    draw.polygon([(64, 70), (56, 84), (72, 84)], fill=ink)
    return img


def plank_image():
    """Weathered wooden planks with iron bands, for doors."""
    w, h = 128, 256
    img = Image.new("RGB", (w, h), (120, 74, 38))
    draw = ImageDraw.Draw(img)
    rnd = random.Random(3)
    for k in range(4):
        x0 = k * 32
        tone_k = rnd.uniform(0.85, 1.1)
        draw.rectangle((x0, 0, x0 + 31, h), fill=(int(128 * tone_k), int(80 * tone_k), int(42 * tone_k)))
        for _ in range(14):                       # wood grain
            gx = x0 + rnd.uniform(3, 28)
            draw.line([(gx, 0), (gx + rnd.uniform(-3, 3), h)], fill=(int(96 * tone_k), int(58 * tone_k), 30), width=1)
        draw.line([(x0, 0), (x0, h)], fill=(58, 34, 16), width=3)
    for y in (36, h - 44):                        # iron bands with rivets
        draw.rectangle((0, y, w, y + 16), fill=(70, 70, 76))
        for x in range(10, w, 30):
            draw.ellipse((x - 3, y + 5, x + 3, y + 11), fill=(150, 150, 158))
    return img


def door_icon(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    ink = (40, 22, 10)
    draw.rectangle((28, 10, 100, 118), fill=(90, 80, 70), outline=ink, width=4)            # frame
    draw.rectangle((36, 18, 92, 118), fill=(140, 86, 42), outline=ink, width=3)            # door
    for x in (50, 64, 78):
        draw.line([(x, 18), (x, 118)], fill=(96, 58, 28), width=3)
    for y in (32, 96):
        draw.rectangle((36, y, 92, y + 7), fill=(80, 80, 86))
    draw.ellipse((80, 62, 88, 70), fill=(230, 190, 80), outline=ink, width=2)               # handle
    return img


def slot_image(selected):
    size = 128
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    if selected:
        draw.rounded_rectangle((2, 2, size - 3, size - 3), 22, fill=(70, 44, 20, 215), outline=(255, 222, 130, 255),
                               width=9)
        draw.rounded_rectangle((13, 13, size - 14, size - 14), 14, outline=(255, 240, 190, 120), width=2)
    else:
        draw.rounded_rectangle((6, 6, size - 7, size - 7), 20, fill=(30, 18, 10, 170), outline=(200, 160, 100, 210),
                               width=4)
    return img


def drop_image(size=96):
    img = Image.new("RGBA", (size * 2, size * 2), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    c, s = size, size * 0.62
    points = [(c, c - s * 1.45)] + [(c + s * math.cos(math.radians(a)), c + s * 0.35 + s * math.sin(math.radians(a)))
                                    for a in range(-20, 201, 10)]
    draw.polygon(points, fill=(70, 160, 235))
    draw.line(points + [points[0]], fill=(20, 50, 100), width=8)
    draw.ellipse((c - s * 0.5, c, c - s * 0.1, c + s * 0.45), fill=(200, 235, 255))
    return img.resize((size, size), LANCZOS)


def sun_icon_image(size=96):
    img = Image.new("RGBA", (size * 2, size * 2), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    c = size
    for k in range(12):
        a = k * math.pi / 6
        draw.line([(c + math.cos(a) * size * 0.55, c + math.sin(a) * size * 0.55),
                   (c + math.cos(a) * size * 0.92, c + math.sin(a) * size * 0.92)], fill=(255, 170, 40), width=12)
    draw.ellipse((c - size * 0.45, c - size * 0.45, c + size * 0.45, c + size * 0.45), fill=(255, 196, 60),
                 outline=(150, 70, 10), width=8)
    return img.resize((size, size), LANCZOS)


def moon_image(size=128):
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    c, r = size / 2, size * 0.32
    halo = Image.new("L", (size, size), 0)
    ImageDraw.Draw(halo).ellipse((c - r * 1.5, c - r * 1.5, c + r * 1.5, c + r * 1.5), fill=70)
    img.paste((200, 215, 255, 255), (0, 0), halo.filter(ImageFilter.GaussianBlur(10)))
    draw.ellipse((c - r, c - r, c + r, c + r), fill=(236, 238, 228, 255))
    rnd = random.Random(7)
    for _ in range(7):                                    # craters
        cr = rnd.uniform(3, 8)
        a, d = rnd.uniform(0, 2 * math.pi), rnd.uniform(0, r - cr)
        x, y = c + math.cos(a) * d, c + math.sin(a) * d
        draw.ellipse((x - cr, y - cr, x + cr, y + cr), fill=(206, 208, 200, 255))
    return img


def star_dome(count=600):
    """Tiny star triangles scattered over the upper sky."""
    rnd = random.Random(11)
    vertices, tris, cols = [], [], []
    for _ in range(count):
        az = rnd.uniform(0, 2 * math.pi)
        el = math.asin(rnd.uniform(0.05, 1.0))
        d = Vec3(math.cos(el) * math.sin(az), math.sin(el), math.cos(el) * math.cos(az))
        side = Vec3(math.cos(az), 0, -math.sin(az))
        up = d.cross(side).normalized()
        size = rnd.uniform(0.0012, 0.0032)
        base = len(vertices)
        for p in (d + up * size, d - up * size + side * size, d - up * size - side * size):
            vertices.append((p.x, p.y, p.z))
        tris += [base, base + 1, base + 2]
        b = rnd.uniform(0.6, 1.0)
        cols += [color.rgba(b, b, min(1.0, b * 1.1), 1)] * 3
    dome = Entity(model=Mesh(vertices=vertices, triangles=tris, colors=cols), scale=1300, shader=unlit_shader,
                  double_sided=True)
    dome.setBin("background", 2)
    dome.setDepthWrite(False)
    return alpha_blend(dome)


def heart_image(size=96):
    img = Image.new("RGBA", (size * 2, size * 2), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    points = []
    for k in range(100):
        t = k / 100 * 2 * math.pi
        x = 16 * math.sin(t) ** 3
        y = 13 * math.cos(t) - 5 * math.cos(2 * t) - 2 * math.cos(3 * t) - math.cos(4 * t)
        points.append((size + x * size / 19, size - y * size / 19))
    draw.polygon(points, fill=(220, 50, 50))
    draw.line(points + [points[0]], fill=(90, 10, 10), width=8)
    draw.ellipse((size * 0.55, size * 0.6, size * 0.85, size * 0.9), fill=(255, 170, 170))
    return img.resize((size, size), LANCZOS)


def parchment(w, h, base=(236, 214, 170)):
    dark = tuple(int(v * 0.8) for v in base)
    img = Image.new("RGB", (w, h), base)
    blot = Image.effect_noise((max(2, w // 22), max(2, h // 22)), 70).resize((w, h), BICUBIC)
    blot = blot.point(lambda level: max(0, min(140, int((level - 120) * 1.5))))
    img = Image.composite(Image.new("RGB", (w, h), dark), img, blot)
    mask = Image.new("L", (w // 8, h // 8), 0)
    ImageDraw.Draw(mask).ellipse((-w // 80, -h // 80, w // 8 + w // 80, h // 8 + h // 80), fill=255)
    mask = mask.filter(ImageFilter.GaussianBlur(min(w, h) / 70)).resize((w, h), BICUBIC)
    edge = ImageChops.invert(mask).point(lambda level: int(level * 0.55))
    return Image.composite(Image.new("RGB", (w, h), tuple(int(v * 0.55) for v in base)), img, edge)


def gold_text(img, xy, text, size, anchor="mm", stroke=8, top=(255, 236, 160), bottom=(200, 110, 30)):
    """Big title lettering: a gold gradient with a dark outline and a soft drop shadow."""
    fnt = font(size, True)
    mask = Image.new("L", img.size, 0)
    ImageDraw.Draw(mask).text(xy, text, font=fnt, anchor=anchor, fill=255)
    outline = Image.new("L", img.size, 0)
    ImageDraw.Draw(outline).text(xy, text, font=fnt, anchor=anchor, fill=255, stroke_width=stroke, stroke_fill=255)
    shadow = outline.filter(ImageFilter.GaussianBlur(10))
    img.paste((20, 8, 2, 255), (8, 12), shadow.point(lambda v: int(v * 0.7)))
    img.paste((48, 22, 8, 255), (0, 0), outline)
    box = mask.getbbox() or (0, 0, 1, 1)
    gradient = Image.new("RGBA", img.size)
    gd = ImageDraw.Draw(gradient)
    for y in range(box[1], box[3] + 1):
        t = (y - box[1]) / max(1, box[3] - box[1])
        t = t * t * (3 - 2 * t)
        gd.line([(box[0], y), (box[2], y)], fill=tuple(int(a + (b - a) * t) for a, b in zip(top, bottom)) + (255,))
    img.paste(gradient, (0, 0), mask)
    glint = Image.new("L", img.size, 0)                  # a bright band across the top of the letters
    ImageDraw.Draw(glint).rectangle((box[0], box[1] + (box[3] - box[1]) * 0.18, box[2],
                                     box[1] + (box[3] - box[1]) * 0.3), fill=90)
    img.paste((255, 252, 230, 255), (0, 0), ImageChops.multiply(glint, mask))


def title_logo_image():
    """The start screen's emblem: a setting sun with rays over dunes, a caravan on the ridge, and SANDBOUND."""
    w, h = 1500, 760
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    cx, cy = w // 2, 330
    glow = Image.new("L", (w, h), 0)
    ImageDraw.Draw(glow).ellipse((cx - 330, cy - 330, cx + 330, cy + 330), fill=150)
    img.paste((255, 170, 70, 255), (0, 0), glow.filter(ImageFilter.GaussianBlur(70)))
    rays = Image.new("L", (w, h), 0)
    rd = ImageDraw.Draw(rays)
    for k in range(18):                                  # sun rays fanning out
        a0 = k / 18 * 2 * math.pi
        a1 = a0 + 0.09
        rd.polygon([(cx, cy), (cx + math.cos(a0) * 560, cy + math.sin(a0) * 560),
                    (cx + math.cos(a1) * 560, cy + math.sin(a1) * 560)], fill=70)
    rays = rays.filter(ImageFilter.GaussianBlur(6))
    fade = Image.new("L", (w, h), 0)
    ImageDraw.Draw(fade).ellipse((cx - 560, cy - 560, cx + 560, cy + 560), fill=255)
    img.paste((255, 214, 120, 255), (0, 0), ImageChops.multiply(rays, fade.filter(ImageFilter.GaussianBlur(120))))
    sun = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    sd = ImageDraw.Draw(sun)
    for r in range(190, 0, -2):                          # the sun disc, hot white in the middle
        t = r / 190
        sd.ellipse((cx - r, cy - r, cx + r, cy + r), fill=(255, int(250 - 80 * t), int(210 - 160 * t), 255))
    img.alpha_composite(sun)
    dunes = Image.new("RGBA", (w, h), (0, 0, 0, 0))      # dune silhouettes in front of the sun
    dd = ImageDraw.Draw(dunes)
    for tier, (base, amp, col) in enumerate(((410, 40, (120, 52, 26, 255)), (450, 34, (82, 34, 18, 255)))):
        pts = [(0, h)]
        for x in range(0, w + 1, 10):
            pts.append((x, base + amp * math.sin(x / (150 + tier * 60) + tier * 2) - 25 * math.sin(x / 61)))
        pts.append((w, h))
        dd.polygon(pts, fill=col)
    mask = Image.new("L", (w, h), 0)
    ImageDraw.Draw(mask).ellipse((cx - 600, 40, cx + 600, 600), fill=255)
    mask = mask.filter(ImageFilter.GaussianBlur(50))
    img.paste(dunes, (0, 0), ImageChops.multiply(dunes.getchannel("A"), mask))
    walk = ImageDraw.Draw(img)                           # a little caravan of camels and riders on the far ridge
    ink = (60, 24, 10, 255)
    for k, x in enumerate((cx - 260, cx - 185, cx - 110)):
        y = 418 + 10 * math.sin(x / 150) - 8 * math.sin(x / 61) - 22
        walk.ellipse((x - 26, y - 14, x + 26, y + 10), fill=ink)              # body
        walk.ellipse((x - 10, y - 24, x + 12, y - 4), fill=ink)               # hump
        walk.line([(x + 22, y - 4), (x + 36, y - 26), (x + 46, y - 24)], fill=ink, width=7)   # neck and head
        for lx in (-18, -8, 10, 20):
            walk.line([(x + lx, y + 6), (x + lx + (3 if k % 2 else -3), y + 34)], fill=ink, width=4)
        walk.ellipse((x - 7, y - 44, x + 7, y - 30), fill=ink)                # rider's head
        walk.polygon([(x - 10, y - 32), (x + 10, y - 32), (x + 6, y - 14), (x - 6, y - 14)], fill=ink)
    px = cx + 250                                        # a pyramid on the horizon
    walk.polygon([(px - 90, 440), (px, 350), (px + 90, 440)], fill=(96, 40, 20, 255))
    walk.polygon([(px, 350), (px + 90, 440), (px + 30, 440)], fill=(70, 28, 14, 255))
    soft = Image.new("L", (w, h), 0)                     # fade the glow out well before the picture's edges
    ImageDraw.Draw(soft).ellipse((70, -40, w - 70, h + 20), fill=255)
    img.putalpha(ImageChops.multiply(img.getchannel("A"), soft.filter(ImageFilter.GaussianBlur(60))))
    gold_text(img, (cx, 560), "SANDBOUND", 210, stroke=10)
    tag = "~  SURVIVE  THE  ENDLESS  DESERT  ~"
    draw_text(ImageDraw.Draw(img), (cx, 700), tag, 46, (255, 232, 190), True, "mm", shadow=(40, 16, 6))
    return img


def journal_image(w, h, title):
    """A leather-bound expedition journal, open to a parchment page with a title ribbon and a compass rose."""
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    shadow = Image.new("L", (w, h), 0)
    ImageDraw.Draw(shadow).rounded_rectangle((26, 34, w - 14, h - 8), 40, fill=190)
    img.paste((0, 0, 0, 255), (0, 0), shadow.filter(ImageFilter.GaussianBlur(16)))
    leather = parchment(w - 40, h - 40, (104, 58, 30))
    lmask = Image.new("L", leather.size, 0)
    ImageDraw.Draw(lmask).rounded_rectangle((0, 0, leather.size[0] - 1, leather.size[1] - 1), 36, fill=255)
    img.paste(leather, (20, 20), lmask)
    draw = ImageDraw.Draw(img)
    for k in range(0, 2 * (w + h), 26):                  # stitching round the cover
        span_w, span_h = w - 80, h - 80
        d = k % (2 * (span_w + span_h))
        if d < span_w:
            x, y = 40 + d, 40
        elif d < span_w + span_h:
            x, y = 40 + span_w, 40 + d - span_w
        elif d < 2 * span_w + span_h:
            x, y = 40 + span_w - (d - span_w - span_h), 40 + span_h
        else:
            x, y = 40, 40 + span_h - (d - 2 * span_w - span_h)
        draw.ellipse((x - 3, y - 3, x + 3, y + 3), fill=(222, 186, 120))
    page = parchment(w - 120, h - 120)
    pmask = Image.new("L", page.size, 0)
    ImageDraw.Draw(pmask).rounded_rectangle((0, 0, page.size[0] - 1, page.size[1] - 1), 18, fill=255)
    img.paste(page, (60, 60), pmask)
    rib_y = 64                                           # a red ribbon banner across the top
    draw.polygon([(w // 2 - 330, rib_y), (w // 2 + 330, rib_y), (w // 2 + 300, rib_y + 50), (w // 2 + 330, rib_y + 100),
                  (w // 2 - 330, rib_y + 100), (w // 2 - 300, rib_y + 50)], fill=(150, 34, 22))
    draw.rectangle((w // 2 - 300, rib_y + 8, w // 2 + 300, rib_y + 92), outline=(220, 150, 80), width=3)
    draw_text(draw, (w // 2, rib_y + 52), title, 54, (255, 230, 180), True, "mm", shadow=(70, 10, 6))
    rx, ry, rr = w - 150, h - 150, 70                    # a compass rose in the corner
    for k in range(8):
        a = k / 8 * 2 * math.pi - math.pi / 2
        r = rr if k % 2 == 0 else rr * 0.55
        tip = (rx + math.cos(a) * r, ry + math.sin(a) * r)
        left = (rx + math.cos(a - 0.35) * r * 0.25, ry + math.sin(a - 0.35) * r * 0.25)
        right = (rx + math.cos(a + 0.35) * r * 0.25, ry + math.sin(a + 0.35) * r * 0.25)
        draw.polygon([tip, left, (rx, ry)], fill=(150, 100, 60, 150))
        draw.polygon([tip, right, (rx, ry)], fill=(110, 70, 40, 150))
    draw.ellipse((rx - 8, ry - 8, rx + 8, ry + 8), fill=(150, 34, 22, 200))
    draw_text(draw, (rx, ry - rr - 18), "N", 30, (110, 60, 30, 170), True, "mm")
    return img


def menu_backdrop_image(aspect):
    """Behind the menus (the game itself stays hidden until you play): a calm desert evening, painted - a deep
    blue sky warming to amber at the horizon, the first stars, and soft layers of dunes fading into the distance."""
    w, h = int(720 * aspect), 720
    rnd = random.Random(11)
    horizon = int(h * 0.6)
    top, middle, low = (24, 28, 58), (110, 70, 96), (244, 170, 100)

    def shade(t):
        c = mix(top, middle, t / 0.55) if t < 0.55 else mix(middle, low, (t - 0.55) / 0.45)
        return tuple(int(v) for v in c)

    img = Image.new("RGBA", (w, h), (0, 0, 0, 255))
    draw = ImageDraw.Draw(img)
    for y in range(h):
        draw.line([(0, y), (w, y)], fill=shade(min(1.0, y / horizon)) + (255,))
    for _ in range(170):                                   # the first stars, thinning out towards the glow
        x, y = rnd.uniform(0, w), rnd.uniform(0, horizon * 0.6) ** 1.0
        bright = (1 - y / (horizon * 0.6)) * rnd.uniform(0.3, 1.0)
        r = rnd.choice((0.8, 1.0, 1.0, 1.4))
        col = tuple(int(v) for v in mix(shade(y / horizon), (255, 246, 230), bright))
        draw.ellipse((x - r, y - r, x + r, y + r), fill=col + (255,))
    glow = Image.new("L", (w, h), 0)                       # warm light lingering along the horizon
    ImageDraw.Draw(glow).ellipse((-w * 0.2, horizon - h * 0.22, w * 1.2, horizon + h * 0.16), fill=120)
    img.paste((255, 196, 128, 255), (0, 0), glow.filter(ImageFilter.GaussianBlur(60)))
    layers = ((horizon - 8, 14, (176, 112, 104)), (horizon + 26, 22, (140, 78, 76)),
              (horizon + 86, 30, (98, 50, 48)), (horizon + 170, 38, (58, 28, 28)))
    for k, (base, amp, col) in enumerate(layers):           # dunes, far and hazy to near and dark
        phase, stretch = rnd.uniform(0, 6), rnd.uniform(160, 260) + k * 40
        pts = [(0, h)]
        for x in range(0, w + 1, 6):
            pts.append((x, base - amp * math.sin(x / stretch + phase) - amp * 0.4 * math.sin(x / (stretch * 0.37))))
        pts.append((w, h))
        layer = Image.new("RGBA", (w, h), (0, 0, 0, 0))
        ImageDraw.Draw(layer).polygon(pts, fill=col + (255,))
        if k == 0:
            layer = layer.filter(ImageFilter.GaussianBlur(2))        # the farthest ridge, soft in the haze
        img.alpha_composite(layer)
    return img


def cinema_image(aspect, tint=(30, 12, 4), strength=1.0):
    """Darkened edges and soft black bands top and bottom, for a film-like frame round the menus."""
    w, h = int(512 * aspect), 512
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    alpha = Image.new("L", (w, h), 0)
    ad = ImageDraw.Draw(alpha)
    for y in range(h):
        edge = min(y, h - 1 - y) / h
        band = max(0.0, 1 - edge / 0.16) ** 1.6
        ad.line([(0, y), (w, y)], fill=int(255 * band * 0.85 * strength))
    ring = Image.new("L", (w, h), 255)
    ImageDraw.Draw(ring).ellipse((-w * 0.1, -h * 0.15, w * 1.1, h * 1.15), fill=0)
    ring = ring.filter(ImageFilter.GaussianBlur(70)).point(lambda v: int(v * 0.8 * strength))
    alpha = ImageChops.lighter(alpha, ring)
    img.paste(tint + (255,), (0, 0), alpha)
    return img


DEATH_MEDALS_Y = 590        # page pixels: where the death page's medallions sit (their numbers are drawn over them)
DEATH_CAUSE_Y = 440         # ...and the line telling how you died


def death_page_image():
    """A torn, sand-scoured journal page: a skull, LOST TO THE SANDS, and five medallions for your record."""
    w, h = 1300, 900
    rnd = random.Random(7)
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    edge = []                                            # a torn outline all the way round
    for x in range(40, w - 40, 22):
        edge.append((x, 40 + rnd.uniform(-14, 14)))
    for y in range(40, h - 40, 22):
        edge.append((w - 40 + rnd.uniform(-14, 14), y))
    for x in range(w - 40, 40, -22):
        edge.append((x, h - 40 + rnd.uniform(-14, 14)))
    for y in range(h - 40, 40, -22):
        edge.append((40 + rnd.uniform(-14, 14), y))
    shadow = Image.new("L", (w, h), 0)
    ImageDraw.Draw(shadow).polygon([(x + 14, y + 20) for x, y in edge], fill=200)
    img.paste((0, 0, 0, 255), (0, 0), shadow.filter(ImageFilter.GaussianBlur(18)))
    paper = parchment(w, h, (226, 196, 150))
    mask = Image.new("L", (w, h), 0)
    ImageDraw.Draw(mask).polygon(edge, fill=255)
    burn = mask.filter(ImageFilter.GaussianBlur(26))     # scorched, darkened edges
    paper = Image.composite(paper, Image.new("RGB", (w, h), (70, 34, 16)), burn.point(lambda v: min(255, v * 2)))
    img.paste(paper, (0, 0), mask)
    draw = ImageDraw.Draw(img)
    sx, sy = w // 2, 130                                 # the skull
    bone, hole = (244, 234, 210), (60, 24, 12)
    for a, b in (((sx - 120, sy + 60), (sx + 120, sy - 40)), ((sx - 120, sy - 40), (sx + 120, sy + 60))):
        draw.line([a, b], fill=(120, 84, 50), width=26)  # crossed bones behind
        draw.line([a, b], fill=bone, width=18)
        for p in (a, b):
            draw.ellipse((p[0] - 16, p[1] - 16, p[0] + 16, p[1] + 16), fill=bone)
    draw.ellipse((sx - 62, sy - 70, sx + 62, sy + 40), fill=bone, outline=(120, 84, 50), width=4)
    draw.rounded_rectangle((sx - 36, sy + 20, sx + 36, sy + 64), 10, fill=bone, outline=(120, 84, 50), width=4)
    for ex in (-26, 26):
        draw.ellipse((sx + ex - 18, sy - 22, sx + ex + 18, sy + 12), fill=hole)
    draw.polygon([(sx, sy + 14), (sx - 9, sy + 30), (sx + 9, sy + 30)], fill=hole)
    for tx in (-18, -6, 6, 18):
        draw.line([(sx + tx, sy + 40), (sx + tx, sy + 62)], fill=(120, 84, 50), width=3)
    gold_text(img, (w // 2, 268), "LOST TO THE SANDS", 96, stroke=7, top=(255, 120, 90), bottom=(140, 16, 10))
    draw_text(draw, (w // 2, 345), "Here ends the journal of a desert wanderer...", 34, (100, 60, 30), False, "mm")
    draw.line([(260, 385), (w - 260, 385)], fill=(150, 110, 70), width=2)
    labels = ("DAYS", "SURVIVED", "KILLS", "BLOCKS", "FABRICS")
    for k, label in enumerate(labels):                   # medallions (the numbers are drawn over them)
        mx, my = 250 + k * 200, DEATH_MEDALS_Y
        draw.ellipse((mx - 74, my - 74, mx + 74, my + 74), fill=(120, 70, 30), outline=(70, 36, 14), width=6)
        draw.ellipse((mx - 62, my - 62, mx + 62, my + 62), fill=(236, 200, 120), outline=(190, 140, 70), width=4)
        draw_text(draw, (mx, my + 104), label, 30, (110, 50, 20), True, "mm")
    return img


def compass_image():
    w, h = 900, 70
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)
    draw.rounded_rectangle((0, 0, w - 1, h - 1), 30, fill=(40, 24, 14, 170), outline=(230, 190, 120, 230), width=3)
    for k in range(-8, 9):
        x = w / 2 + k * (w / 2 - 30) / 8
        draw.line([(x, h - 18), (x, h - 8)], fill=(230, 190, 120, 200), width=2)
    draw.polygon([(w / 2 - 10, 0), (w / 2 + 10, 0), (w / 2, 14)], fill=(255, 220, 140, 255))
    return img


def bar_image(w=600, h=60):
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    ImageDraw.Draw(img).rounded_rectangle((0, 0, w - 1, h - 1), h // 2, fill=(30, 18, 10, 190),
                                          outline=(230, 190, 120, 255), width=4)
    return img


class Textures:
    """Every texture in the game, painted with Pillow at start-up."""

    def __init__(self):
        self.sand = panda_texture(sand_image())
        self.stone = panda_texture(stone_image())
        self.brick = panda_texture(brick_image())
        self.rock = panda_texture(rock_image())
        self.planks = panda_texture(plank_image())
        self.glow = panda_texture(glow_image((255, 236, 180)), False)
        self.glow_blue = panda_texture(glow_image((140, 200, 255)), False)
        self.glow_red = panda_texture(glow_image((255, 90, 90)), False)
        self.sun = panda_texture(glow_image((255, 246, 220), 256, 1.6), False)
        self.puff = panda_texture(puff_image(), False)
        self.shadow = panda_texture(shadow_image(), False)
        self.fabric = ui_texture(fabric_icon())
        self.smoke = panda_texture(puff_image((200, 196, 190)), False)
        self.splats = [panda_texture(splat_image(seed)) for seed in range(4)]
        self.ui_glow = ui_texture(glow_image((255, 236, 180)))
        self.drop = ui_texture(drop_image())
        self.heart = ui_texture(heart_image())
        self.bar = ui_texture(bar_image())
        self.compass = ui_texture(compass_image())
        self.crosshair = ui_texture(crosshair_image())
        self.hitmarker = ui_texture(hitmarker_image())
        self.chest = ui_texture(chest_icon())
        self.cave = ui_texture(cave_icon())
        self.skull = ui_texture(skull_icon())
        self.slot = ui_texture(slot_image(False))
        self.slot_selected = ui_texture(slot_image(True))
        self.icons = {"blocks": ui_texture(block_icon()), "flask": ui_texture(flask_icon()),
                      "pistol": ui_texture(pistol_icon()), "rifle": ui_texture(rifle_icon()),
                      "bottle": ui_texture(bottle_icon()), "door": ui_texture(door_icon()),
                      "bed": ui_texture(bed_icon()), "knife": ui_texture(knife_icon()),
                      "cutlass": ui_texture(cutlass_icon()), "deagle": ui_texture(deagle_icon()),
                      "sniper": ui_texture(sniper_icon())}
        self.waypoints = [ui_texture(waypoint_icon(tint)) for tint in WAYPOINT_COLOURS]
        self.icons["revolver"] = self.icons["pistol"]
        self.icons["blade"] = self.icons["knife"]      # these slot icons follow your start-menu choices
        self.vignette_red = ui_texture(vignette_image((200, 20, 10)))
        self.vignette_heat = ui_texture(vignette_image((230, 120, 30)))
        self.sun_icon = ui_texture(sun_icon_image())
        self.moon = panda_texture(moon_image(), False)


# --------------------------------------------------------------------------
#  Sound effects, synthesised on the fly (no audio files needed)
# --------------------------------------------------------------------------
SFX_DIR = Path(tempfile.gettempdir()) / "sandbound_sfx"
RATE = 22050


def _write_wav(name, samples):
    SFX_DIR.mkdir(exist_ok=True)
    path = SFX_DIR / (name + ".wav")
    with wave.open(str(path), "wb") as wav:
        wav.setnchannels(1)
        wav.setsampwidth(2)
        wav.setframerate(RATE)
        wav.writeframes(b"".join(struct.pack("<h", int(max(-1.0, min(1.0, s)) * 32000)) for s in samples))
    return path


def tone(frequencies, duration, decay=4.0, volume=0.5):
    count = int(RATE * duration)
    return [volume * sum(math.sin(2 * math.pi * hz * k / RATE) for hz in frequencies) / len(frequencies) *
            math.exp(-decay * k / count) * min(1.0, k / 200) for k in range(count)]


def noise(rnd, duration, decay=6.0, volume=0.6, smooth=0.6):
    count = int(RATE * duration)
    out, level = [], 0.0
    for k in range(count):
        level = level * smooth + rnd.uniform(-1, 1) * (1 - smooth)
        out.append(level * volume * math.exp(-decay * k / count) * 3)
    return out


def thump(duration, hz_start, hz_end, volume=0.6, decay=6.0):
    count = int(RATE * duration)
    return [volume * math.sin(2 * math.pi * (hz_start + (hz_end - hz_start) * k / count) * k / RATE) *
            math.exp(-decay * k / count) for k in range(count)]


def layer(*tracks):
    length = max(len(track) for track in tracks)
    return [sum(track[k] for track in tracks if k < len(track)) for k in range(length)]


def echo(samples, delay, gain, repeats=2):
    out = samples + [0.0] * int(RATE * delay * repeats)
    for r in range(1, repeats + 1):
        offset = int(RATE * delay * r)
        strength = gain ** r
        for k, s in enumerate(samples):
            out[k + offset] += s * strength
    return out


def soft_clip(samples, drive=1.8):
    """Push the sound hard and round off the peaks - loud without harsh digital clipping."""
    return [math.tanh(s * drive) for s in samples]


def wind_loop(rnd, seconds=4, fade=2000):
    count = RATE * seconds
    wind, level = [], 0.0
    for k in range(count):
        level = level * 0.985 + rnd.uniform(-1, 1) * 0.015
        wind.append(level * 9 * (0.6 + 0.4 * math.sin(2 * math.pi * k / count * 3)))
    for k in range(fade):  # blend the ends together so the loop has no click
        blend = k / fade
        wind[k] = wind[k] * blend + wind[count - fade + k] * (1 - blend)
    return wind[:count - fade]


def murmur_loop(rnd, seconds=6, fade=3000):
    """A crowd talking under a stone roof: many voices, each a run of muffled syllables, blurred together."""
    count = RATE * seconds
    out = [0.0] * count
    for _ in range(9):                                   # nine people talking, near and far
        pitch = rnd.uniform(95, 230)
        loud = rnd.uniform(0.25, 0.6)
        k = rnd.randrange(RATE // 2)
        while k < count - RATE // 2:
            length = int(RATE * rnd.uniform(0.07, 0.2))  # one syllable
            hz0 = pitch * rnd.uniform(0.9, 1.15)
            hz1 = hz0 * rnd.uniform(0.85, 1.12)
            phase = 0.0
            for n in range(length):
                hz = hz0 + (hz1 - hz0) * n / length
                phase += 2 * math.pi * hz / RATE
                env = math.sin(math.pi * n / length)
                out[k + n] += loud * env * (math.sin(phase) + 0.45 * math.sin(2 * phase) + 0.25 * math.sin(3 * phase))
            k += length + int(RATE * (rnd.uniform(0.02, 0.09) if rnd.random() < 0.8 else rnd.uniform(0.3, 0.9)))
    low, smooth = 0.0, []
    for v in out:                                        # muffle it: the voices bounce round the hall
        low = low * 0.82 + v * 0.18
        smooth.append(low * 0.55 + rnd.uniform(-0.02, 0.02))
    for k in range(fade):                                # blend the ends so the loop has no seam
        blend = k / fade
        smooth[k] = smooth[k] * blend + smooth[count - fade + k] * (1 - blend)
    return smooth[:count - fade]


def coin_clink(rnd):
    """A few coins dropped on a wooden counter."""
    out = [0.0] * int(RATE * 0.5)
    for c in range(rnd.randint(3, 5)):
        start = int(RATE * (0.02 + c * rnd.uniform(0.05, 0.09)))
        hz = rnd.uniform(2400, 4200)
        for n in range(int(RATE * 0.18)):
            if start + n >= len(out):
                break
            t = n / RATE
            out[start + n] += 0.35 * math.exp(-t * 30) * (math.sin(2 * math.pi * hz * t)
                                                          + 0.5 * math.sin(2 * math.pi * hz * 1.51 * t))
    return out


def screech(rnd, duration=0.45):
    count = int(RATE * duration)
    out, phase = [], 0.0
    for k in range(count):
        hz = 950 - 600 * k / count + 60 * math.sin(k / 300)
        phase += 2 * math.pi * hz / RATE
        out.append(0.5 * math.sin(phase) * math.exp(-3 * k / count) + rnd.uniform(-0.15, 0.15))
    return out


def sweep(hz0, hz1, duration, volume=0.5, harmonics=(1.0,), vibrato=0.0, vib_rate=5.0, attack=0.02, decay=3.0):
    """A pitched voice gliding from hz0 to hz1, with optional overtones (weights) and vibrato."""
    count = int(RATE * duration)
    out, phase = [], 0.0
    norm = sum(harmonics)
    for k in range(count):
        t = k / count
        hz = hz0 + (hz1 - hz0) * t
        hz *= 1 + vibrato * math.sin(2 * math.pi * vib_rate * k / RATE)
        phase += 2 * math.pi * hz / RATE
        v = sum(w * math.sin(phase * (n + 1)) for n, w in enumerate(harmonics)) / norm
        envelope = min(1.0, t / attack) * math.exp(-decay * t)
        out.append(v * volume * envelope)
    return out


def twang(rnd, hz=180.0, duration=0.55, volume=0.6):
    """A plucked bowstring (Karplus-Strong string synthesis)."""
    n = max(2, int(RATE / hz))
    buf = [rnd.uniform(-1, 1) for _ in range(n)]
    out = []
    for k in range(int(RATE * duration)):
        v = buf[k % n]
        buf[k % n] = 0.994 * 0.5 * (v + buf[(k + 1) % n])
        out.append(v * volume)
    return out


def crackle(rnd, duration=0.8, pops=26):
    """Fire: a low roar with sharp little pops."""
    count = int(RATE * duration)
    out = [v * 0.5 for v in noise(rnd, duration, 0.5, 0.25, 0.9)]
    for _ in range(pops):
        start, size = rnd.randrange(count - 300), rnd.uniform(0.3, 0.9)
        for k in range(250):
            out[start + k] += rnd.uniform(-1, 1) * size * math.exp(-k / 40)
    return out


def sand_step(rnd, duration=0.2):
    """A footstep in soft sand: a muffled 'shff' with hundreds of tiny grains crunching under it."""
    count = int(RATE * duration)
    attack = int(count * 0.18)
    out, level, low = [], 0.0, 0.0
    for k in range(count):
        envelope = (k / attack) if k < attack else math.exp(-4.5 * (k - attack) / (count - attack))
        level = level * 0.82 + rnd.uniform(-1, 1) * 0.18             # soft hiss of shifting sand
        low = low * 0.96 + rnd.uniform(-1, 1) * 0.04                  # the dull weight of the foot
        out.append((level * 0.55 + low * 1.6) * envelope)
    for _ in range(rnd.randint(110, 160)):                           # the grains: tiny, bright, random clicks
        start = int(count * min(0.97, abs(rnd.gauss(0.35, 0.18))))
        size = rnd.uniform(0.04, 0.16)
        for j in range(min(24, count - start)):
            out[start + j] += rnd.uniform(-1, 1) * size * math.exp(-j / 5)
    peak = max(abs(v) for v in out) or 1.0
    return [v / peak * 0.5 for v in out]


def make_sounds():
    rnd = random.Random(5)
    sounds = {"chime": tone([880, 1320, 1760], 0.7, 5),
              "hit": soft_clip(layer(noise(rnd, 0.16, 12, 0.9, 0.82), thump(0.16, 95, 50, 0.8, 9)), 1.4),
              "sting": layer(noise(rnd, 0.25, 8, 0.6, 0.7), thump(0.25, 110, 60))}
    crack = noise(rnd, 0.05, 30, 1.8, 0.05)
    sounds["pistol"] = soft_clip(echo(layer(crack, noise(rnd, 0.55, 7, 1.4, 0.35),
                                            thump(0.55, 170, 40, 1.4, 6)), 0.16, 0.35), 2.2)
    sounds["rifle"] = soft_clip(echo(layer(crack, noise(rnd, 1.0, 4.5, 1.6, 0.45),
                                           thump(1.0, 120, 28, 1.6, 4)), 0.26, 0.4, 3), 2.4)
    sounds["click"] = noise(rnd, 0.03, 20, 0.6, 0.1)
    reload_sound = []
    for gap in (0.12, 0.1, 0.25):
        reload_sound += noise(rnd, 0.04, 18, 0.7, 0.1) + [0.0] * int(RATE * gap)
    sounds["reload"] = reload_sound + tone([1200, 1800], 0.08, 10, 0.4)
    drink = []
    for _ in range(6):
        hz = rnd.uniform(300, 700)
        drink += tone([hz, hz * 1.5], 0.07, 6, 0.35)
    sounds["drink"] = drink
    sounds["gulp"] = layer(drink, tone([523, 784, 1046], 0.6, 4, 0.3))
    sounds["place"] = layer(thump(0.14, 190, 90, 0.9, 10), noise(rnd, 0.1, 20, 0.4, 0.5))
    sounds["break"] = soft_clip(layer(noise(rnd, 0.4, 7, 0.9, 0.6), thump(0.3, 120, 60, 0.6, 8)))
    sounds["death"] = soft_clip(layer(screech(rnd), noise(rnd, 0.3, 9, 0.6, 0.8)), 1.3)
    sounds["screech"] = soft_clip(echo(screech(rnd), 0.2, 0.4), 1.8)
    sounds["engine"] = soft_clip(layer(tone([62, 124, 186, 248, 310], 0.9, 1.2, 0.6),
                                       noise(rnd, 0.9, 1.5, 0.35, 0.7)), 2.0)
    sounds["rumble"] = soft_clip(layer(thump(1.2, 55, 30, 1.0, 1.5), noise(rnd, 1.2, 1.2, 0.6, 0.93)), 1.6)
    sounds["roar"] = soft_clip(echo(layer(thump(0.8, 90, 40, 1.0, 2), noise(rnd, 0.8, 2.5, 0.9, 0.85)),
                                    0.18, 0.4), 2.0)
    sounds["hurt"] = layer(thump(0.22, 210, 120, 0.8, 7), noise(rnd, 0.12, 14, 0.4, 0.5))
    sounds["wind"] = wind_loop(rnd)
    sounds["murmur"] = murmur_loop(rnd)
    sounds["coins"] = coin_clink(rnd)
    sounds["creak"] = creak(rnd)
    sounds["grunt"] = soft_clip(layer(tone([130, 260, 390, 520], 0.5, 5, 0.7), noise(rnd, 0.3, 10, 0.3, 0.7)), 1.5)
    count = int(RATE * 0.25)
    sounds["slash"] = [v * math.sin(math.pi * k / count) for k, v in enumerate(noise(rnd, 0.25, 0, 0.7, 0.75))]
    # ---- you: feet, gear and body
    for k in range(4):                           # a few different steps so walking never sounds looped
        sounds["step%d" % k] = sand_step(rnd, rnd.uniform(0.17, 0.23))
    sounds["jump"] = noise(rnd, 0.14, 5, 0.22, 0.85)
    sounds["land"] = soft_clip(layer(thump(0.2, 85, 40, 0.9, 8), noise(rnd, 0.16, 12, 0.5, 0.6)), 1.3)
    sounds["swap"] = (noise(rnd, 0.03, 20, 0.5, 0.1) + [0.0] * int(RATE * 0.04) +
                      tone([900, 1350], 0.07, 14, 0.22))
    count = int(RATE * 0.3)
    sounds["rustle"] = [v * (0.6 + 0.4 * math.sin(k / 180)) * math.sin(math.pi * k / count)
                        for k, v in enumerate(noise(rnd, 0.3, 0, 0.35, 0.8))]
    sounds["heartbeat"] = (thump(0.13, 62, 40, 1.0, 7) + [0.0] * int(RATE * 0.11) + thump(0.11, 56, 38, 0.75, 7))
    notes = [[0.0] * int(RATE * 0.32 * i) + tone([hz, hz * 1.5], 0.6, 4, 0.35)      # a falling, sad phrase
             for i, hz in enumerate((392, 330, 262, 196))]
    sounds["gameover"] = echo(layer(*notes, thump(1.8, 70, 45, 0.5, 1.5)), 0.25, 0.3)
    sounds["fire"] = crackle(rnd)
    sounds["kickstand"] = layer(thump(0.1, 300, 160, 0.4, 12), noise(rnd, 0.06, 20, 0.4, 0.2))
    # ---- weapons and projectiles
    sounds["bow"] = layer(twang(rnd), noise(rnd, 0.08, 20, 0.5, 0.4))
    sounds["arrow_hit"] = layer(thump(0.09, 230, 120, 0.6, 14), noise(rnd, 0.06, 25, 0.5, 0.3),
                                sweep(330, 300, 0.3, 0.15, vibrato=0.08, vib_rate=28, decay=8))
    count = int(RATE * 0.32)
    sounds["whizz"] = [v * math.sin(math.pi * k / count) for k, v in
                       enumerate(layer(sweep(2600, 900, 0.32, 0.35, attack=0.01, decay=0),
                                       noise(rnd, 0.32, 0, 0.3, 0.3)))]
    sounds["ricochet"] = layer(sweep(3200, 1300, 0.28, 0.3, attack=0.005, decay=5), noise(rnd, 0.05, 25, 0.4, 0.2))
    # ---- creatures noticing you
    count = int(RATE * 0.5)
    sounds["hiss"] = [v * (0.65 + 0.35 * math.sin(2 * math.pi * 32 * k / RATE)) * math.sin(math.pi * k / count)
                      for k, v in enumerate(noise(rnd, 0.5, 0, 0.6, 0.0))]
    sounds["moan"] = soft_clip(layer(sweep(118, 82, 1.3, 0.7, (1.0, 0.6, 0.35, 0.2), 0.04, 4.5, 0.25, 1.5),
                                     noise(rnd, 1.3, 2, 0.12, 0.92)), 1.6)
    sounds["shout"] = soft_clip(layer(sweep(190, 150, 0.45, 0.8, (0.4, 0.6, 1.0, 0.9, 0.5, 0.3), 0.02, 7, 0.04, 2.5),
                                      noise(rnd, 0.45, 4, 0.12, 0.6)), 2.0)
    sounds["flap"] = [0.0] * 10
    for _ in range(3):
        sounds["flap"] += noise(rnd, 0.12, 8, 0.6, 0.93) + [0.0] * int(RATE * 0.08)
    sounds["horn"] = soft_clip(echo(layer(sweep(73, 70, 1.8, 0.6, (1.0, 0.8, 0.6, 0.4, 0.2), 0.01, 3, 0.2, 1.2),
                                          sweep(77.5, 74, 1.8, 0.5, (1.0, 0.7, 0.5, 0.3), 0.01, 3.3, 0.25, 1.2)),
                                    0.3, 0.35), 2.2)
    # ---- the desert around you
    chirps = []
    for _ in range(5):
        chirps += sweep(rnd.uniform(2100, 2500), rnd.uniform(3000, 3600), 0.09, 0.25, attack=0.1, decay=4)
        chirps += [0.0] * int(RATE * rnd.uniform(0.05, 0.18))
    sounds["dawn"] = echo(chirps, 0.12, 0.25)
    sounds["howl"] = echo(sweep(520, 640, 1.6, 0.4, (1.0, 0.25), 0.05, 6, 0.3, 1.2), 0.35, 0.35, 3)
    # ---- the rescue: a flare whooshing up and bursting, and the helicopter's chopping blades (a seamless loop)
    sounds["flare"] = soft_clip(layer(sweep(260, 1700, 1.0, 0.35, (1.0, 0.4), attack=0.02, decay=1.5),
                                      noise(rnd, 1.0, 2.5, 0.5, 0.55),
                                      [0.0] * int(RATE * 1.1) + thump(0.5, 140, 50, 1.0, 5),
                                      [0.0] * int(RATE * 1.1) + noise(rnd, 0.6, 6, 0.8, 0.5)), 1.6)
    count, passes = int(RATE * 2.0), 18                # 9 blade passes a second, a whole number in the loop
    hiss = noise(rnd, 2.0, 0, 0.7, 0.88)
    rotor = []
    for k in range(count):
        beat = (k * passes / count) % 1.0
        punch = math.exp(-beat * 7)
        rotor.append(hiss[k] * (0.25 + 0.75 * punch) + 0.55 * punch * math.sin(2 * math.pi * 68 * beat / 9))
    sounds["rotor"] = soft_clip(rotor, 1.5)
    return {name: _write_wav(name, samples) for name, samples in sounds.items()}


SFX_VERSION = 3           # bump after changing make_sounds, so the cached sound files are made again


def cached_sounds():
    """The sound effects, synthesised once and then loaded from disk on every later launch (saves seconds)."""
    manifest = SFX_DIR / ("sounds_v%d.txt" % SFX_VERSION)
    try:
        names = manifest.read_text(encoding="utf-8").split()
        paths = {name: SFX_DIR / (name + ".wav") for name in names}
        if names and all(path.exists() for path in paths.values()):
            return paths
    except OSError:
        pass
    sounds = make_sounds()
    try:
        manifest.write_text("\n".join(sounds), encoding="utf-8")
    except OSError:
        pass
    return sounds


def creak(rnd, duration=0.55):
    """A wooden door creaking on its hinges."""
    count = int(RATE * duration)
    out, phase = [], 0.0
    for k in range(count):
        hz = 180 + 140 * math.sin(k / count * math.pi * 3) + rnd.uniform(-20, 20)
        phase += 2 * math.pi * hz / RATE
        rasp = 1.0 if math.sin(phase * 0.5) > 0 else -0.6
        out.append(0.35 * rasp * math.sin(phase) * math.sin(math.pi * k / count))
    return out


class Sfx:
    COPIES = {"pistol": 3, "rifle": 2, "hit": 3, "death": 2, "place": 2, "break": 2, "step0": 2, "step1": 2,
              "step2": 2, "step3": 2, "bow": 3,
              "arrow_hit": 3, "whizz": 2, "shout": 2, "hiss": 2, "ricochet": 2, "swap": 2, "coins": 2}
    LOOPS = ("wind", "murmur", "rotor")    # these play on and on, louder or softer

    def __init__(self):
        self.clips = {}
        self.turn = {}
        self.looping = set()
        self.effects = 1.0                 # the sound settings: effects and ambience (wind, crowds) volume
        self.ambient = 1.0
        try:
            for name, path in cached_sounds().items():
                self.clips[name] = [Audio(path, autoplay=False, loop=(name in self.LOOPS))
                                    for _ in range(self.COPIES.get(name, 1))]
                self.turn[name] = 0
        except (OSError, RuntimeError, AttributeError) as err:     # sound is a bonus - never crash for it
            print("Sound disabled:", err)

    def play(self, name, volume=0.7):
        clips = self.clips.get(name)
        if clips and self.effects > 0:   # several copies let rapid shots overlap instead of cutting each other off
            self.turn[name] = (self.turn[name] + 1) % len(clips)
            clip = clips[self.turn[name]]
            clip.volume = volume * self.effects
            clip.play()

    def wind(self, volume):
        self.loop("wind", volume)

    def loop(self, name, volume):
        """Keep a looping sound going at this volume (stopped when it is nearly silent)."""
        clips = self.clips.get(name)
        if not clips:
            return
        volume *= self.ambient
        clip = clips[0]
        if volume > 0.02 and name not in self.looping:
            clip.play()
            self.looping.add(name)
        elif volume <= 0.02 and name in self.looping:
            clip.stop()
            self.looping.discard(name)
        clip.volume = volume


def panda_path(path):
    """Panda3D wants "/c/Users/..." instead of "C:/Users/..."."""
    text = Path(path).resolve().as_posix()
    if len(text) > 1 and text[1] == ":":
        text = "/" + text[0].lower() + text[2:]
    return text


# --------------------------------------------------------------------------
#  The game's own music: desert tunes on a synthesised oud (the Arabian lute), with a darbuka drum and a drone.
#  Every note is composed by the code below from Arabic maqam scales - rendered once, then cached.
# --------------------------------------------------------------------------
MUSIC_VERSION = 4        # bump to re-render the cached songs after changing the composer
MAQAMS = {"hijaz": (0, 1, 4, 5, 7, 8, 10),        # the classic "desert" scale with its wide 1-4 step
          "kurd": (0, 1, 3, 5, 7, 8, 10),
          "nahawand": (0, 2, 3, 5, 7, 8, 11)}
DESERT_SONGS = (
    dict(title="Dunes at Dawn", maqam="hijaz", tonic=146.83, bpm=92, seed=11),
    dict(title="Caravan of Stars", maqam="nahawand", tonic=164.81, bpm=104, seed=23),
    dict(title="The Dry Well", maqam="kurd", tonic=138.59, bpm=80, seed=37),
    dict(title="Mirage", maqam="hijaz", tonic=130.81, bpm=112, seed=58),
)
RHYTHMS = [(1, 0, 1, 1, 0, 1, 1, 1), (1, 1, 0, 1, 1, 0, 1, 0), (1, 0, 0, 1, 1, 1, 1, 0),
           (1, 1, 1, 1, 0, 0, 1, 0), (1, 0, 1, 0, 1, 1, 0, 1)]     # which eighth notes of a bar get a note
MAQSUM = [("doum", 0), ("tek", 1), ("tek", 3), ("doum", 4), ("tek", 6), ("ka", 5), ("ka", 7)]    # darbuka, eighths


def oud_pluck(rnd, hz, duration, volume):
    """One oud note: a plectrum-plucked string (Karplus-Strong), warm and quickly fading."""
    count = int(RATE * duration)
    n = max(2, int(RATE / hz))
    buf = [rnd.uniform(-1, 1) for _ in range(n)]
    for i in range(1, n):                                   # a soft pick: round off the brightest noise
        buf[i] = 0.55 * buf[i] + 0.45 * buf[i - 1]
    damp = 0.4985 if hz < 220 else 0.497
    out = [0.0] * count
    i = 0
    for k in range(count):
        v = buf[i]
        j = i + 1 if i + 1 < n else 0
        buf[i] = damp * (v + buf[j])
        out[k] = v * volume
        i = j
    tail = min(count, 300)                                  # end without a click when the note is cut short
    for k in range(tail):
        out[count - tail + k] *= 1 - k / tail
    return out


def compose_song(song):
    """Write one original desert tune: a free oud intro (taqsim), two themes over a darbuka groove, an outro."""
    rnd = random.Random(song["seed"])
    scale = MAQAMS[song["maqam"]]
    tonic = song["tonic"]
    eighth = 60.0 / song["bpm"] / 2
    bar = eighth * 8

    def pitch(degree):                                       # scale degree (0 = tonic, 7 = octave up...)
        octave, step = divmod(degree, len(scale))
        return tonic * 2 ** (octave + scale[step] / 12)

    plan = [("taqsim", 4), ("A", 8), ("B", 8), ("A", 8), ("taqsim", 4)]
    total = int(RATE * (bar * sum(n for _, n in plan) + 4))
    track = [0.0] * total

    def put(samples, at, gain=1.0):
        start = int(at * RATE)
        for k, s in enumerate(samples[:max(0, total - start)]):
            track[start + k] += s * gain

    def note(degree, at, length, volume=0.5):
        hz = pitch(degree)
        if length >= eighth * 2 and rnd.random() < 0.35:     # tremolo (rish-sha): fast repeated picking
            t = 0.0
            while t < length - eighth * 0.25:
                put(oud_pluck(rnd, hz, eighth * 0.6, volume * (0.9 if t == 0 else 0.55)), at + t)
                t += eighth / 2
            return
        if rnd.random() < 0.18:                              # a quick grace note from just below
            put(oud_pluck(rnd, pitch(degree - 1), 0.08, volume * 0.5), at - 0.05)
        put(oud_pluck(rnd, hz, min(length * 1.6, 1.1), volume), at)

    def motif(start_degree):
        """Two bars of melody: a rhythm and a mostly step-wise walk through the maqam."""
        cells, degree = [], start_degree
        for _ in range(2):
            pattern = rnd.choice(RHYTHMS)
            for slot, on in enumerate(pattern):
                if on:
                    cells.append((slot, degree))
                    degree += rnd.choice((-1, -1, 1, 1, 1, 2, -2, 0))
                    degree = max(-2, min(10, degree))
            cells.append(None)                               # bar line
        return cells

    def play_motif(cells, at, lift=0, answer=False):
        bar_index = 0
        notes = []
        for cell in cells:
            if cell is None:
                bar_index += 1
                continue
            slot, degree = cell
            notes.append((at + (bar_index * 8 + slot) * eighth, degree + lift))
        if answer and notes:                                 # the answer comes home to the tonic
            notes[-1] = (notes[-1][0], 7 if notes[-1][1] > 3 else 0)
        for k, (t, degree) in enumerate(notes):
            nxt = notes[k + 1][0] if k + 1 < len(notes) else at + bar * 2
            note(degree, t, nxt - t, 0.45 + 0.1 * rnd.random())

    doum = layer(thump(0.32, 120, 58, 0.9, 7.0), [v * 0.3 for v in noise(rnd, 0.05, 30, 0.5, 0.3)])
    tek = [v * 0.55 for v in noise(rnd, 0.07, 18, 0.6, 0.05)]
    ka = [v * 0.3 for v in noise(rnd, 0.05, 22, 0.6, 0.1)]
    drums = {"doum": doum, "tek": tek, "ka": ka}
    theme_a, theme_b = motif(rnd.choice((0, 2, 4))), motif(rnd.choice((4, 5, 7)))
    section_start = 1.0
    for section, bars in plan:
        if section == "taqsim":                              # free, slow phrases over a drone
            drone_len = bar * bars
            put(sweep(tonic / 2, tonic / 2, drone_len, 0.16, (1.0, 0.5, 0.3), 0.002, 0.3, 0.25, 0.4), section_start)
            put(sweep(tonic * 0.75, tonic * 0.75, drone_len, 0.07, (1.0, 0.4), 0.002, 0.2, 0.3, 0.5), section_start)
            when, walk = section_start + eighth * 2, rnd.choice((4, 7))
            while when < section_start + drone_len - bar * 0.6:
                span = eighth * rnd.choice((1, 1, 2, 3, 4))
                note(walk, when, span, 0.42)
                walk = max(0, min(9, walk + rnd.choice((-1, -1, -2, 1, 2))))
                when += span + eighth * rnd.choice((0, 0, 1))
            note(0, section_start + drone_len - bar * 0.5, bar * 0.5, 0.5)          # rest on the tonic
        else:
            theme = theme_a if section == "A" else theme_b
            for pair in range(0, bars, 2):
                reply = pair % 4 == 2
                play_motif(theme, section_start + pair * bar, rnd.choice((0, 0, 0, 1, -1)) if reply else 0, reply)
                for beat in range(2):
                    downbeat = section_start + (pair + beat) * bar
                    for hit, eighth_no in MAQSUM:                        # darbuka: maqsum rhythm
                        if hit != "ka" or rnd.random() >= 0.4:
                            put(drums[hit], downbeat + eighth_no * eighth, 0.8)
                    put(oud_pluck(rnd, tonic / 2, bar * 0.45, 0.4), downbeat)       # low oud bass
                    put(oud_pluck(rnd, tonic * 0.75, bar * 0.3, 0.25), downbeat + eighth * 4)
        section_start += bar * bars
    delay = int(RATE * eighth * 3)                           # a warm echo, like a stone courtyard
    for idx in range(delay, total):
        track[idx] += track[idx - delay] * 0.28
    peak = max(abs(v) for v in track) or 1.0
    fade_in, fade_out = int(RATE * 0.8), int(RATE * 3.5)
    for idx in range(fade_in):
        track[idx] *= idx / fade_in
    for idx in range(fade_out):
        track[total - 1 - idx] *= idx / fade_out
    return [math.tanh(v / peak * 1.7) * 0.9 for v in track]


ROCK_SONGS = (       # fast desert rock for adrenaline rushes, motorcycle rides and boss fights
    dict(title="Dust Devil", maqam="hijaz", tonic=82.41, bpm=172, seed=101, style="gallop"),
    dict(title="Scorpion Run", maqam="kurd", tonic=110.0, bpm=184, seed=202, style="gallop"),
    dict(title="Burning Horizon", maqam="nahawand", tonic=98.0, bpm=160, seed=303, style="straight"),
    dict(title="Iron Camel", maqam="hijaz", tonic=73.42, bpm=138, seed=404, style="stomp"),
    dict(title="Outlaw Engine", maqam="kurd", tonic=87.31, bpm=196, seed=505, style="punk"),
    dict(title="Glass Dunes", maqam="nahawand", tonic=92.5, bpm=176, seed=606, style="straight"),
    dict(title="Sun Breaker", maqam="hijaz", tonic=103.83, bpm=150, seed=707, style="stomp"),
)
RIFFS = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 5, 4, 1), (0, 1, 5, 4)]     # power-chord roots per bar (scale degrees)
KICK_SNARE = (("k", 0), ("s", 4), ("k", 6), ("k", 8), ("s", 12), ("k", 14))     # sixteenths of a bar


def guitar_pluck(rnd, hz, duration, volume, bright=0.2, damp=0.4995):
    """A steel electric-guitar string (Karplus-Strong): brighter and longer ringing than the oud."""
    count = int(RATE * duration)
    n = max(2, int(RATE / hz))
    buf = [rnd.uniform(-1, 1) for _ in range(n)]
    for i in range(1, n):
        buf[i] = (1 - bright) * buf[i] + bright * buf[i - 1]
    out = [0.0] * count
    i = 0
    for k in range(count):
        v = buf[i]
        j = i + 1 if i + 1 < n else 0
        buf[i] = damp * (v + buf[j])
        out[k] = v * volume
        i = j
    return out


def distort(samples, drive, volume, darken=0.0):
    """An overdriven amp: hard gain into soft clipping, optionally darkened (palm mutes)."""
    out, low = [], 0.0
    for s in samples:
        v = math.tanh(s * drive)
        if darken:
            low += (v - low) * (1 - darken)
            v = low
        out.append(v * volume)
    tail = min(len(out), 200)
    for k in range(tail):
        out[len(out) - tail + k] *= 1 - k / tail
    return out


def compose_rock_song(song):
    """Write one original fast desert-rock tune: galloping palm-muted power chords, a shredding lead over
    the maqam, bass and a driving drum kit."""
    rnd = random.Random(song["seed"])
    scale = MAQAMS[song["maqam"]]
    tonic = song["tonic"]
    six = 60.0 / song["bpm"] / 4                             # one sixteenth note
    bar = six * 16

    def pitch(degree):
        octave, step = divmod(degree, len(scale))
        return tonic * 2 ** (octave + scale[step] / 12)

    plan = [("intro", 2), ("verse", 8), ("solo", 8), ("verse", 4), ("solo", 4), ("end", 1)]
    total = int(RATE * (bar * sum(n for _, n in plan) + 3))
    track = [0.0] * total

    def put(samples, at, gain=1.0):
        start = int(at * RATE)
        for k, s in enumerate(samples[:max(0, total - start)]):
            track[start + k] += s * gain

    chord_cache = {}

    def power_chord(root_degree, length, muted):
        """Root + fifth + octave through the amp; palm-muted chugs are short and dark."""
        key = (root_degree, round(length, 3), muted, rnd.randrange(3))      # a few takes of each, reused
        if key not in chord_cache:
            hz = pitch(root_degree)
            strings = [guitar_pluck(rnd, f, length, 0.33, 0.15) for f in (hz, hz * 1.4983, hz * 2)]
            raw = [low + fifth + high for low, fifth, high in zip(*strings)]
            chord_cache[key] = distort(raw, 7.0, 0.42 if muted else 0.5, 0.82 if muted else 0.25)
        return chord_cache[key]

    kick = thump(0.2, 160, 45, 1.0, 9.0)
    snare = layer([v * 0.8 for v in noise(rnd, 0.16, 9, 0.7, 0.15)], tone([190, 330], 0.1, 14, 0.4))
    hat = [v * 0.22 for v in noise(rnd, 0.04, 26, 0.6, 0.0)]
    crash = [v * 0.35 for v in noise(rnd, 1.2, 4, 0.6, 0.0)]

    style = song.get("style", "gallop")

    def drums(at, fill=False):
        if style == "stomp":                                 # half time: a huge snare on beat 3
            hits = (("k", 0), ("k", 3), ("k", 6), ("s", 8), ("k", 11))
        elif style == "punk":                                # kick-snare-kick-snare, flat out
            hits = (("k", 0), ("s", 2), ("k", 4), ("s", 6), ("k", 8), ("s", 10), ("k", 12), ("s", 14))
        else:
            hits = KICK_SNARE
        for hit, sixteenth in hits:
            put(kick if hit == "k" else snare, at + sixteenth * six, 1.1 if style == "stomp" and hit == "s" else 0.9)
        for sixteenth in range(0, 16, 1 if style == "straight" else 2):     # straight songs ride sixteenth hats
            put(hat, at + sixteenth * six, 1.2 if sixteenth % 4 == 0 else 0.8 if sixteenth % 2 == 0 else 0.5)
        if fill:                                             # a snare roll into the next part
            for sixteenth in range(12, 16):
                put(snare, at + sixteenth * six, 0.5 + 0.12 * (sixteenth - 12))

    def rhythm(at, root):
        """The riff for one bar, in the song's style, with bass doubling the root."""
        if style == "gallop":                                # an eighth and two sixteenths, then an open chord
            for beat in range(3):
                put(power_chord(root, six * 1.8, True), at + beat * 4 * six)
                put(power_chord(root, six * 0.9, True), at + (beat * 4 + 2) * six)
                put(power_chord(root, six * 0.9, True), at + (beat * 4 + 3) * six)
            put(power_chord(root, six * 4.5, False), at + 12 * six)
        elif style == "straight":                            # driving muted eighths, accents ring open
            for eighth_no in range(8):
                accent = eighth_no in (0, 3, 6)
                put(power_chord(root, six * (2.6 if accent else 1.8), not accent), at + eighth_no * 2 * six)
        elif style == "punk":                                # open chords hammered on every eighth
            for eighth_no in range(8):
                put(power_chord(root, six * 1.9, False), at + eighth_no * 2 * six, 0.8)
        else:                                                # stomp: big ringing chords with muted pickups
            put(power_chord(root, six * 6, False), at)
            put(power_chord(root, six * 0.9, True), at + 6 * six)
            put(power_chord(root, six * 0.9, True), at + 7 * six)
            put(power_chord(root, six * 6, False), at + 8 * six)
            put(power_chord(root + 1, six * 1.8, True), at + 14 * six)
        for eighth_no in range(8):                           # bass doubles the root in eighths
            put(guitar_pluck(rnd, pitch(root) / 2, six * 1.8, 0.45, 0.6, 0.498), at + eighth_no * 2 * six)

    def lead(at, bars):
        """Fast runs up and down the maqam, ending each phrase on a long, wailing note."""
        degree = rnd.choice((7, 9, 11))
        when, end = at, at + bars * bar
        while when < end - six:
            if rnd.random() < 0.12 or when + bar * 0.5 > end:       # a held note with vibrato
                length = six * rnd.choice((4, 6, 8))
                hz = pitch(degree)
                held = sweep(hz, hz * 1.003, length, 0.5, (1.0, 0.6, 0.45, 0.3), 0.012, 6.5, 0.02, 1.2)
                put(distort(held, 3.5, 0.32), when)
                when += length
            else:                                            # a burst of sixteenths
                direction = rnd.choice((-1, 1))
                for _ in range(rnd.choice((4, 6, 8))):
                    if when >= end - six:
                        break
                    put(distort(guitar_pluck(rnd, pitch(degree), six * 1.6, 0.6, 0.05, 0.4985), 5.0, 0.3), when)
                    degree += direction * rnd.choice((1, 1, 1, 2))
                    if not 5 <= degree <= 16:
                        direction = -direction
                        degree = max(5, min(16, degree))
                    when += six
            degree = max(5, min(16, degree + rnd.choice((-2, -1, 1, 2))))

    riff = rnd.choice(RIFFS)
    riff_b = rnd.choice([r for r in RIFFS if r != riff])
    clock = 0.5
    for section, section_bars in plan:
        for b in range(section_bars):
            bar_start = clock + b * bar
            if section == "end":
                put(power_chord(0, bar * 1.5, False), bar_start, 1.2)
                put(crash, bar_start)
                put(kick, bar_start)
                continue
            if b == 0 and section != "intro":
                put(crash, bar_start)
            roots = riff if section != "solo" else riff_b
            rhythm(bar_start, roots[b % 4])
            if section != "intro" or b == section_bars - 1:
                drums(bar_start, fill=(b == section_bars - 1))
            else:
                for count_in in range(0, 16, 4):             # the intro counts in on the hi-hat
                    put(hat, bar_start + count_in * six, 1.3)
        if section == "solo":
            lead(clock, section_bars)
        elif section == "verse":                             # short licks answering the riff
            for b in range(1, section_bars, 2):
                lead(clock + b * bar + bar * 0.5, 0.5)
        clock += section_bars * bar
    peak = max(abs(v) for v in track) or 1.0
    fade = int(RATE * 0.05)
    for idx in range(fade):
        track[idx] *= idx / fade
    return [math.tanh(v / peak * 1.5) * 0.92 for v in track]


BADLANDS_SONGS = (   # slow, lonesome red-rock tunes for the badlands: echoing guitar, a whistle, hoofbeats
    dict(title="Red Mesa Sundown", scale=(0, 2, 3, 5, 7, 8, 10), tonic=110.0, bpm=76, seed=901, hooves=False,
         chords=(0, 5, 3, 4)),
    dict(title="Hoodoo Trail", scale=(0, 2, 3, 5, 7, 9, 10), tonic=98.0, bpm=92, seed=902, hooves=True,
         chords=(0, 3, 6, 4)),
    dict(title="Ghost Town Wind", scale=(0, 1, 4, 5, 7, 8, 10), tonic=103.83, bpm=68, seed=903, hooves=False,
         chords=(0, 1, 0, 6)),
)


def echo_into(track, samples, at, delay=0.32, feedback=0.38, repeats=3, gain=1.0):
    """Add a sound to a track with a fading echo, like a guitar ringing off canyon walls."""
    total = len(track)
    for n in range(repeats + 1):
        start = int((at + n * delay) * RATE)
        level = gain * feedback ** n
        for k, s in enumerate(samples[:max(0, total - start)]):
            track[start + k] += s * level


def compose_badlands_song(song):
    """Write one original badlands tune: a fingerpicked clean guitar ringing with echo over a low drone, a lonely
    whistled melody, soft kick and shaker - and, in some, a clip-clop of hooves."""
    rnd = random.Random(song["seed"])
    scale, tonic = song["scale"], song["tonic"]
    eighth = 60.0 / song["bpm"] / 2
    bar = eighth * 8

    def pitch(degree):
        octave, step = divmod(degree, len(scale))
        return tonic * 2 ** (octave + scale[step] / 12)

    plan = [("intro", 2), ("A", 8), ("B", 8), ("A", 8), ("outro", 2)]
    total = int(RATE * (bar * sum(n for _, n in plan) + 5))
    track = [0.0] * total

    def put(samples, at, gain=1.0):
        start = int(at * RATE)
        for k, s in enumerate(samples[:max(0, total - start)]):
            track[start + k] += s * gain

    kick = thump(0.22, 95, 45, 0.8, 7.0)
    shaker = [v * 0.12 for v in noise(rnd, 0.07, 30, 0.5, 0.0)]
    hoof = layer(thump(0.07, 420, 260, 0.35, 30.0), [v * 0.15 for v in noise(rnd, 0.04, 40, 0.5, 0.0)])
    pick_order = ("root", "fifth", "octave", "fifth", "high", "fifth", "octave", "fifth")   # a fingerpicked pattern

    def arpeggio(at, root):
        strings = {"root": pitch(root), "fifth": pitch(root) * 1.4983, "octave": pitch(root) * 2,
                   "high": pitch(root + 2) * 2}
        for k, string in enumerate(pick_order):
            echo_into(track, guitar_pluck(rnd, strings[string], eighth * 2.5, 0.22, 0.35, 0.4988), at + k * eighth,
                      gain=0.9 if k % 4 == 0 else 0.6)
        put(guitar_pluck(rnd, pitch(root) / 2, bar * 0.9, 0.3, 0.55, 0.4993), at)   # a low bass string

    def whistle(at, bars):
        """A lonesome whistled line: long notes that slide a little into place, with a gentle vibrato."""
        degree = rnd.choice((7, 9, 11))
        when, end = at, at + bars * bar
        while when < end - eighth * 2:
            length = eighth * rnd.choice((2, 3, 4, 6, 8))
            if rnd.random() < 0.25:                           # a breath of silence
                when += length
                continue
            hz = pitch(degree)
            echo_into(track, sweep(hz * 0.985, hz, length, 0.18, (1.0, 0.08), 0.01, 5.5, 0.06, 1.4), when,
                      0.36, 0.3, 2)
            when += length
            degree = max(5, min(14, degree + rnd.choice((-2, -1, -1, 1, 1, 2))))

    drone = sweep(tonic / 2, tonic / 2, total / RATE - 1, 0.05, (1.0, 0.5, 0.25), 0.002, 0.3, 2.0, 0.0)
    put(drone, 0.5)
    clock = 0.5
    for section, section_bars in plan:
        for b in range(section_bars):
            bar_at = clock + b * bar
            chord = song["chords"][b % len(song["chords"])]
            arpeggio(bar_at, chord)
            if section in ("A", "B"):
                put(kick, bar_at, 0.8)
                put(kick, bar_at + 4 * eighth, 0.6)
                for n in range(8):
                    put(shaker, bar_at + n * eighth, 1.0 if n % 2 else 0.6)
                if song["hooves"] and section == "B":          # galloping hooves: da-da-DUM, da-da-DUM
                    for beat in range(4):
                        for offset, loud in ((0.0, 0.6), (0.33, 0.7), (0.62, 1.0)):
                            put(hoof, bar_at + (beat * 2 + offset * 2) * eighth, loud)
        if section in ("A", "B"):
            whistle(clock + bar * 0.5, section_bars - 1)
        clock += section_bars * bar
    peak = max(abs(v) for v in track) or 1.0
    fade_in, fade_out = int(RATE * 1.0), int(RATE * 4.0)
    for idx in range(fade_in):
        track[idx] *= idx / fade_in
    for idx in range(fade_out):
        track[total - 1 - idx] *= idx / fade_out
    return [math.tanh(v / peak * 1.4) * 0.9 for v in track]


def song_path(song):
    slug = song["title"].lower().replace(" ", "_").replace("'", "")
    return SFX_DIR / ("music_%s_v%d.wav" % (slug, MUSIC_VERSION))


def song_order():
    """One calm song first (so music starts quickly), then the rock songs, then the other calm songs."""
    return [DESERT_SONGS[0]] + list(ROCK_SONGS) + list(BADLANDS_SONGS) + list(DESERT_SONGS[1:])


def render_song_file(song):
    """Compose one of the game's songs and save it (only a finished file ever gets the real name)."""
    path = song_path(song)
    if path.exists():
        return
    samples = (compose_rock_song(song) if song in ROCK_SONGS else
               compose_badlands_song(song) if song in BADLANDS_SONGS else compose_song(song))
    SFX_DIR.mkdir(exist_ok=True)
    part = path.with_suffix(".part%d" % os.getpid())
    with wave.open(str(part), "wb") as wav:
        wav.setnchannels(1)
        wav.setsampwidth(2)
        wav.setframerate(RATE)
        wav.writeframes(array("h", (int(s * 32000) for s in samples)).tobytes())
    part.replace(path)


def render_missing_songs():
    """Run in a separate, low-priority process (see Music): composing is heavy number crunching, and in the
    game's own process it would steal time from every frame."""
    for song in song_order():
        try:
            render_song_file(song)
        except OSError as err:
            print("Could not make the song %r: %s" % (song["title"], err))


MUSIC_DIR = Path(__file__).resolve().parent / "music"     # put your own songs here (mp3, ogg, wav, flac)
MUSIC_TYPES = (".mp3", ".ogg", ".wav", ".flac")
MUSIC_VOLUME = 0.45
BOOST_VOLUME = 0.6         # the adrenaline rock plays louder


class Music:
    """Background music: the game's own oud tunes plus any songs in the "music" folder next to the game,
    shuffled, with soft fades and a short quiet pause between songs.  M mutes / unmutes, N skips a song.
    During an adrenaline boost a fast electric-guitar song cuts in instead."""

    def __init__(self, app):
        self.app = app
        self.songs = []                  # (path, title) - the game's own songs join as soon as they are rendered
        self.boost_songs = []            # the fast rock songs for adrenaline
        self.badlands_songs = []         # the slow red-rock tunes, played while you're in the badlands
        self.land = "desert"
        self.boosting = False
        self.queue = []
        self.track = None
        self.name = ""
        self.level = 0.0                 # current volume, fades towards the target
        self.fading_out = False
        self.muted = False
        self.volume = 1.0                # the sound settings' music volume
        self.gap = 2.0                   # seconds of quiet before the next song
        try:
            MUSIC_DIR.mkdir(exist_ok=True)
            self.songs = [(p, p.stem) for p in sorted(MUSIC_DIR.iterdir()) if p.suffix.lower() in MUSIC_TYPES]
        except OSError as err:
            print("Could not read the music folder:", err)
        if self.songs:
            print("Music: %d song(s) of your own found in %s" % (len(self.songs), MUSIC_DIR))
        self.waiting = song_order()      # the game's own songs not handed over yet
        self.look_clock = 0.0
        self.collect_songs()
        if self.waiting:                 # first launch (or new songs): compose them in a separate process
            self.start_composer()

    @staticmethod
    def start_composer():
        flags = 0
        if sys.platform == "win32":      # below-normal priority and no console window, so the game stays smooth
            flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
        try:
            subprocess.Popen([sys.executable, str(Path(__file__).resolve()), "--render-music"],
                             stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                             creationflags=flags)
        except OSError as err:           # can't start a process: compose here instead (a bit of lag, once)
            print("Composing the music in the game itself:", err)
            threading.Thread(target=render_missing_songs, daemon=True).start()

    def collect_songs(self):
        """Hand over every song whose file is ready (they appear one by one while the composer works)."""
        for song in self.waiting[:]:
            path = song_path(song)
            if path.exists():
                self.waiting.remove(song)
                pile = (self.boost_songs if song in ROCK_SONGS else
                        self.badlands_songs if song in BADLANDS_SONGS else self.songs)
                pile.append((path, song["title"]))

    def boost_on(self):
        """Adrenaline: cut straight into a fast guitar song (it loops until the boost ends)."""
        if not self.boost_songs:
            return
        others = [song for song in self.boost_songs if song[1] != self.name] or self.boost_songs
        song = random.choice(others)
        try:
            track = self.app.loader.loadMusic(panda_path(song[0]))
        except OSError:
            return
        if track is None:
            return
        if self.track is not None:
            self.track.stop()
        self.track, self.name, self.boosting = track, song[1], True
        self.level, self.fading_out = BOOST_VOLUME * 0.7, False        # hits hard straight away
        track.setLoop(True)
        track.setVolume(0.0 if self.muted else self.level * self.volume)
        track.play()

    def rock(self, wanted):
        """Switch between the calm desert music and the fast guitar songs (adrenaline, bikes, bosses)."""
        if wanted and not self.boosting:
            self.boost_on()
        elif not wanted and self.boosting:
            self.boost_off()

    def boost_off(self):
        """The rush is over: the guitar fades out and the calm desert music comes back."""
        if self.boosting:
            self.boosting = False
            if self.track is not None:
                self.fading_out = True

    def _next(self):
        if self.track is not None:
            self.track.stop()
            self.track = None
        while self.songs:
            pool = self.playlist()
            self.queue = [song for song in self.queue if song in pool]
            if not self.queue:
                self.queue = pool[:]
                random.shuffle(self.queue)
                if len(self.queue) > 1 and self.queue[-1][1] == self.name:   # never the same song twice in a row
                    self.queue.insert(0, self.queue.pop())
            song = self.queue.pop()
            try:
                track = self.app.loader.loadMusic(panda_path(song[0]))
            except OSError:
                track = None
            if track is None or track.length() <= 0:        # unreadable file: drop it and try another
                for pile in (self.songs, self.badlands_songs):
                    if song in pile:
                        pile.remove(song)
                continue
            self.track, self.name = track, song[1]
            self.level, self.fading_out = 0.0, False
            track.setVolume(0.0)
            track.play()
            return

    def tick(self, dt):
        if self.waiting:
            self.look_clock -= dt
            if self.look_clock <= 0:
                self.look_clock = 1.0
                self.collect_songs()
        if not self.songs:
            return
        if self.track is None:
            self.gap -= dt
            if self.gap <= 0:
                self._next()
            return
        target = 0.0 if (self.muted or self.fading_out) else BOOST_VOLUME if self.boosting else MUSIC_VOLUME
        step = dt / (1.5 if self.fading_out else 0.5 if self.boosting else 3.0)   # fade in, fade out
        self.level = min(target, self.level + step) if self.level < target else max(target, self.level - step)
        self.track.setVolume(self.level * self.volume)
        if self.fading_out and self.level <= 0.0:
            self.track.stop()
            self.track, self.gap = None, 1.0 if self.name in [title for _, title in self.boost_songs] else 0.3
        elif self.track.status() != self.track.PLAYING:        # the song ended: a little quiet, then the next
            self.track, self.gap = None, random.uniform(4.0, 9.0)

    def playlist(self):
        """The songs for where you are: the oud tunes in the desert, the red-rock tunes in the badlands (your own
        songs from the music folder play in both)."""
        own = [song for song in self.songs if song[0].parent == MUSIC_DIR]
        if self.land == "badlands" and self.badlands_songs:
            return self.badlands_songs + own
        return self.songs

    def set_land(self, land):
        """You crossed into another land: the music changes to match (after a soft fade)."""
        if land == self.land:
            return
        self.land = land
        self.queue = []
        if self.track is not None and not self.boosting:
            self.fading_out = True

    def toggle(self):
        self.muted = not self.muted
        if self.muted:
            return "Music off"
        return "Music on - %s" % self.name if self.track is not None else "Music on"

    def skip(self):
        if self.boosting:                                       # another guitar song, still at full tilt
            self.boost_on()
            return "Next song - %s" % self.name
        if not self.songs:
            return "The music is still being composed - give it a moment."
        if self.track is not None:
            self.fading_out = True
        self.muted = False
        return "Next song..."


# --------------------------------------------------------------------------
#  Lighting + fog shader shared by the whole world
# --------------------------------------------------------------------------
# noinspection SpellCheckingInspection
desert_shader = Shader(name="desert_shader", language=Shader.GLSL, vertex='''
#version 130
uniform mat4 p3d_ModelViewProjectionMatrix;
uniform mat4 p3d_ModelMatrix;
in vec4 p3d_Vertex;
in vec3 p3d_Normal;
in vec2 p3d_MultiTexCoord0;
in vec4 p3d_Color;
uniform vec2 texture_scale;
uniform vec2 texture_offset;
out vec2 uv;
out vec4 vertex_color;
out vec3 world_pos;
out vec3 world_normal;
void main() {
    gl_Position = p3d_ModelViewProjectionMatrix * p3d_Vertex;
    uv = p3d_MultiTexCoord0 * texture_scale + texture_offset;
    vertex_color = p3d_Color;
    world_pos = (p3d_ModelMatrix * p3d_Vertex).xyz;
    world_normal = mat3(p3d_ModelMatrix) * p3d_Normal;
}
''', fragment='''
#version 140
uniform sampler2D p3d_Texture0;
uniform vec4 p3d_ColorScale;
uniform mat4 p3d_ViewMatrixInverse;
uniform vec3 sun_dir;
uniform vec4 sun_color;
uniform vec4 ambient;
uniform vec4 fog_color;
uniform float fog_start;
uniform float fog_end;
uniform float lit;
uniform float no_fog;
uniform vec3 flash_pos;      // the weapon flashlight: where it is, where it points, how bright (0 = off)
uniform vec3 flash_dir;
uniform float flash_power;
uniform vec3 glow_dir;       // the sun's direction and the warm haze around it at sunrise / sunset
uniform vec4 glow_color;
uniform float shine;         // 0 matte (sand, cloth) ... 1 polished metal - how strongly the sun glints off it
in vec2 uv;
in vec4 vertex_color;
in vec3 world_pos;
in vec3 world_normal;
out vec4 frag_color;
void main() {
    vec4 c = texture(p3d_Texture0, uv) * p3d_ColorScale * vertex_color;
    vec3 cam = p3d_ViewMatrixInverse[3].xyz;
    if (lit > 0.5 && length(world_normal) > 0.001) {
        vec3 n = normalize(world_normal);
        if (!gl_FrontFacing) n = -n;
        float d = max(dot(n, -sun_dir), 0.0);
        float sky = 0.5 + 0.5 * n.y;
        vec3 eye = normalize(cam - world_pos);
        vec3 light = ambient.rgb * (0.65 + 0.35 * sky) + sun_color.rgb * d;
        // sunlight bouncing up off the warm sand lights the undersides softly
        light += sun_color.rgb * vec3(0.95, 0.72, 0.45) * 0.1 * (0.5 - 0.5 * n.y);
        // a faint rim of light around the edges helps shapes stand out from the background
        float rim = pow(1.0 - max(dot(n, eye), 0.0), 4.0);
        light += ambient.rgb * rim * 0.12;
        // a small, soft glint of sun on metal, shells and polished stone (added after the shading, below)
        vec3 glint = vec3(0.0);
        if (shine > 0.0) {
            glint = sun_color.rgb * pow(max(dot(reflect(sun_dir, n), eye), 0.0), 40.0) * shine * 0.3;
        }
        if (flash_power > 0.0) {
            vec3 to = world_pos - flash_pos;
            float dist = max(length(to), 0.001);
            vec3 ray = to / dist;
            float cone = smoothstep(0.86, 0.985, dot(ray, flash_dir));       // a wide, soft-edged spot
            float hot = smoothstep(0.98, 0.998, dot(ray, flash_dir)) * 0.3;  // gently brighter centre
            float fall = 1.0 / (1.0 + 0.006 * dist * dist);
            float facing = 0.35 + 0.65 * max(dot(n, -ray), 0.0);
            light += vec3(1.0, 0.9, 0.72) * flash_power * (cone + hot) * fall * facing;     // warm torchlight
        }
        c.rgb = c.rgb * light + glint;
    }
    vec3 view = world_pos - cam;
    float t = clamp((length(view) - fog_start) / max(fog_end - fog_start, 1.0), 0.0, 1.0);
    t = 1.0 - (1.0 - t) * (1.0 - t);
    float toward_sun = max(dot(normalize(view), glow_dir), 0.0);
    vec3 fog = mix(fog_color.rgb, glow_color.rgb, glow_color.a * toward_sun * toward_sun * toward_sun);
    c.rgb = mix(c.rgb, fog, t * (1.0 - no_fog));
    frag_color = c;
}
''', default_input={'texture_scale': Vec2(1, 1), 'texture_offset': Vec2(0, 0)})


# --------------------------------------------------------------------------
#  Fast procedural geometry. Everything is baked into a few meshes that hang
#  off plain render nodes, so Ursina doesn't have to update thousands of entities.
# --------------------------------------------------------------------------
IDENT = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def mat_mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def euler(rx=0.0, ry=0.0, rz=0.0):
    a, b, c = math.radians(rx), math.radians(ry), math.radians(rz)
    rot_x = ((1, 0, 0), (0, math.cos(a), -math.sin(a)), (0, math.sin(a), math.cos(a)))
    rot_y = ((math.cos(b), 0, math.sin(b)), (0, 1, 0), (-math.sin(b), 0, math.cos(b)))  # local +x -> (cos, 0, -sin)
    rot_z = ((math.cos(c), -math.sin(c), 0), (math.sin(c), math.cos(c), 0), (0, 0, 1))
    return mat_mul(rot_y, mat_mul(rot_x, rot_z))


def basis_up(d):
    """Rotation whose local +y points along d."""
    length = math.sqrt(d[0] ** 2 + d[1] ** 2 + d[2] ** 2) or 1
    u = (d[0] / length, d[1] / length, d[2] / length)
    helper = (0, 0, 1) if abs(u[2]) < 0.9 else (1, 0, 0)
    r = (helper[1] * u[2] - helper[2] * u[1], helper[2] * u[0] - helper[0] * u[2], helper[0] * u[1] - helper[1] * u[0])
    r_len = math.sqrt(r[0] ** 2 + r[1] ** 2 + r[2] ** 2) or 1
    r = (r[0] / r_len, r[1] / r_len, r[2] / r_len)
    f = (u[1] * r[2] - u[2] * r[1], u[2] * r[0] - u[0] * r[2], u[0] * r[1] - u[1] * r[0])
    return (r[0], u[0], f[0]), (r[1], u[1], f[1]), (r[2], u[2], f[2])


_CYLINDERS = {}


def cylinder_data(res, r0, r1, h, caps=True):
    key = (res, round(r0, 3), round(r1, 3), round(h, 3), caps)
    if key in _CYLINDERS:
        return _CYLINDERS[key]
    vertices, norms, tris, uvs = [], [], [], []
    slope = (r0 - r1) / h if h else 0
    n_len = math.sqrt(1 + slope * slope)
    for i in range(res):
        a0, a1 = 2 * math.pi * i / res, 2 * math.pi * (i + 1) / res
        base = len(vertices)
        for a, r, y, ui in ((a0, r0, 0, i), (a1, r0, 0, i + 1), (a1, r1, h, i + 1), (a0, r1, h, i)):
            vertices.append((r * math.cos(a), y, r * math.sin(a)))
            norms.append((math.cos(a) / n_len, slope / n_len, math.sin(a) / n_len))
            uvs.append((ui / res * 2 * math.pi * max(r0, r1) / 4, y / 4))
        tris += [base, base + 2, base + 1, base, base + 3, base + 2]
    if caps:
        for y, r, ny in ((h, r1, 1), (0, r0, -1)):
            if r <= 0:
                continue
            centre = len(vertices)
            vertices.append((0, y, 0))
            norms.append((0, ny, 0))
            uvs.append((0, 0))
            for i in range(res):
                a = 2 * math.pi * i / res
                vertices.append((r * math.cos(a), y, r * math.sin(a)))
                norms.append((0, ny, 0))
                uvs.append((math.cos(a) * r / 4, math.sin(a) * r / 4))
            for i in range(res):
                a, b = centre + 1 + i, centre + 1 + (i + 1) % res
                tris += [centre, b, a] if ny > 0 else [centre, a, b]
    _CYLINDERS[key] = (vertices, norms, tris, uvs)
    return _CYLINDERS[key]


_RIBBED = {}


def ribbed_data(ribs, r0, r1, h, rings=6):
    """A cactus stem: a tapering column whose cross-section is a star of ribs. Returns the usual mesh data
    plus a list saying which vertices sit in the grooves between ribs (to shade them darker)."""
    key = (ribs, round(r0, 2), round(r1, 2), round(h, 2), rings)
    if key in _RIBBED:
        return _RIBBED[key]
    vertices, norms, uvs, tris, grooves = [], [], [], [], []
    points = ribs * 2
    for j in range(rings + 1):
        t = j / rings
        y, r = h * t, r0 + (r1 - r0) * t
        for i in range(points + 1):
            a = 2 * math.pi * i / points
            groove = i % 2 == 1
            rr = r * (0.8 if groove else 1.0)
            vertices.append((rr * math.cos(a), y, rr * math.sin(a)))
            norms.append((math.cos(a), 0.15, math.sin(a)))
            uvs.append((i / points, t))
            grooves.append(groove)
    row = points + 1
    for j in range(rings):
        for i in range(points):
            a = j * row + i
            tris += [a, a + row, a + 1, a + 1, a + row, a + row + 1]
    _RIBBED[key] = ((vertices, norms, tris, uvs), grooves)
    return _RIBBED[key]


def boulder_data(seed, rings=5, segments=8):
    """An irregular, faceted boulder (flat-shaded, like broken stone). Returns mesh data and each vertex's
    height (-0.5 bottom ... 0.5 top) so the bottom can be shaded darker."""
    rnd = random.Random(seed)
    grid = []
    for i in range(rings + 1):
        el = -math.pi / 2 + math.pi * i / rings
        row = []
        for j in range(segments):
            az = 2 * math.pi * j / segments + (rnd.uniform(-0.25, 0.25) if 0 < i < rings else 0)
            bump = rnd.uniform(0.72, 1.12) if 0 < i < rings else 1.0
            y = math.sin(el) * 0.5
            if y > 0.2:
                y = 0.2 + (y - 0.2) * 0.6                    # flattened tops, like weathered stone
            row.append((math.cos(el) * math.cos(az) * 0.5 * bump, y * bump, math.cos(el) * math.sin(az) * 0.5 * bump))
        grid.append(row)
    vertices, norms, tris, uvs, heights = [], [], [], [], []
    for i in range(rings):
        for j in range(segments):
            quad = (grid[i][j], grid[i][(j + 1) % segments], grid[i + 1][(j + 1) % segments], grid[i + 1][j])
            for tri in ((quad[0], quad[2], quad[1]), (quad[0], quad[3], quad[2])):
                a, b, c = tri
                u = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
                v = (c[0] - a[0], c[1] - a[1], c[2] - a[2])
                n = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
                length = math.sqrt(n[0] ** 2 + n[1] ** 2 + n[2] ** 2)
                if length < 1e-9:
                    continue
                n = (n[0] / length, n[1] / length, n[2] / length)
                if n[0] * a[0] + n[1] * a[1] + n[2] * a[2] < 0:     # make every face point outwards
                    n = (-n[0], -n[1], -n[2])
                    tri = (a, c, b)
                base = len(vertices)
                for p in tri:
                    vertices.append(p)
                    norms.append(n)
                    uvs.append((p[0] + p[2], p[1]))
                    heights.append(p[1])
                tris += [base, base + 1, base + 2]
    return (vertices, norms, tris, uvs), heights


BOULDERS = [boulder_data(seed) for seed in range(8)]
PEBBLES = [boulder_data(seed + 50, 3, 5) for seed in range(4)]      # low-detail shapes for small stones


def sphere_data(rings=6, segments=10):
    vertices, norms, tris, uvs = [], [], [], []
    for i in range(rings + 1):
        el = -math.pi / 2 + math.pi * i / rings
        for j in range(segments + 1):
            az = 2 * math.pi * j / segments
            p = (math.cos(el) * math.cos(az), math.sin(el), math.cos(el) * math.sin(az))
            vertices.append((p[0] * 0.5, p[1] * 0.5, p[2] * 0.5))
            norms.append(p)
            uvs.append((j / segments, i / rings))
    for i in range(rings):
        for j in range(segments):
            a = i * (segments + 1) + j
            b, c, d = a + 1, a + segments + 1, a + segments + 2
            tris += [a, b, c, b, d, c]
    return vertices, norms, tris, uvs


SPHERE = sphere_data()
CUBE_FACES = [((1, 0, 0), (0, 0, -1), (0, 1, 0)), ((-1, 0, 0), (0, 0, 1), (0, 1, 0)),
              ((0, 1, 0), (1, 0, 0), (0, 0, -1)), ((0, -1, 0), (1, 0, 0), (0, 0, 1)),
              ((0, 0, 1), (1, 0, 0), (0, 1, 0)), ((0, 0, -1), (-1, 0, 0), (0, 1, 0))]
QUAD = ([(-0.5, -0.5, 0), (0.5, -0.5, 0), (0.5, 0.5, 0), (-0.5, 0.5, 0)], [(0, 0, -1)] * 4,
        [0, 1, 2, 0, 2, 3], [(0, 0), (1, 0), (1, 1), (0, 1)])
CUBE_UV_SIGNS = [(-1, -1), (1, -1), (1, 1), (-1, 1)] * 6


def _unit_cube():
    """The unit box every MeshBuilder.box starts from (built once - only its texture coordinates vary)."""
    vertices, norms, tris = [], [], []
    for normal, u, v in CUBE_FACES:
        base = len(vertices)
        for su, sv in CUBE_UV_SIGNS[:4]:
            vertices.append(tuple(normal[k] * 0.5 + u[k] * 0.5 * su + v[k] * 0.5 * sv for k in range(3)))
            norms.append(normal)
        tris += [base, base + 1, base + 2, base, base + 2, base + 3]
    return vertices, norms, tris


CUBE = _unit_cube()


def vertex_colour(col):
    """A vertex colour as a plain (r, g, b, a) tuple - cheap to make, and all that bake_mesh needs."""
    return col[0], col[1], col[2], col[3] if len(col) > 3 else 1.0


def cylinder_mesh(res=10, r0=0.5, r1=0.5, h=1.0, caps=True):
    vertices, norms, tris, uvs = cylinder_data(res, r0, r1, h, caps)
    return Mesh(vertices=list(vertices), triangles=list(tris), normals=list(norms), uvs=list(uvs))


class MeshBuilder:
    def __init__(self):
        self.vertices, self.norms, self.tris, self.cols, self.uvs = [], [], [], [], []

    def add_shaded(self, data, col, shades, rot=IDENT, scale=(1, 1, 1), offset=(0, 0, 0)):
        """Like add, but each vertex's colour is col times its own shade (grooves, dirt, weathering)."""
        base = len(self.vertices)
        self.add(data, col, rot, scale, offset)
        r, g, b = col[0], col[1], col[2]
        alpha = col[3] if len(col) > 3 else 1.0
        cols = self.cols
        for k, shade in enumerate(shades):
            if shade != 1.0:
                cols[base + k] = (min(1.0, r * shade), min(1.0, g * shade), min(1.0, b * shade), alpha)

    def add(self, data, col, rot=IDENT, scale=(1, 1, 1), offset=(0, 0, 0)):
        vertices, norms, tris, uvs = data
        base = len(self.vertices)
        sx, sy, sz = scale
        ox, oy, oz = offset
        if rot is IDENT:                                     # fast path: no rotation (most props)
            self.vertices.extend([(x * sx + ox, y * sy + oy, z * sz + oz) for x, y, z in vertices])
            if sx == sy == sz:
                self.norms.extend(norms)                     # uniform scale leaves normals alone
            else:
                for x, y, z in norms:
                    x, y, z = x / sx, y / sy, z / sz
                    n_len = math.sqrt(x * x + y * y + z * z) or 1
                    self.norms.append((x / n_len, y / n_len, z / n_len))
        else:
            (a, b, c), (d, e, f), (g, h, i) = rot
            self.vertices.extend([(a * x * sx + b * y * sy + c * z * sz + ox, d * x * sx + e * y * sy + f * z * sz + oy,
                                   g * x * sx + h * y * sy + i * z * sz + oz) for x, y, z in vertices])
            if sx == sy == sz:                               # a rotation keeps unit normals unit length
                self.norms.extend([(a * x + b * y + c * z, d * x + e * y + f * z, g * x + h * y + i * z)
                                   for x, y, z in norms])
            else:
                for x, y, z in norms:
                    x, y, z = x / sx, y / sy, z / sz
                    nx, ny, nz = a * x + b * y + c * z, d * x + e * y + f * z, g * x + h * y + i * z
                    n_len = math.sqrt(nx * nx + ny * ny + nz * nz) or 1
                    self.norms.append((nx / n_len, ny / n_len, nz / n_len))
        self.tris.extend([base + k for k in tris])
        self.cols.extend([vertex_colour(col)] * len(vertices))
        self.uvs.extend(uvs)

    def box(self, pos, scale, col, rot=None, matrix=None, tile=4.0, ao=0.0):
        """ao > 0 darkens the bottom edge (soot and shade where stone meets the ground or the block below)."""
        uvs = []
        for k, (su, sv) in enumerate(CUBE_UV_SIGNS):        # texture repeats every `tile` metres on each face
            u, v = CUBE_FACES[k // 4][1], CUBE_FACES[k // 4][2]
            span_u = abs(u[0] * scale[0] + u[1] * scale[1] + u[2] * scale[2]) / tile
            span_v = abs(v[0] * scale[0] + v[1] * scale[1] + v[2] * scale[2]) / tile
            uvs.append(((su + 1) / 2 * span_u, (sv + 1) / 2 * span_v))
        base = len(self.vertices)
        self.add((CUBE[0], CUBE[1], CUBE[2], uvs), col, matrix or (euler(*rot) if rot else IDENT), scale, pos)
        if ao > 0:
            dim = vertex_colour(tuple(c * (1 - ao) for c in col[:3]) + tuple(col[3:]))
            for k, vertex in enumerate(CUBE[0]):
                if vertex[1] < 0:
                    self.cols[base + k] = dim

    def cylinder(self, pos, r0, h, col, res=10, r1=None, rot=None, caps=True):
        self.add(cylinder_data(res, r0, r0 if r1 is None else r1, h, caps), col,
                 euler(*rot) if rot else IDENT, (1, 1, 1), pos)

    def tube(self, a, b, r0, r1, col, res=8):
        d = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
        length = math.sqrt(d[0] ** 2 + d[1] ** 2 + d[2] ** 2)
        if length > 1e-4:
            self.add(cylinder_data(res, r0, r1, length), col, basis_up(d), (1, 1, 1), tuple(a))

    def slab(self, a, b, width, thick, col):
        d = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
        length = math.sqrt(d[0] ** 2 + d[1] ** 2 + d[2] ** 2)
        if length > 1e-4:
            centre = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, (a[2] + b[2]) / 2)
            self.box(centre, (width, length, thick), col, matrix=basis_up(d))

    def ball(self, pos, scale, col, rot=None):
        size = scale if isinstance(scale, (tuple, list)) else (scale, scale, scale)
        self.add(SPHERE, col, euler(*rot) if rot else IDENT, size, tuple(pos))

    def quad(self, pos, size, col):
        self.add(QUAD, col, IDENT, (size, size, 1), pos)

    def node(self, parent, texture=None, two_sided=True) -> NodePath:
        """Bake everything added so far into one mesh hanging off `parent`."""
        mesh = bake_mesh(self.vertices, self.norms, self.cols, self.uvs, self.tris, "mesh")
        mesh.reparentTo(parent)
        if texture is not None:
            mesh.setTexture(texture, 1)
        mesh.setTwoSided(two_sided)
        return mesh


# every baked mesh keeps its position, normal, colour (rgba) and texture coordinate in four separate arrays,
# so each can be packed straight from its list in one fast step
_VERTEX_FORMAT = GeomVertexFormat()
_COLUMNS = (("getVertex", 3, Geom.C_point), ("getNormal", 3, Geom.C_normal), ("getColor", 4, Geom.C_color),
            ("getTexcoord", 2, Geom.C_texcoord))
for _getter, _size, _kind in _COLUMNS:
    _name = getattr(InternalName, _getter)()     # (Panda's standard column names: vertex, normal, color, texcoord)
    _array = GeomVertexArrayFormat()
    _array.addColumn(_name, _size, Geom.NT_float32, _kind)
    _VERTEX_FORMAT.addArray(_array)
_VERTEX_FORMAT = GeomVertexFormat.registerFormat(_VERTEX_FORMAT)


def bake_mesh(vertices, norms, cols, uvs, tris, name="mesh") -> NodePath:
    """Turn vertex lists into a compact Panda3D mesh. Unlike an ursina Mesh, no Python copy of the data is
    kept afterwards - the world's thousands of rocks, walls and dunes would otherwise fill up the memory.
    Colours must have 4 values (r, g, b, a)."""
    vdata = GeomVertexData(name, _VERTEX_FORMAT, Geom.UH_static)
    vdata.uncleanSetNumRows(len(vertices))
    for index, values in enumerate((vertices, norms, cols, uvs)):
        vdata.modifyArray(index).modifyHandle().copyDataFrom(array("f", chain.from_iterable(values)))
    triangles = GeomTriangles(Geom.UH_static)
    big = len(vertices) > 65535
    triangles.setIndexType(Geom.NT_uint32 if big else Geom.NT_uint16)
    triangles.modifyVertices().modifyHandle().copyDataFrom(array("I" if big else "H", tris))
    geom = Geom(vdata)
    geom.addPrimitive(triangles)
    node = GeomNode(name)
    node.addGeom(geom)
    return NodePath(node)


def quad_node(parent, texture, size, col=(1, 1, 1, 1), billboard=True) -> NodePath:
    builder = MeshBuilder()
    builder.quad((0, 0, 0), 1, (1, 1, 1))
    node = builder.node(parent, texture)
    node.setScale(size)
    node.setColorScale(*col)
    if billboard:
        node.setBillboardPointEye()
    return node


# The sky is painted per pixel from the view direction, so sunrise and sunset can glow around the sun:
# a warm band on the horizon, a golden-pink haze around the sun, a rosy "belt" on the opposite side above
# the darker blue of the earth's shadow, and deep blue overhead.
# noinspection SpellCheckingInspection
sky_shader = Shader(name="sky_shader", language=Shader.GLSL, vertex='''
#version 130
uniform mat4 p3d_ModelViewProjectionMatrix;
in vec4 p3d_Vertex;
out vec3 dir;
void main() {
    gl_Position = p3d_ModelViewProjectionMatrix * p3d_Vertex;
    dir = p3d_Vertex.xyz;
}
''', fragment='''
#version 140
uniform vec3 sky_sun;        // direction towards the sun
uniform vec3 sky_zenith;     // colour straight up
uniform vec3 sky_horizon;    // colour along the horizon (away from the sun)
uniform vec3 sky_glow;       // the sun-side glow
uniform vec3 sky_belt;       // the rosy band opposite the sun at dawn and dusk
uniform vec3 sky_ground;     // below the horizon
uniform float sky_dusk;      // 0 day / night ... 1 sunrise or sunset
uniform float sky_sun_up;    // how high the sun is (for the glow's size)
in vec3 dir;
out vec4 frag_color;
void main() {
    vec3 d = normalize(dir);
    float up = d.y;
    vec3 flat_d = normalize(vec3(d.x, 0.0001, d.z));
    vec3 flat_sun = normalize(vec3(sky_sun.x, 0.0001, sky_sun.z));
    float side = dot(flat_d, flat_sun);                    // 1 towards the sun's side, -1 away from it
    float sun_dot = max(dot(d, sky_sun), 0.0);
    vec3 col;
    if (up >= 0.0) {
        float h = pow(1.0 - up, 3.0);                      // 1 at the horizon, 0 overhead
        col = mix(sky_zenith, sky_horizon, h);
        // the warm band hugging the horizon on the sun's side, wide at dusk
        float band = pow(1.0 - up, 6.0) * smoothstep(-0.4, 1.0, side);
        col = mix(col, sky_glow, band * (0.25 + 0.75 * sky_dusk));
        // the haze right around the sun
        col += sky_glow * (pow(sun_dot, 12.0) * 0.55 + pow(sun_dot, 3.0) * 0.22) * (0.35 + 0.65 * sky_dusk);
        // opposite the sun at dawn/dusk: a rosy belt above a darker blue shadow band
        float away = smoothstep(0.0, -1.0, side) * sky_dusk;
        col = mix(col, sky_belt, away * smoothstep(0.02, 0.1, up) * smoothstep(0.38, 0.12, up) * 0.75);
        col = mix(col, sky_zenith * 0.9 + sky_belt * 0.15, away * smoothstep(0.07, 0.0, up) * 0.25);
    } else {
        col = mix(sky_horizon, sky_ground, smoothstep(0.0, 0.25, -up));
    }
    frag_color = vec4(col, 1.0);
}
''')


def sky_dome():
    vertices, tris = [], []
    rings, segments = 24, 40
    for i in range(rings + 1):
        el = -math.pi / 2 + math.pi * i / rings
        for j in range(segments + 1):
            az = 2 * math.pi * j / segments
            vertices.append((math.cos(el) * math.sin(az), math.sin(el), math.cos(el) * math.cos(az)))
    for i in range(rings):
        for j in range(segments):
            a = i * (segments + 1) + j
            tris += [a, a + segments + 1, a + 1, a + 1, a + segments + 1, a + segments + 2]
    dome = Entity(model=Mesh(vertices=vertices, triangles=tris), scale=1400, shader=sky_shader, double_sided=True)
    dome.setBin("background", 0)
    dome.setDepthWrite(False)
    return dome


def pickup_node(kind, parent, textures) -> NodePath:
    """A water skin, a box of bullets or a healing bottle with a soft glow around it."""
    holder = parent.attachNewNode("pickup")
    mb = MeshBuilder()
    if kind == "water":
        mb.ball((0, 0.4, 0), (0.75, 0.85, 0.32), (0.52, 0.34, 0.2))
        mb.cylinder((0, 0.8, 0), 0.1, 0.25, (0.6, 0.6, 0.65), 8)
        mb.cylinder((0, 1.02, 0), 0.13, 0.1, (0.35, 0.22, 0.12), 8)
        halo = textures.glow_blue
    elif kind == "ammo":
        mb.box((0, 0.3, 0), (1.0, 0.6, 0.7), (0.42, 0.36, 0.22))
        mb.box((0, 0.62, 0), (1.05, 0.08, 0.75), (0.30, 0.26, 0.16))
        for k in range(5):
            mb.cylinder((-0.3 + k * 0.15, 0.6, 0), 0.05, 0.25, (0.9, 0.7, 0.3), 6)
        halo = textures.glow
    elif kind == "fabric":                                       # a little stack of folded cloth: money
        for k, col in enumerate(((0.92, 0.88, 0.78), (0.24, 0.28, 0.6), (0.75, 0.2, 0.16))):
            mb.box((0, 0.12 + k * 0.17, 0), (0.75 - k * 0.06, 0.15, 0.5 - k * 0.04), col, rot=(0, k * 14, 0))
        halo = textures.glow
    elif kind == "boost":                                        # adrenaline: a glowing orange syringe vial
        mb.cylinder((0, 0.15, 0), 0.22, 0.75, (1.0, 0.55, 0.08), 10)
        mb.cylinder((0, 0.9, 0), 0.24, 0.1, (0.85, 0.85, 0.9), 10)
        mb.cylinder((0, 1.0, 0), 0.05, 0.35, (0.8, 0.8, 0.85), 6)
        mb.cylinder((0, 0.45, 0), 0.235, 0.12, (1.0, 0.95, 0.3), 10)
        halo = textures.glow
    else:
        mb.ball((0, 0.35, 0), 0.6, (0.85, 0.12, 0.16))
        mb.cylinder((0, 0.6, 0), 0.12, 0.3, (0.85, 0.12, 0.16), 8)
        mb.cylinder((0, 0.9, 0), 0.14, 0.12, (0.55, 0.38, 0.2), 8)
        halo = textures.glow_red
    mb.node(holder)
    additive(glowing(quad_node(holder, halo, 2.4, (1, 1, 1, 0.7)), fog=True)).setY(0.5)
    return holder


# --------------------------------------------------------------------------
#  The world: endless-feeling desert built in chunks around the player
# --------------------------------------------------------------------------
class Chunk:
    def __init__(self, key):
        self.key = key
        self.heights = []
        self.static = NodePath("chunk")
        self.fx = NodePath("chunk-fx")
        self.pickups = []
        self.attached = False
        self.ready = False          # fully built (chunks are built a few steps per frame while you travel)
        self.unloaded = False       # far away: its heavy meshes were freed (rebuilt when you come back)


class Pickup:
    """Something lying in the sand that you collect by walking into it."""

    def __init__(self, kind, node, x, y, z):
        self.kind = kind
        self.node = node
        self.x, self.y, self.z = x, y, z
        self.taken = False
        self.age = 0.0
        self.item = None        # things you dropped yourself: what, which block type and how many
        self.block = None
        self.amount = 0
        self.delay = 0.0        # can't be picked up again until this old
        self.net_id = None      # co-op: dropped things are shared - the same name on both computers


class Chest:
    def __init__(self, key, loot, lid, halo, x, y, z):
        self.key = key
        self.loot = loot
        self.lid = lid
        self.halo = halo
        self.x, self.y, self.z = x, y, z
        self.opened = False
        self.locked = False         # balloon crates unlock once the balloon has crashed
        self.open_t = 1.0           # 0 -> 1 while the lid swings open


class Trap:
    """A pressure plate that makes darts fly out of the temple walls."""

    def __init__(self, bounds, y, origins, plate):
        self.bounds = bounds        # (x0, x1, z0, z1)
        self.y = y
        self.origins = origins      # where the darts come from
        self.plate = plate
        self.fired = False
        self.volleys = 0
        self.clock = 0.0


class Camp:
    """Creatures that live in a cave and come out (wake up) when you get near."""

    def __init__(self, x, z, kinds, spots, boss=None, boss_spot=None, perched=None, together=False):
        self.x, self.z = x, z
        self.kinds = kinds
        self.spots = spots
        self.perched = perched or [False] * len(kinds)     # stand guard on a roof or tower
        self.together = together                         # they alert each other
        self.boss = boss                # every structure has its own boss
        self.boss_spot = boss_spot
        self.spawned = False
        self.boss_enemy = None      # the boss while it is on the map
        self.boss_dead = False


class Placer:
    """Builds a structure in its own frame (entrance towards local -z), turned by quarter turns.

    Every solid box becomes both a mesh and a collision box in the world.
    """

    def __init__(self, world, mb, x, z, base, turns):
        self.world = world
        self.mb = mb
        self.x, self.z, self.base = x, z, base
        self.turns = turns % 4

    def point(self, lx, ly, lz):
        for _ in range(self.turns):
            lx, lz = lz, -lx
        return self.x + lx, self.base + ly, self.z + lz

    def box(self, lx0, ly0, lz0, lx1, ly1, lz1, col, solid=True, mb=None):
        ax, ay, az = self.point(lx0, ly0, lz0)
        bx, by, bz = self.point(lx1, ly1, lz1)
        x0, x1, y0, y1, z0, z1 = min(ax, bx), max(ax, bx), min(ay, by), max(ay, by), min(az, bz), max(az, bz)
        # every stone a slightly different shade, like real hand-cut blocks, and darker at its foot
        jitter = 1.0 + (((x0 * 7.13 + y0 * 3.71 + z0 * 5.29) % 1.0) - 0.5) * 0.09
        tint = tuple(min(1.0, c * jitter) for c in col[:3]) + tuple(col[3:])
        tall = y1 - y0
        (mb or self.mb).box(((x0 + x1) / 2, (y0 + y1) / 2, (z0 + z1) / 2), (x1 - x0, tall, z1 - z0), tint,
                            ao=0.32 if tall > 1.5 else 0.16)
        if solid:
            self.world.add_solid(x0, y0, z0, x1, y1, z1)

    def column(self, lx, lz, ly0, height, radius, col, mb=None):
        x, y, z = self.point(lx, ly0, lz)
        (mb or self.mb).cylinder((x, y, z), radius, height, col, 12)
        self.world.add_obstacle(x, z, radius)

    def ball(self, lx, ly, lz, scale, col, mb=None):
        (mb or self.mb).ball(self.point(lx, ly, lz), scale, col)


class World:
    def __init__(self, textures, static_root, fx_root, seed=None):
        self.seed = random.randrange(1 << 30) if seed is None else seed   # the same seed builds the same land
        self.textures = textures
        self.static_root = static_root
        self.fx_root = fx_root
        self.flats = {}          # coarse cell -> [(x, z, radius, level)]
        self.platforms = []      # (x0, x1, z0, z1, top)
        self.grid = {}           # collision grid: cell -> [(x, z, radius)]
        self.ruins = []
        self.oases = []
        self.chests = []
        self.looted = set()
        self.pools = []          # (x, z, shine node) of every oasis built so far
        self.fire = []
        self.fire_glow = None
        self.solids = {}         # collision grid: cell -> [(x0, y0, z0, x1, y1, z1)] walls and roofs
        self.temples = []        # (x, z, quarter turns)
        self.caves = []          # (x, z, quarter turns, "bandits" or "cave", has spring)
        self.balloons = []       # (x, z)
        self.villages = []       # (x, z, quarter turns)
        self.pyramids = []       # (x, z, quarter turns)
        self.sites = []          # every structure's centre, kept clear of scattered props
        self.treasures = []      # (x, z, key) of every chest, for the compass
        self.traps = []
        self.camps = []
        self.springs = []        # (x, z, radius) cave springs you can drink from
        self.balloon_list = []   # floating balloons you can shoot down
        self.cacti = {}          # collision grid of cactus trunks that prick you
        self.flames = []         # flickering torch and campfire glows
        self.chunks = {}
        self.attached = []
        self.parked = []         # chunks out of view but still holding their meshes (freed once far enough away)
        self.pending = None      # the chunk being built a few steps per frame (a chunk_steps generator)
        self.mines = []          # (x, z, quarter turns): surface caves with mineshafts (the badlands)
        self.encampments = []    # (x, z, quarter turns): the camps of the badlands people
        self.bars = []           # (x, z, quarter turns): saloons with a trader inside
        self.bar_bikes = set()   # bars whose parked motorcycles have been put out already
        self.mounts = []         # animals that live here and stay here (the desert's camels)
        self.pets = []           # wild friendly animals wandering here (tamed ones are Game.pets)
        self.spires = []         # (x, z, height, base radius, seed): giant hoodoos
        self.blocks = None       # the blocks you built here (each place keeps its own - see Game.travel)
        self.waypoints = []      # ...and its own compass waypoints
        self.pits = []           # (x, z, half size, floor level): square holes dug for underground halls
        self.market = None       # (x, z, quarter turns): the badlands' underground market
        self.market_traders = []     # (x, z, heading) where its traders stand (filled when it is built)
        self.market_shoppers = []    # ...and where shoppers browse its stalls
        self.market_rest = []        # ...and stop to chat by the fountain
        self.market_blocks = []      # pillars, fountain and fire: (x, z, radius) to walk round
        self.market_fountain = None  # where its fountain sprays
        self.market_smoke = None     # ...and where the food stall's stew pot steams
        self._plan()

    biome = "desert"
    empty = False                # True: no wandering creatures or sandworms (gangs, storms and the vulture still come)
    has_wreck = True             # the crashed caravan you start beside
    STRATA = ((0.93, 0.79, 0.55), (0.86, 0.70, 0.48), (0.95, 0.85, 0.64))     # rock layers (hoodoos)

    def ground_colour(self, x, z, height, rnd, near_oases, near_ruins):
        """The colour of the sand at a terrain vertex: golden dunes, green round oases, paler round ruins."""
        sand = (0.98, 0.84, 0.54)
        k = 0.86 + 0.018 * max(-6.0, min(10.0, height)) + rnd.uniform(-0.025, 0.025)
        c = (sand[0] * k, sand[1] * k, sand[2] * k * 0.95)
        for ox, oz in near_oases:
            d = math.hypot(x - ox, z - oz)
            if d < 22:
                c = mix(c, (0.52, 0.60, 0.30), smooth_step((22 - d) / 8) * 0.85)
                if d < 12:
                    c = mix(c, (0.55, 0.45, 0.32), smooth_step((12 - d) / 3))
        for rx, rz in near_ruins:
            d = math.hypot(x - rx, z - rz)
            if d < 20:
                c = mix(c, (0.86, 0.76, 0.62), smooth_step((20 - d) / 10) * 0.6)
        return c

    def scatter(self, props, rock, rnd, x, z):
        """One random thing lying about in the open: a rock, a cactus, old bones or a palm."""
        roll = rnd.random()
        if roll < 0.42:
            self.rock(props, rnd, x, z)
        elif roll < 0.72:
            self.cactus(props, rnd, x, z)
        elif roll < 0.84:
            self.bones(props, rnd, x, z)
        else:
            self.palm(props, rnd, x, z, rnd.uniform(5, 7))

    # ---- layout --------------------------------------------------------------
    def _plan(self):
        rnd = random.Random(self.seed)
        self._add_flat(0.0, 0.0, 52.0, 0.0)          # a wide clearing around the wreck to build a base in
        span = WORLD_HALF - 90
        for _ in range(4000):
            if len(self.ruins) >= 14:
                break
            x, z = rnd.uniform(-span, span), rnd.uniform(-span, span)
            if math.hypot(x, z) > 120 and all(math.hypot(x - a, z - b) > 150 for a, b in self.ruins):
                self.ruins.append((x, z))
                self._add_flat(x, z, 26.0, 0.0)
        a = rnd.uniform(0, 2 * math.pi)               # one oasis is always close to the start
        self.oases.append((math.cos(a) * 85, math.sin(a) * 85))
        for _ in range(4000):
            if len(self.oases) >= 5:
                break
            x, z = rnd.uniform(-span, span), rnd.uniform(-span, span)
            if (math.hypot(x, z) > 70 and all(math.hypot(x - a, z - b) > 130 for a, b in self.oases)
                    and all(math.hypot(x - a, z - b) > 70 for a, b in self.ruins)):
                self.oases.append((x, z))
        for x, z in self.oases:
            self._add_flat(x, z, 24.0, 2.0)
        self.sites = [(0.0, 0.0)] + self.ruins + self.oases
        for _ in range(4):
            x, z = self._find_spot(rnd, span, 150, 120)
            self.temples.append((x, z, rnd.randrange(4)))
            self._add_flat(x, z, 34.0, 0.0)
        for k in range(14):
            x, z = self._find_spot(rnd, span, 60, 80)
            kind = "bandits" if k % 3 == 1 else "cave"
            self.caves.append((x, z, rnd.randrange(4), kind, kind == "cave" and k % 2 == 0))
            self._add_flat(x, z, 26.0, 0.0)
        for _ in range(4):
            x, z = self._find_spot(rnd, span, 90, 70)
            self.balloons.append((x, z))
            self._add_flat(x, z, 14.0, 0.0)
        for _ in range(3):
            x, z = self._find_spot(rnd, span, 110, 110)
            self.villages.append((x, z, rnd.randrange(4)))
            self._add_flat(x, z, 38.0, 0.0)
        for _ in range(3):
            x, z = self._find_spot(rnd, span, 170, 130)
            self.pyramids.append((x, z, rnd.randrange(4)))
            self._add_flat(x, z, 46.0, 0.0)
        self.treasures = ([(x, z, ("ruin", i)) for i, (x, z) in enumerate(self.ruins)] +
                          [(x, z, ("temple", i)) for i, (x, z, _) in enumerate(self.temples)] +
                          [(x, z, ("pyramid", i)) for i, (x, z, _) in enumerate(self.pyramids)] +
                          [(x, z, ("village", i)) for i, (x, z, _) in enumerate(self.villages)] +
                          [(c[0], c[1], ("bandits", i)) for i, c in enumerate(self.caves) if c[3] == "bandits"] +
                          [(x, z, ("balloon", i)) for i, (x, z) in enumerate(self.balloons)])

    def _find_spot(self, rnd, span, from_start, gap):
        x, z = 0.0, 0.0
        for _ in range(5000):
            x, z = rnd.uniform(-span, span), rnd.uniform(-span, span)
            if math.hypot(x, z) > from_start and all(math.hypot(x - a, z - b) > gap for a, b in self.sites):
                break
        self.sites.append((x, z))
        return x, z

    def _add_flat(self, x, z, radius, depth):
        level = self.raw_height(x, z) - depth
        for cx in range(math.floor((x - radius) / FLAT_CELL), math.floor((x + radius) / FLAT_CELL) + 1):
            for cz in range(math.floor((z - radius) / FLAT_CELL), math.floor((z + radius) / FLAT_CELL) + 1):
                self.flats.setdefault((cx, cz), []).append((x, z, radius, level))

    @staticmethod
    def raw_height(x, z):
        h = 5.5 * math.sin(x * 0.021 + 1.3 * math.sin(z * 0.013)) * math.cos(z * 0.017 + 0.6 * math.sin(x * 0.011))
        ridge = 1 - abs(math.sin(x * 0.028 + z * 0.011 + 1.4 * math.sin(z * 0.019)))
        h += 6.0 * ridge * ridge
        h += 3.0 * math.sin(x * 0.0061 + 0.7) * math.sin(z * 0.0053 + 1.9)         # broad swells across the map
        h += 1.4 * math.sin(x * 0.08 + z * 0.05) + 0.8 * math.sin(z * 0.11 - x * 0.03)
        edge = max(abs(x), abs(z)) - (WORLD_HALF - 60)
        if edge > 0:                      # a ring of tall dunes marks the edge of the world
            h += 28.0 * smooth_step(edge / 35.0)
        return h

    def shaped_height(self, x, z):
        h = self.raw_height(x, z)
        for fx, fz, radius, level in self.flats.get((math.floor(x / FLAT_CELL), math.floor(z / FLAT_CELL)), ()):
            d = math.hypot(x - fx, z - fz)
            if d < radius:
                t = d / radius
                weight = 1.0 if t < 0.55 else 1.0 - smooth_step((t - 0.55) / 0.45)
                h += (level - h) * weight
        for px, pz, half, level in self.pits:      # sheer-sided: the hall's roof hides the edge
            if abs(x - px) < half and abs(z - pz) < half:
                return level
        return h

    @staticmethod
    def chunk_key(x, z):
        return math.floor(x / CHUNK), math.floor(z / CHUNK)

    def terrain_height(self, x, z):
        key = self.chunk_key(x, z)
        chunk = self.chunks.get(key)
        if chunk is None or not chunk.heights:
            return self.shaped_height(x, z)
        fx = (x - key[0] * CHUNK) / CELL
        fz = (z - key[1] * CHUNK) / CELL
        i = max(0, min(CHUNK_CELLS - 1, int(fx)))
        j = max(0, min(CHUNK_CELLS - 1, int(fz)))
        u, v = fx - i, fz - j
        hg = chunk.heights
        if u + v <= 1:
            return hg[i][j] + (hg[i + 1][j] - hg[i][j]) * u + (hg[i][j + 1] - hg[i][j]) * v
        h11 = hg[i + 1][j + 1]
        return h11 + (hg[i][j + 1] - h11) * (1 - u) + (hg[i + 1][j] - h11) * (1 - v)

    def low_ground(self, x, z, radius):
        """The lowest sand under a round footprint, so things standing on a dune slope sink into it on the
        uphill side instead of floating on the downhill side."""
        low = self.terrain_height(x, z)
        for k in range(8):
            a = k / 8 * 2 * math.pi
            low = min(low, self.terrain_height(x + math.cos(a) * radius, z + math.sin(a) * radius))
        return low

    def ground(self, x, z, feet=None):
        """Height to stand on: terrain, or a ruin platform under you that you can step onto."""
        h = self.terrain_height(x, z)
        for x0, x1, z0, z1, top in self.platforms:
            if x0 <= x <= x1 and z0 <= z <= z1 and top > h and (feet is None or top - feet <= 0.75):
                h = top
        return h

    def blocked_by_platform(self, x, z, feet):
        return any(x0 <= x <= x1 and z0 <= z <= z1 and top - feet > 0.75
                   for x0, x1, z0, z1, top in self.platforms)

    def free(self, x, z, gap):
        """True when (x, z) is clear of the camp and every structure."""
        if math.hypot(x, z) < 52:
            return False
        return all(math.hypot(x - a, z - b) > gap for a, b in self.sites)

    # ---- solid walls and roofs ---------------------------------------------------
    def add_solid(self, x0, y0, z0, x1, y1, z1):
        box = (x0, y0, z0, x1, y1, z1)
        for cx in range(math.floor(x0 / GRID), math.floor(x1 / GRID) + 1):
            for cz in range(math.floor(z0 / GRID), math.floor(z1 / GRID) + 1):
                self.solids.setdefault((cx, cz), []).append(box)

    def _boxes(self, x, z):
        return self.solids.get((math.floor(x / GRID), math.floor(z / GRID)), ())

    def solid_at(self, x, y, z):
        return any(b[0] <= x <= b[3] and b[1] <= y <= b[4] and b[2] <= z <= b[5] for b in self._boxes(x, z))

    def solid_blocks_body(self, x, z, feet, radius, height):
        for dx, dz in ((-radius, -radius), (radius, -radius), (-radius, radius), (radius, radius)):
            boxes = self._boxes(x + dx, z + dz)
            if boxes:
                for y in (feet + 0.72, feet + height * 0.55, feet + height - 0.05):
                    if any(b[0] <= x + dx <= b[3] and b[1] <= y <= b[4] and b[2] <= z + dz <= b[5] for b in boxes):
                        return True
        return False

    def solid_ground(self, x, z, feet, radius):
        """Top of the highest wall/floor under the body that it can step onto (or -inf)."""
        best = -1e9
        for dx, dz in ((0, 0), (-radius, -radius), (radius, -radius), (-radius, radius), (radius, radius)):
            px, pz = x + dx, z + dz
            for b in self._boxes(px, pz):
                if b[0] <= px <= b[3] and b[2] <= pz <= b[5] and best < b[4] <= feet + 0.75:
                    best = b[4]
        return best

    def covered(self, x, y, z):
        """Is there a roof somewhere above this point?"""
        return any(b[0] <= x <= b[3] and b[2] <= z <= b[5] and b[1] >= y for b in self._boxes(x, z))

    # ---- collision grid ------------------------------------------------------
    def add_obstacle(self, x, z, radius):
        reach = radius + 1.5
        for cx in range(math.floor((x - reach) / GRID), math.floor((x + reach) / GRID) + 1):
            for cz in range(math.floor((z - reach) / GRID), math.floor((z + reach) / GRID) + 1):
                self.grid.setdefault((cx, cz), []).append((x, z, radius))

    def push_out(self, x, z, body):
        """Slide a circle of radius `body` out of any obstacle it overlaps."""
        for ox, oz, radius in self.grid.get((math.floor(x / GRID), math.floor(z / GRID)), ()):
            dx, dz = x - ox, z - oz
            reach = radius + body
            d2 = dx * dx + dz * dz
            if d2 < reach * reach:
                d = math.sqrt(d2) or 0.001
                x, z = ox + dx / d * reach, oz + dz / d * reach
        return x, z

    # ---- streaming ---------------------------------------------------------------
    def stream(self, x, z, budget, slice_time=None):
        """Build missing chunks near (x, z) (nearest first), draw the near ones and drop the far ones.

        With slice_time, chunks are built a few steps at a time, spending at most that many seconds per call -
        call it every frame. Without it, up to `budget` whole chunks are built at once."""
        if slice_time is not None:
            self.build_slice(x, z, slice_time)
            budget = 0
        px, pz = self.chunk_key(x, z)
        radius = int(math.ceil(VIEW_DIST / CHUNK))
        wanted = []
        for cx in range(max(-CHUNK_RANGE, px - radius), min(CHUNK_RANGE - 1, px + radius) + 1):
            for cz in range(max(-CHUNK_RANGE, pz - radius), min(CHUNK_RANGE - 1, pz + radius) + 1):
                d = math.hypot((cx + 0.5) * CHUNK - x, (cz + 0.5) * CHUNK - z)
                if d < VIEW_DIST + CHUNK * 0.71:
                    wanted.append((d, (cx, cz)))
        wanted.sort()
        built = 0
        for d, key in wanted:
            chunk = self.chunks.get(key)
            if chunk is None or (chunk.unloaded and self.pending is None):
                if built >= budget:
                    continue
                if chunk is None:
                    chunk = self.build_chunk(key)
                else:                            # an unloaded chunk you need right now: rebuild it at once
                    chunk.unloaded = False
                    for _ in self.reload_steps(key):
                        pass
                built += 1
            if not chunk.ready:                  # still being built a few steps at a time
                continue
            if not chunk.attached and d < SHOW_DIST:     # (further out, all of it is lost in the fog anyway)
                chunk.static.reparentTo(self.static_root)
                chunk.fx.reparentTo(self.fx_root)
                chunk.attached = True
                self.attached.append(chunk)
        for chunk in self.attached[:]:
            d = math.hypot((chunk.key[0] + 0.5) * CHUNK - x, (chunk.key[1] + 0.5) * CHUNK - z)
            if d > SHOW_DIST + CHUNK * 0.35:
                chunk.static.detachNode()
                chunk.fx.detachNode()
                chunk.attached = False
                self.attached.remove(chunk)
                self.parked.append(chunk)
        for chunk in self.parked[:]:             # far behind you: free its heavy meshes (memory stays flat)
            if chunk.attached:
                self.parked.remove(chunk)
            elif math.hypot((chunk.key[0] + 0.5) * CHUNK - x, (chunk.key[1] + 0.5) * CHUNK - z) > UNLOAD_DIST:
                chunk.static.getChildren().detach()
                chunk.ready, chunk.unloaded = False, True
                self.parked.remove(chunk)

    def reload_steps(self, key):
        """Rebuild the meshes of a chunk that was unloaded, a step at a time. The build runs against throwaway
        copies of the world's lists and grids, so its chests, camps, colliders and so on (which were all kept)
        are not added a second time - only the new meshes are kept."""
        shadow = {}
        for name, value in self.__dict__.items():
            if isinstance(value, dict):
                shadow[name] = {k: list(v) if isinstance(v, list) else v for k, v in value.items()}
            elif isinstance(value, (list, set)):
                shadow[name] = type(value)(value)
        steps = self.chunk_steps(key)
        while True:
            real = dict(self.__dict__)
            self.__dict__.update(shadow)
            try:
                next(steps)
                done = False
            except StopIteration:
                done = True
            finally:
                self.__dict__.clear()
                self.__dict__.update(real)
            if done:
                break
            yield
        rebuilt, chunk = shadow["chunks"][key], self.chunks[key]
        rebuilt.static.getChildren().reparentTo(chunk.static)
        rebuilt.static.removeNode()
        rebuilt.fx.removeNode()
        chunk.ready, chunk.unloaded = True, False

    def nearest_missing(self, x, z):
        """The closest chunk within view that hasn't been started yet (or None)."""
        px, pz = self.chunk_key(x, z)
        radius = int(math.ceil(VIEW_DIST / CHUNK))
        best, best_d = None, VIEW_DIST + CHUNK * 0.71
        for cx in range(max(-CHUNK_RANGE, px - radius), min(CHUNK_RANGE - 1, px + radius) + 1):
            for cz in range(max(-CHUNK_RANGE, pz - radius), min(CHUNK_RANGE - 1, pz + radius) + 1):
                if (cx, cz) in self.chunks and not self.chunks[(cx, cz)].unloaded:
                    continue
                d = math.hypot((cx + 0.5) * CHUNK - x, (cz + 0.5) * CHUNK - z)
                if d < best_d:
                    best, best_d = (cx, cz), d
        return best

    def build_slice(self, x, z, slice_time):
        """Spend at most slice_time seconds building chunks, a small step at a time, nearest first."""
        deadline = time.perf_counter() + slice_time
        while time.perf_counter() < deadline:
            if self.pending is None:
                key = self.nearest_missing(x, z)
                if key is None:
                    return
                old = self.chunks.get(key)
                if old is not None:
                    old.unloaded = False         # (being rebuilt now - don't pick it again meanwhile)
                    self.pending = self.reload_steps(key)
                else:
                    self.pending = self.chunk_steps(key)
            try:
                next(self.pending)
            except StopIteration:
                self.pending = None

    def pause(self):
        """You've travelled to the other land: finish any half-built chunk and stop drawing this one.
        Everything here stays as it is for when you come back."""
        if self.pending is not None:
            for _ in self.pending:
                pass
            self.pending = None
        for chunk in self.attached:
            chunk.static.detachNode()
            chunk.fx.detachNode()
            chunk.attached = False
        self.attached = []

    def mine(self, mb, wood, chunk, mx, mz, turns):
        """A surface cave cut into a red mesa: a timbered mine tunnel with rails, lanterns and a minecart, opening
        into a chamber with a deep mineshaft - and a wooden headframe over a second shaft beside the entrance."""
        s = Placer(self, mb, mx, mz, self.terrain_height(mx, mz), turns)
        self._mine_mesa(s)
        self._mine_tunnel(s, chunk, wood)
        self._mine_shaft(s, wood, turns)
        self._headframe(s, wood, turns)

    MINE_TIMBER, MINE_IRON = (0.44, 0.29, 0.16), (0.30, 0.28, 0.27)

    @staticmethod
    def _mine_mesa(s):
        """The red mesa the mine is dug into, hollowed out by the tunnel and the chamber."""
        red, dark, pale = (0.70, 0.34, 0.21), (0.52, 0.25, 0.16), (0.88, 0.60, 0.40)
        soil = (0.36, 0.22, 0.15)
        top = 8.0
        # the mesa, hollowed out by the tunnel (x -2..2, z -14..10) and the chamber (x -6..6, z 10..20)
        s.box(-12, 0, -14, -2, top, 10, red)
        s.box(2, 0, -14, 12, top, 10, red)
        s.box(-2, 3.4, -14, 2, top, 10, red)
        s.box(-12, 0, 10, -6, top, 22, red)
        s.box(6, 0, 10, 12, top, 22, red)
        s.box(-6, 0, 20, 6, top, 22, red)
        s.box(-6, 5.0, 10, 6, top, 20, red)
        s.box(-10, top, -11, 10, top + 2.6, 20, pale)                               # banded, stepped top
        s.box(-6.5, top + 2.6, -6, 6.5, top + 4.4, 16, red)
        for y0 in (2.4, 5.6):                                                       # darker rock bands outside
            s.box(-12.08, y0, -14, -12, y0 + 0.6, 22, dark, solid=False)
            s.box(12, y0, -14, 12.08, y0 + 0.6, 22, dark, solid=False)
            s.box(-12, y0, 22, 12, y0 + 0.6, 22.08, dark, solid=False)
            for side in (-1, 1):
                s.box(side * 2, y0, -14.08, side * 12, y0 + 0.6, -14, dark, solid=False)
        s.box(-2, 0, -14, 2, 0.1, 10, soil, solid=False)                            # trodden dirt floors
        s.box(-6, 0, 10, 6, 0.1, 20, soil, solid=False)

    def _mine_tunnel(self, s, chunk, wood):
        """Timber sets and lanterns along the tunnel, rails on sleepers, and a heavy portal with a sign."""
        timber, iron = self.MINE_TIMBER, self.MINE_IRON
        for k in range(9):                       # timber sets holding up the roof, a lantern every third one
            z = -13.0 + k * 2.75
            for side in (-1, 1):
                s.box(side * 1.85 - 0.11, 0.1, z - 0.11, side * 1.85 + 0.11, 3.3, z + 0.11, timber, False, wood)
            s.box(-2, 3.12, z - 0.14, 2, 3.4, z + 0.14, timber, False, wood)
            if k % 3 == 1:
                self.torch(chunk, s.point(0, 2.85, z + 0.35), 1.6)
        self.torch(chunk, s.point(-5.4, 3.0, 15), 2.0)                               # and in the chamber
        # mine rails on sleepers, all the way to the chamber
        for side in (-1, 1):
            s.box(side * 0.55 - 0.04, 0.1, -14, side * 0.55 + 0.04, 0.2, 17, iron, False, wood)
        for k in range(38):
            z = -13.6 + k * 0.8
            s.box(-0.85, 0.1, z - 0.12, 0.85, 0.15, z + 0.12, timber, False, wood)
        # a heavy timber portal and a weathered sign over the entrance
        for side in (-1, 1):
            s.box(side * 2.0 - 0.2, 0, -14.4, side * 2.0 + 0.2, 3.8, -13.9, timber, True, wood)
        s.box(-2.6, 3.4, -14.5, 2.6, 4.0, -13.9, timber, False, wood)
        s.box(-1.2, 4.1, -14.46, 1.2, 4.7, -14.32, (0.58, 0.42, 0.26), False, wood)

    def _mine_shaft(self, s, wood, turns):
        """A minecart heaped with ore at the end of the rails, and the mineshaft in the chamber."""
        timber, iron = self.MINE_TIMBER, self.MINE_IRON
        s.box(-0.7, 0.45, 14.2, 0.7, 1.3, 15.8, (0.46, 0.25, 0.14), True, wood)
        s.box(-0.62, 1.12, 14.28, 0.62, 1.32, 15.72, (0.1, 0.08, 0.07), False, wood)
        s.ball(0, 1.32, 15.0, (1.1, 0.4, 1.3), (0.42, 0.36, 0.36), wood)
        for wz in (14.5, 15.5):
            for side in (-1, 1):
                wood.cylinder(s.point(side * 0.72, 0.32, wz), 0.26, 0.08, iron, 10, rot=(0, 90 * turns, 90))
        # the mineshaft: a black square hole with a timber collar, a railing round it and a windlass
        sx0, sx1, sz0, sz1 = 2.4, 4.8, 13.6, 16.4
        s.box(sx0, 0.11, sz0, sx1, 0.13, sz1, (0.01, 0.01, 0.01), False, wood)
        for a, b, c, d in ((sx0 - 0.25, sx1 + 0.25, sz0 - 0.25, sz0), (sx0 - 0.25, sx1 + 0.25, sz1, sz1 + 0.25),
                           (sx0 - 0.25, sx0, sz0, sz1), (sx1, sx1 + 0.25, sz0, sz1)):
            s.box(a, 0.0, c, b, 0.25, d, timber, False, wood)                         # collar
            s.box(a, 0.9, c, b, 1.0, d, timber, True, wood)                           # railing (keeps you out)
        for cx_, cz_ in ((sx0 - 0.12, sz0 - 0.12), (sx1 + 0.12, sz0 - 0.12), (sx0 - 0.12, sz1 + 0.12),
                         (sx1 + 0.12, sz1 + 0.12)):
            s.box(cx_ - 0.08, 0, cz_ - 0.08, cx_ + 0.08, 1.0, cz_ + 0.08, timber, True, wood)
        self.add_solid(*self._solid_span(s, sx0 - 0.25, sz0 - 0.25, sx1 + 0.25, sz1 + 0.25, 1.0))
        for side in (sx0 - 0.1, sx1 + 0.1):                                          # windlass over the hole
            s.box(side - 0.07, 1.0, 14.9, side + 0.07, 2.3, 15.1, timber, False, wood)
        wood.tube(s.point(sx0 - 0.1, 2.15, 15.0), s.point(sx1 + 0.1, 2.15, 15.0), 0.12, 0.12, timber, 8)
        wood.tube(s.point(3.6, 2.05, 15.0), s.point(3.6, 0.0, 15.0), 0.02, 0.02, (0.7, 0.62, 0.45), 4)   # rope

    def _headframe(self, s, wood, turns):
        """Outside: a wooden headframe tower over a second shaft, its big wheel at the top."""
        timber, iron = self.MINE_TIMBER, self.MINE_IRON
        hx, hz = 8.0, -20.0
        s.box(hx - 1.1, 0.03, hz - 1.1, hx + 1.1, 0.05, hz + 1.1, (0.01, 0.01, 0.01), False, wood)
        posts = []
        for px, pz in ((-1, -1), (1, -1), (1, 1), (-1, 1)):
            foot = s.point(hx + px * 1.7, 0.0, hz + pz * 1.7)
            head = s.point(hx + px * 0.55, 7.0, hz + pz * 0.55)
            wood.tube(foot, head, 0.13, 0.1, timber, 6)
            posts.append((foot, head))
            self.add_obstacle(foot[0], foot[2], 0.25)
        for t in (0.3, 0.62, 1.0):                                                   # cross braces
            ring = [tuple(f[i] + (h[i] - f[i]) * t for i in range(3)) for f, h in posts]
            for a, b in zip(ring, ring[1:] + ring[:1]):
                wood.tube(a, b, 0.07, 0.07, timber, 5)
        wood.box(s.point(hx, 7.1, hz), (1.6, 0.15, 1.6), timber)                    # platform
        wheel = s.point(hx, 7.9, hz)
        wood.cylinder((wheel[0], wheel[1], wheel[2]), 0.85, 0.12, iron, 16, rot=(0, 90 * turns, 90))
        wood.tube(wheel, s.point(hx, 0.05, hz), 0.025, 0.025, (0.6, 0.55, 0.45), 4)   # cable into the shaft
        self.add_obstacle(*s.point(hx, 0, hz)[::2], 1.3)                             # don't fall in

    def hoodoo(self, mb, rnd, x, z, height, base_r):
        """A giant hoodoo: a towering, knobbly spire of soft banded rock that the wind wore down around a
        hard cap stone balanced on its top."""
        g = self.low_ground(x, z, base_r)
        parts = rnd.randint(6, 10)
        y = g - base_r * 0.2
        piece = (height + base_r * 0.2) / parts
        wobble = rnd.uniform(0, 6)
        r = base_r
        for k in range(parts):
            t = k / parts
            r = base_r * (1.0 - 0.55 * t) * (0.8 + 0.26 * math.sin(k * 1.9 + wobble))     # bulges and waists
            col = self.STRATA[(k + rnd.randrange(2)) % len(self.STRATA)]
            mb.cylinder((x, y, z), r, piece, col, 16, r1=r * 0.86)
            mb.ball((x, y + piece, z), (r * 1.8, piece * 0.45, r * 1.8), col)
            y += piece
        for k in range(5):                                    # fallen chunks piled around its foot
            a = rnd.uniform(0, 2 * math.pi)
            size = base_r * rnd.uniform(0.15, 0.3)
            data, heights = rnd.choice(BOULDERS)
            bx, bz = x + math.cos(a) * base_r * 1.15, z + math.sin(a) * base_r * 1.15
            mb.add_shaded(data, self.STRATA[k % len(self.STRATA)], [0.72 + 0.4 * (hh + 0.5) for hh in heights],
                          euler(0, rnd.uniform(0, 360), 0), (size * 1.4, size, size * 1.3),
                          (bx, self.low_ground(bx, bz, size * 0.6) + size * 0.2, bz))
        data, heights = rnd.choice(BOULDERS)                  # the dark, hard cap stone
        cap = rnd.uniform(1.7, 2.4) * max(r, 2.0)
        mb.add_shaded(data, (0.46, 0.32, 0.26), [0.75 + 0.35 * (hh + 0.5) for hh in heights],
                      euler(rnd.uniform(-8, 8), rnd.uniform(0, 360), 0),
                      (cap * 1.3, cap * 0.5, cap * 1.2), (x + rnd.uniform(-1, 1), y + cap * 0.1, z))
        self.add_obstacle(x, z, base_r * 0.95)

    def encampment(self, mb, chunk, ex, ez, turns):
        """A camp of the badlands people: painted hide lodges round a fire, a drying rack and their horses."""
        g = self.terrain_height(ex, ez)
        s = Placer(self, mb, ex, ez, g, turns)
        hide, pole = (0.90, 0.83, 0.68), (0.46, 0.32, 0.18)
        paints = ((0.70, 0.18, 0.14), (0.16, 0.32, 0.60), (0.12, 0.10, 0.09), (0.90, 0.62, 0.16))
        for k in range(5):                                    # lodges in a ring, doors facing the fire
            a = k / 5 * 2 * math.pi + 0.3
            lx, lz = math.cos(a) * 12, math.sin(a) * 12
            base = s.point(lx, 0, lz)
            apex = s.point(lx, 6.6, lz)
            mb.tube(base, apex, 2.6, 0.12, hide, 16)                            # the hide cover
            paint = paints[k % len(paints)]
            mb.cylinder(s.point(lx, 0.5, lz), 2.42, 0.45, paint, 16, r1=2.25)   # a painted band low down
            mb.cylinder(s.point(lx, 4.6, lz), 0.83, 0.35, paint, 16, r1=0.75)   # ...and one up high
            for p in range(5):                                                  # poles crossing at the top
                b = p / 5 * 2 * math.pi
                mb.tube(s.point(lx + math.cos(b) * 0.25, 5.9, lz + math.sin(b) * 0.25),
                        s.point(lx - math.cos(b) * 0.55, 7.6, lz - math.sin(b) * 0.55), 0.05, 0.03, pole, 4)
            door = s.point(lx - math.cos(a) * 2.25, 0.9, lz - math.sin(a) * 2.25)
            mb.ball(door, (0.9, 1.6, 0.9), (0.24, 0.17, 0.12))                  # the doorway, facing in
            self.add_obstacle(base[0], base[2], 2.5)
        fire = s.point(0, 0, 0)                               # the fire ring in the middle
        for k in range(10):
            a = k / 10 * 2 * math.pi
            mb.ball((fire[0] + math.cos(a) * 1.2, fire[1] + 0.1, fire[2] + math.sin(a) * 1.2), 0.35,
                    (0.5, 0.45, 0.42))
        for k in range(3):
            a = k / 3 * math.pi
            mb.tube((fire[0] + math.cos(a) * 0.8, fire[1] + 0.15, fire[2] + math.sin(a) * 0.8),
                    (fire[0] - math.cos(a) * 0.8, fire[1] + 0.15, fire[2] - math.sin(a) * 0.8), 0.1, 0.1,
                    (0.3, 0.2, 0.12), 6)
        self.torch(chunk, (fire[0], fire[1] + 0.6, fire[2]), 3.2)
        self.add_obstacle(fire[0], fire[2], 1.3)
        for side in (-1, 1):                                  # a drying rack with hides
            s.box(side * 2.0 - 0.07, 0, -19.07, side * 2.0 + 0.07, 2.2, -18.93, pole, False)
        s.box(-2.2, 2.1, -19.06, 2.2, 2.2, -18.94, pole, False)
        for k, col in enumerate(((0.62, 0.45, 0.30), (0.78, 0.62, 0.44), (0.55, 0.38, 0.25))):
            s.box(-1.6 + k * 1.1, 1.0, -19.02, -0.8 + k * 1.1, 2.08, -18.98, col, False)
        # a hitching rail - its horses are real, rideable mounts (see Game.place_camp_horses)
        s.box(14.0, 1.0, 4.4, 20.0, 1.1, 4.55, pole, False)
        for px in (14.2, 19.8):
            s.box(px - 0.07, 0, 4.4, px + 0.07, 1.15, 4.55, pole, True)

    # where the trader stands behind the counter, and where motorcycles are parked out front (local coords)
    BAR_TRADER = (0.0, 3.9)
    BAR_PARKING = ((-5.5, -9.5), (-3.0, -9.8), (4.0, -9.6))

    def bar(self, mb, props, chunk, bx, bz, turns):
        """A wooden saloon: a tall false front with a sign, a shady porch with a hitching rail, swinging doors
        and inside a long counter (the trader stands behind it), shelves of bottles, stools and tables."""
        g = self.terrain_height(bx, bz)
        s = Placer(self, mb, bx, bz, g, turns)
        trim, dark, glass = (0.62, 0.42, 0.26), (0.30, 0.20, 0.13), (0.95, 0.78, 0.40)
        s.box(-7.2, 0, -5.2, 7.2, 0.25, 5.2, trim)                              # floorboards
        s.box(-7.2, 0.25, 5.0, 7.2, 4.6, 5.3, trim)                              # back wall
        s.box(-7.3, 0.25, -5.2, -7.0, 4.6, 5.3, trim)                            # side walls
        s.box(7.0, 0.25, -5.2, 7.3, 4.6, 5.3, trim)
        s.box(-7.3, 0.25, -5.3, -1.3, 4.6, -5.0, trim)                           # front wall with a doorway
        s.box(1.3, 0.25, -5.3, 7.3, 4.6, -5.0, trim)
        s.box(-1.3, 3.0, -5.3, 1.3, 4.6, -5.0, trim)
        s.box(-7.6, 4.6, -5.6, 7.6, 4.9, 5.6, dark)                              # roof
        s.box(-7.3, 4.9, -5.4, 7.3, 7.2, -5.1, trim)                             # the tall false front
        s.box(-3.6, 5.5, -5.52, 3.6, 6.8, -5.4, (0.86, 0.78, 0.60), False, props)   # sign board
        for x in (-2.0, 0.0, 2.0):                                               # three big painted letters
            s.box(x - 0.45, 5.75, -5.56, x + 0.45, 6.55, -5.5, (0.55, 0.12, 0.08), False, props)
        s.box(-7.6, 3.2, -9.0, 7.6, 3.4, -5.3, dark)                             # porch roof
        for x in (-7.2, -2.4, 2.4, 7.2):                                         # porch posts
            s.box(x - 0.12, 0.25, -8.9, x + 0.12, 3.2, -8.6, trim)
        s.box(-7.6, 0, -9.0, 7.6, 0.25, -5.2, trim, False)                       # porch boards
        s.box(-7.0, 0.95, -8.85, -2.6, 1.05, -8.7, dark, False)                  # hitching rail
        for side in (-1, 1):                                                     # swinging half-doors
            s.box(side * 1.25, 0.9, -5.15, side * 0.08, 2.2, -5.1, dark, False)
        for x in (-4.6, 4.6):                                                    # windows with lamplight behind
            s.box(x - 1.0, 1.4, -5.32, x + 1.0, 2.6, -5.28, glass, False, props)
        # inside: the counter, a shelf of bottles behind it, stools and tables
        s.box(-5.0, 0.25, 2.5, 5.0, 1.3, 3.1, trim)                              # counter
        s.box(-5.1, 1.3, 2.4, 5.1, 1.42, 3.2, dark, False)                       # its dark top
        s.box(-5.0, 1.8, 4.75, 5.0, 1.88, 5.0, dark, False)                      # shelves
        s.box(-5.0, 2.6, 4.75, 5.0, 2.68, 5.0, dark, False)
        bottles = ((0.25, 0.45, 0.2), (0.55, 0.15, 0.1), (0.75, 0.55, 0.2), (0.2, 0.3, 0.55), (0.85, 0.85, 0.8))
        for k in range(16):
            x = -4.6 + k * 0.6
            y = 1.88 if k % 2 else 2.68
            props.cylinder(s.point(x, y, 4.87), 0.09, 0.42, bottles[k % len(bottles)], 6)
            props.cylinder(s.point(x, y + 0.42, 4.87), 0.035, 0.14, bottles[k % len(bottles)], 5)
        for x in (-3.5, -1.5, 1.5, 3.5):                                         # bar stools
            s.column(x, 1.7, 0.25, 0.75, 0.22, dark, props)
        for tx, tz in ((-4.5, -1.8), (4.5, -1.8)):                               # tables with chairs
            s.column(tx, tz, 0.25, 0.85, 0.12, dark, props)
            s.box(tx - 0.8, 1.05, tz - 0.8, tx + 0.8, 1.12, tz + 0.8, trim, False)
            for cx, cz in ((-1.2, 0.0), (1.2, 0.0)):
                s.box(tx + cx - 0.3, 0.25, tz + cz - 0.3, tx + cx + 0.3, 0.7, tz + cz + 0.3, dark, True, props)
        self.torch(chunk, s.point(-4.5, 2.2, -1.8), 1.8)                          # lamps
        self.torch(chunk, s.point(4.5, 2.2, -1.8), 1.8)
        self.torch(chunk, s.point(0.0, 3.6, 3.0), 2.0)

    def market_hall(self, rock, wood, props, chunk, mx, mz, turns):
        """The Great Market: a huge pillared hall dug under the badlands. A stairway leads down from a hole in
        the rock plaza; inside, lantern-lit stalls with bright awnings, traders, shoppers and a fountain."""
        g = self.raw_height(mx, mz)                       # the ground level before the pit was dug
        s = Placer(self, rock, mx, mz, g, turns)
        self._market_shell(s, wood, props, chunk)
        self._market_pillars(s, rock, chunk)
        self._market_fountain(s, props, chunk)
        self._market_stalls(s, wood, props, chunk, g)

    MARKET_STONE, MARKET_DARK = (0.66, 0.36, 0.24), (0.42, 0.24, 0.16)
    AWNINGS = ((0.78, 0.16, 0.12), (0.16, 0.36, 0.70), (0.92, 0.70, 0.16), (0.20, 0.55, 0.35),
               (0.50, 0.22, 0.55), (0.90, 0.45, 0.15))

    def _market_shell(self, s, wood, props, chunk):
        """The hall itself: tiled floor, walls, the rock roof with its stairwell, the arch and the banners."""
        half, depth = MARKET_HALF, MARKET_DEPTH
        reach = half + 6.0
        stone, dark, tile = self.MARKET_STONE, self.MARKET_DARK, (0.70, 0.55, 0.40)
        s.box(-half, -depth - 0.3, -half, half, -depth + 0.05, half, tile, False)           # tiled floor
        for k in range(0, int(half * 2) // 4):                                               # darker tile bands
            lz = -half + 2 + k * 4
            s.box(-half, -depth + 0.05, lz, half, -depth + 0.07, lz + 0.4, mix(tile, dark, 0.5), False, props)
        s.box(half, -depth - 0.5, -half - 2, half + 2, -1.2, half + 2, stone)               # walls
        s.box(-half - 2, -depth - 0.5, -half - 2, -half, -1.2, half + 2, stone)
        s.box(-half, -depth - 0.5, half, half, -1.2, half + 2, stone)
        s.box(-half, -depth - 0.5, -half - 2, half, -1.2, -half, stone)
        hole_x0, hole_x1, hole_z = -12.0, -3.0, -half + 3.5    # the stairwell opening in the roof
        s.box(-reach, -1.2, hole_z, reach, 0.3, reach, dark)                                 # the rock roof
        s.box(-reach, -1.2, -reach, hole_x0, 0.3, hole_z, dark)
        s.box(hole_x1, -1.2, -reach, reach, 0.3, hole_z, dark)
        s.box(hole_x0, -1.2, -reach, hole_x1, 0.3, -half, dark)
        for k in range(20):                                                                  # the stairway down
            top = -0.2 - 0.5 * k
            s.box(hole_x0 + k, -depth, -half, hole_x0 + k + 1, max(top, -depth + 0.05), hole_z, stone)
        for x in (hole_x0 - 0.4, hole_x1 + 0.4):                                             # the entrance arch
            s.box(x - 0.4, 0.3, -half - 0.6, x + 0.4, 5.0, -half + 0.2, stone)
        s.box(hole_x0 - 0.9, 5.0, -half - 0.7, hole_x1 + 0.9, 5.8, -half + 0.3, stone)
        s.box(hole_x0 + 0.5, 3.8, -half - 0.75, hole_x1 - 0.5, 4.9, -half - 0.65, (0.75, 0.16, 0.12), False, props)
        for x in (hole_x0 - 0.4, hole_x1 + 0.4):
            self.torch(chunk, s.point(x, 4.2, -half - 1.0), 2.0)
        for k, (lx, lz) in enumerate(((-reach + 1, -reach + 1), (reach - 1, -reach + 1), (-reach + 1, reach - 1),
                                      (reach - 1, reach - 1))):                              # banners on the roof
            s.box(lx - 0.15, 0.3, lz - 0.15, lx + 0.15, 9.0, lz + 0.15, dark, True, wood)
            s.box(lx + 0.15, 6.0, lz - 0.05, lx + 2.6, 8.8, lz + 0.05, self.AWNINGS[k], False, props)

    def _market_pillars(self, s, rock, chunk):
        """Six great pillars holding up the roof, each with lanterns."""
        depth, stone, dark = MARKET_DEPTH, self.MARKET_STONE, self.MARKET_DARK
        self.market_blocks = []                       # (x, z, radius): what strolling shoppers walk round
        for lx in (-11.0, 0.0, 11.0):                                                        # pillars
            for lz in (-6.0, 6.0):
                s.column(lx, lz, -depth, depth - 1.2, 0.7, stone, rock)
                px, _, pz = s.point(lx, 0, lz)
                self.market_blocks.append((px, pz, 1.3))
                s.box(lx - 1.0, -2.0, lz - 1.0, lx + 1.0, -1.2, lz + 1.0, dark, False)       # capitals
                for side in (-1, 1):
                    self.torch(chunk, s.point(lx + side * 0.9, -depth + 3.4, lz), 1.6)

    def _market_fountain(self, s, props, chunk):
        """The fountain in the middle (you can drink from it), with spots round it where shoppers stop to chat."""
        stone = self.MARKET_STONE
        centre = s.point(0, -MARKET_DEPTH, 0)
        props.cylinder(centre, 2.9, 0.7, stone, 20)
        props.cylinder((centre[0], centre[1] + 0.7, centre[2]), 0.35, 1.6, stone, 10)
        props.cylinder((centre[0], centre[1] + 2.3, centre[2]), 0.9, 0.25, stone, 14)
        self.add_obstacle(centre[0], centre[2], 2.9)
        water = MeshBuilder()
        water.add(cylinder_data(24, 2.6, 2.6, 0.12), (0.32, 0.66, 0.84, 0.85))
        pool = alpha_blend(glowing(water.node(chunk.fx), fog=True))
        pool.setPos(centre[0], centre[1] + 0.6, centre[2])
        pool.setDepthWrite(False)
        self.springs.append((centre[0], centre[2], 3.6))
        self.market_blocks.append((centre[0], centre[2], 3.6))
        self.market_fountain = (centre[0], centre[1] + 2.5, centre[2])
        self.market_rest = []                         # spots round the fountain where shoppers stop to chat
        for k in range(6):
            a = k / 6 * 2 * math.pi
            x, z = centre[0] + math.cos(a) * 4.4, centre[2] + math.sin(a) * 4.4
            self.market_rest.append((x, z, math.degrees(math.atan2(centre[0] - x, centre[2] - z))))

    def _market_stalls(self, s, wood, props, chunk, g):
        """Eight stalls round the walls, their fronts facing into the hall - one of them a food stall."""
        half, depth, awnings = MARKET_HALF, MARKET_DEPTH, self.AWNINGS
        self.market_traders, self.market_shoppers = [], []
        spots = ((-14.0, half - 4.0), (0.0, half - 4.0), (14.0, half - 4.0), (half - 4.0, -6.0), (half - 4.0, 8.0),
                 (-half + 4.0, -6.0), (-half + 4.0, 8.0), (8.0, -half + 6.0))
        for k, (lx, lz) in enumerate(spots):
            wx, _, wz = s.point(lx, 0, lz)
            ox, oz = s.point(0, 0, 0)[0], s.point(0, 0, 0)[2]
            stall = min((Placer(self, wood, wx, wz, g - depth, q) for q in range(4)),
                        key=lambda p: math.hypot(p.point(0, 0, -5)[0] - ox, p.point(0, 0, -5)[2] - oz))
            self.stall(stall, props, chunk, awnings[k % len(awnings)], k)
            if k == 3:                                             # a food stall: a stew pot over a fire beside it
                self.stew_pot(stall, props, chunk)
            tx, _, tz = stall.point(0, 0, 0.7)
            fx, _, fz = stall.point(0, 0, -3)
            self.market_traders.append((tx, tz, math.degrees(math.atan2(fx - tx, fz - tz))))   # its trader
            for side in (-1, 1):
                cx, _, cz = stall.point(side * 1.1, 0, -2.4)
                bx, _, bz = stall.point(side * 1.1, 0, 0)
                self.market_shoppers.append((cx, cz, math.degrees(math.atan2(bx - cx, bz - cz))))

    def stew_pot(self, stall, props, chunk):
        """Beside the food stall: a stew pot on a tripod over a small fire in a ring of hearth stones."""
        fire = stall.point(3.3, 0.05, -0.4)
        self.campfire(chunk, fire, 0.4)
        for n in range(6):
            a = n / 6 * 2 * math.pi
            props.ball((fire[0] + math.cos(a) * 0.55, fire[1] + 0.08, fire[2] + math.sin(a) * 0.55),
                       (0.22, 0.16, 0.22), (0.35, 0.3, 0.28))
        props.cylinder((fire[0], fire[1] + 0.75, fire[2]), 0.42, 0.45, (0.18, 0.16, 0.15), 10, r1=0.36)
        props.cylinder((fire[0], fire[1] + 1.18, fire[2]), 0.37, 0.03, (0.55, 0.42, 0.25), 10)   # stew
        for side in (-1, 1):
            leg = stall.point(3.3 + side * 0.7, 0, -0.4)
            top = stall.point(3.3, 1.7, -0.4)
            props.tube(leg, top, 0.04, 0.04, (0.2, 0.18, 0.16), 4)
        self.market_smoke = (fire[0], fire[1] + 1.25, fire[2])
        self.market_blocks.append((fire[0], fire[2], 1.0))

    def stall(self, s, props, chunk, cloth, seed):
        """A market stall (front towards local -z): a counter of goods under a bright awning."""
        rnd = random.Random(seed)
        wood, dark = (0.56, 0.38, 0.22), (0.34, 0.22, 0.13)
        s.box(-2.0, 0, -0.9, 2.0, 1.05, -0.35, wood)                                    # counter
        s.box(-2.1, 1.05, -0.95, 2.1, 1.12, -0.3, dark, False)
        s.box(-2.0, 0, 1.7, 2.0, 1.4, 2.2, wood)                                         # back shelf
        for px, pz in ((-2.3, -1.3), (2.3, -1.3), (-2.3, 2.3), (2.3, 2.3)):              # posts
            s.box(px - 0.08, 0, pz - 0.08, px + 0.08, 3.0, pz + 0.08, dark, False)
        s.box(-2.6, 3.0, -1.9, 2.6, 3.12, 2.6, cloth, False, props)                       # the awning
        for k in range(7):                                                                # its scalloped edge
            s.box(-2.6 + k * 0.75, 2.7, -1.92, -2.25 + k * 0.75, 3.0, -1.88, mix(cloth, (1, 1, 1), 0.35),
                  False, props)
        s.box(-1.8, 0.0, -3.4, 1.8, 0.04, -1.3, mix(cloth, (0.2, 0.1, 0.05), 0.4), False, props)   # a rug
        goods = ((0.85, 0.35, 0.10), (0.95, 0.80, 0.25), (0.45, 0.60, 0.25), (0.60, 0.20, 0.15),
                 (0.82, 0.78, 0.70), (0.30, 0.45, 0.70))
        for k in range(6):                                                                # spice heaps and pots
            x = -1.6 + k * 0.64
            col = goods[rnd.randrange(len(goods))]
            if k % 2:
                props.cylinder(s.point(x, 1.12, -0.62), 0.2, 0.38, col, 8, r1=0.14)
            else:
                s.ball(x, 1.17, -0.62, (0.42, 0.22, 0.42), col, props)
        for k in range(5):
            s.ball(-1.6 + k * 0.8, 1.55, 1.95, (0.35, 0.35, 0.35), goods[rnd.randrange(len(goods))], props)
        self.torch(chunk, s.point(0, 2.6, -1.3), 1.3)

    @staticmethod
    def _solid_span(s, lx0, lz0, lx1, lz1, height):
        """A collision box (world coordinates) covering a local rectangle of a structure."""
        ax, ay, az = s.point(lx0, 0, lz0)
        bx, by, bz = s.point(lx1, height, lz1)
        return min(ax, bx), min(ay, by), min(az, bz), max(ax, bx), max(ay, by), max(az, bz)

    def build_chunk(self, key):
        """Build a whole chunk right now (at the start, or when something needs it this instant)."""
        for _ in self.chunk_steps(key):
            pass
        return self.chunks[key]

    def chunk_steps(self, key):
        """Build a chunk one small step at a time (a generator): while you ride, the streamer spends only a
        few milliseconds of each frame on it, so the game never stutters while new ground appears."""
        chunk = Chunk(key)
        self.chunks[key] = chunk
        x0, z0 = key[0] * CHUNK, key[1] * CHUNK
        n = CHUNK_CELLS
        h = [[self.shaped_height(x0 + (i - 1) * CELL, z0 + (j - 1) * CELL) for j in range(n + 3)] for i in range(n + 3)]
        chunk.heights = [row[1:n + 2] for row in h[1:n + 2]]
        yield
        rnd = random.Random(hash((self.seed, key[0], key[1])))
        cx, cz = x0 + CHUNK / 2, z0 + CHUNK / 2
        near_oases = [o for o in self.oases if abs(o[0] - cx) < 60 and abs(o[1] - cz) < 60]
        near_ruins = [r for r in self.ruins if abs(r[0] - cx) < 55 and abs(r[1] - cz) < 55]
        vertices, cols, uvs, norms, tris = [], [], [], [], []
        for j in range(n + 1):
            for i in range(n + 1):
                x, z = x0 + i * CELL, z0 + j * CELL
                height = h[i + 1][j + 1]
                vertices.append((x, height, z))
                uvs.append((x / 7.0, z / 7.0))
                hx = (h[i + 2][j + 1] - h[i][j + 1]) / (2 * CELL)
                hz = (h[i + 1][j + 2] - h[i + 1][j]) / (2 * CELL)
                n_len = math.sqrt(hx * hx + 1 + hz * hz)
                norms.append((-hx / n_len, 1 / n_len, -hz / n_len))
                c = self.ground_colour(x, z, height, rnd, near_oases, near_ruins)
                cols.append((min(1.0, c[0]), min(1.0, c[1]), min(1.0, c[2]), 1.0))
        row = n + 1
        for j in range(n):
            for i in range(n):
                a = j * row + i
                tris += [a, a + 1, a + row, a + 1, a + row + 1, a + row]       # facing up, so the sun lights it
        terrain = bake_mesh(vertices, norms, cols, uvs, tris, "terrain")
        terrain.reparentTo(chunk.static)
        terrain.setTexture(self.textures.sand, 1)
        terrain.setTwoSided(True)
        yield
        props, stone, rock, wood = MeshBuilder(), MeshBuilder(), MeshBuilder(), MeshBuilder()
        for _ in range(rnd.randint(4, 9)):
            x, z = x0 + rnd.uniform(1, CHUNK - 1), z0 + rnd.uniform(1, CHUNK - 1)
            if not self.free(x, z, 28) or max(abs(x), abs(z)) > WORLD_HALF - 60:
                continue
            self.scatter(props, rock, rnd, x, z)
            yield
        for mx, mz, turns in self.mines:
            if self.chunk_key(mx, mz) == key:
                self.mine(rock, props, chunk, mx, mz, turns)
                yield
        for sx, sz, height, radius, seed in self.spires:
            if self.chunk_key(sx, sz) == key:
                self.hoodoo(rock, random.Random(seed), sx, sz, height, radius)
                yield
        for ex, ez, turns in self.encampments:
            if self.chunk_key(ex, ez) == key:
                self.encampment(props, chunk, ex, ez, turns)
                yield
        for bx, bz, turns in self.bars:
            if self.chunk_key(bx, bz) == key:
                self.bar(wood, props, chunk, bx, bz, turns)
                yield
        if self.market is not None and self.chunk_key(self.market[0], self.market[1]) == key:
            self.market_hall(rock, wood, props, chunk, *self.market)
            yield
        for index, (rx, rz) in enumerate(self.ruins):
            if self.chunk_key(rx, rz) == key:
                self.ruin(stone, chunk, rnd, index, rx, rz)
                yield
        for ox, oz in self.oases:
            if self.chunk_key(ox, oz) == key:
                self.oasis(props, chunk, rnd, ox, oz)
                yield
        for index, (tx, tz, turns) in enumerate(self.temples):
            if self.chunk_key(tx, tz) == key:
                self.temple(stone, chunk, index, tx, tz, turns)
                yield
        for index, (cx_, cz_, turns, kind, spring) in enumerate(self.caves):
            if self.chunk_key(cx_, cz_) == key:
                self.cave(rock, chunk, rnd, index, cx_, cz_, turns, kind, spring)
                yield
        for index, (bx, bz) in enumerate(self.balloons):
            if self.chunk_key(bx, bz) == key:
                self.balloon(chunk, index, bx, bz)
                yield
        for index, (vx, vz, turns) in enumerate(self.villages):
            if self.chunk_key(vx, vz) == key:
                self.village(stone, props, chunk, rnd, index, vx, vz, turns)
                yield
        for index, (px, pz, turns) in enumerate(self.pyramids):
            if self.chunk_key(px, pz) == key:
                self.pyramid(stone, chunk, index, px, pz, turns)
                yield
        if self.has_wreck and self.chunk_key(*CAMP_POS) == key:
            self.camp(props, chunk, rnd)
        for _ in range(2):
            roll = rnd.random()
            kind = "water" if roll < 0.14 else "ammo" if roll < 0.19 else "bottle" if roll < 0.205 else None
            x, z = x0 + rnd.uniform(4, CHUNK - 4), z0 + rnd.uniform(4, CHUNK - 4)
            if kind and self.free(x, z, 30) and max(abs(x), abs(z)) < LIMIT:
                y = self.terrain_height(x, z) + 0.6
                node = pickup_node(kind, chunk.fx, self.textures)
                node.setPos(x, y, z)
                chunk.pickups.append(Pickup(kind, node, x, y, z))
        yield
        if props.vertices:
            props.node(chunk.static)
            yield
        if stone.vertices:
            stone.node(chunk.static, self.textures.stone)
            yield
        if rock.vertices:
            rock.node(chunk.static, self.textures.rock)
        if wood.vertices:
            yield
            wood.node(chunk.static, self.textures.planks)
        chunk.ready = True

    # ---- props ------------------------------------------------------------------
    def palm(self, mb, rnd, x, z, height=None):
        g = self.terrain_height(x, z)
        segments = 7
        seg_len = (height or rnd.uniform(6.5, 9.5)) / segments
        yaw = rnd.uniform(0, 2 * math.pi)
        lean = rnd.uniform(0.15, 0.45)
        p = (x, g - 0.3, z)
        for k in range(segments):
            tilt = lean * (k + 1) / segments
            q = (p[0] + math.sin(tilt) * math.cos(yaw) * seg_len, p[1] + math.cos(tilt) * seg_len,
                 p[2] + math.sin(tilt) * math.sin(yaw) * seg_len)
            shade = 0.85 + 0.15 * (k % 2)
            mb.tube(p, q, 0.42 - k * 0.03, 0.39 - k * 0.03, (0.52 * shade, 0.36 * shade, 0.20 * shade), 7)
            p = q
        top = p
        for k in range(9):
            a = 2 * math.pi * k / 9 + rnd.uniform(-0.2, 0.2)
            reach = rnd.uniform(3.2, 4.4)
            mid = (top[0] + math.cos(a) * reach * 0.55, top[1] + 0.9, top[2] + math.sin(a) * reach * 0.55)
            tip = (top[0] + math.cos(a) * reach, top[1] - rnd.uniform(0.8, 1.8), top[2] + math.sin(a) * reach)
            leaf = (0.26 + rnd.uniform(0, 0.08), 0.55 + rnd.uniform(0, 0.1), 0.18)
            mb.slab(top, mid, 0.95, 0.1, leaf)
            mb.slab(mid, tip, 0.75, 0.1, mix(leaf, (0, 0, 0), 0.1))
        for k in range(3):
            a = 2 * math.pi * k / 3
            mb.ball((top[0] + math.cos(a) * 0.4, top[1] - 0.35, top[2] + math.sin(a) * 0.4), 0.42, (0.35, 0.22, 0.1))
        self.add_obstacle(x, z, 0.7)

    @staticmethod
    def ribbed(mb, a, b, r0, r1, col, ribs=10):
        """A ribbed cactus stem from a to b, darker down in the grooves between the ribs."""
        d = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
        length = math.sqrt(d[0] ** 2 + d[1] ** 2 + d[2] ** 2)
        data, grooves = ribbed_data(ribs, r0, r1, length)
        mb.add_shaded(data, col, [0.66 if groove else 1.05 for groove in grooves], basis_up(d), (1, 1, 1), a)

    def cactus(self, mb, rnd, x, z):
        """Three kinds of cactus: tall ribbed saguaros with arms, squat barrel cactuses and prickly pears."""
        g = self.low_ground(x, z, 0.65)          # planted at the lowest sand under it: never floating on a slope
        green = (0.27, 0.5 + rnd.uniform(-0.05, 0.05), 0.24)
        spine = (0.92, 0.88, 0.72)
        kind = rnd.random()
        if kind < 0.6:                                                    # saguaro
            h = rnd.uniform(2.8, 4.8)
            self.ribbed(mb, (x, g - 0.3, z), (x, g - 0.3 + h, z), 0.42, 0.37, green)
            mb.ball((x, g - 0.3 + h, z), (0.74, 0.52, 0.74), mix(green, (1, 1, 0.8), 0.06))
            mb.cylinder((x, g - 0.3, z), 0.45, 0.55, (0.45, 0.38, 0.24), 10, r1=0.43)      # dry woody base
            for k in range(14):                                           # pale spine clusters on the ribs
                a = rnd.uniform(0, 2 * math.pi)
                mb.ball((x + math.cos(a) * 0.42, g + rnd.uniform(0.3, h - 0.5), z + math.sin(a) * 0.42),
                        0.035, spine)
            for side in (-1, 1):
                if rnd.random() < 0.75:
                    yaw = rnd.uniform(0, math.pi)
                    dx, dz = math.cos(yaw) * side, math.sin(yaw) * side
                    a = (x, g + rnd.uniform(1.0, h * 0.6), z)
                    b = (a[0] + dx * 0.8, a[1] + 0.2, a[2] + dz * 0.8)
                    c = (b[0], b[1] + rnd.uniform(0.9, 1.7), b[2])
                    self.ribbed(mb, a, b, 0.27, 0.27, green, 8)
                    mb.ball(b, 0.56, green)                                # the elbow
                    self.ribbed(mb, b, c, 0.27, 0.24, green, 8)
                    mb.ball(c, (0.48, 0.36, 0.48), green)
            if rnd.random() < 0.35:                                       # flowers on top
                for k in range(3):
                    a = k / 3 * 2 * math.pi + rnd.uniform(0, 1)
                    mb.ball((x + math.cos(a) * 0.2, g - 0.3 + h + 0.22, z + math.sin(a) * 0.2), 0.1,
                            rnd.choice(((1.0, 0.95, 0.85), (1.0, 0.85, 0.3), (0.95, 0.45, 0.55))))
            radius = 0.6
        elif kind < 0.85:                                                 # barrel cactus
            h = rnd.uniform(0.7, 1.2)
            r = rnd.uniform(0.45, 0.6)
            self.ribbed(mb, (x, g - 0.2, z), (x, g - 0.2 + h, z), r, r * 0.85, green, 14)
            mb.ball((x, g - 0.2 + h, z), (r * 1.7, r * 0.8, r * 1.7), green)
            for k in range(6):                                            # a crown of yellow flowers
                a = k / 6 * 2 * math.pi
                mb.ball((x + math.cos(a) * r * 0.45, g - 0.2 + h + r * 0.32, z + math.sin(a) * r * 0.45), 0.09,
                        (1.0, 0.82, 0.25))
            radius = r + 0.15
        else:                                                             # prickly pear: flat oval pads
            pads = [((x, g + 0.3, z), rnd.uniform(0, 360))]
            for _ in range(rnd.randint(3, 6)):
                (px, py, pz), _ = rnd.choice(pads)
                yaw = rnd.uniform(0, 360)
                a = math.radians(yaw)
                pads.append(((px + math.cos(a) * 0.35, py + rnd.uniform(0.45, 0.6), pz + math.sin(a) * 0.35), yaw))
            for (px, py, pz), yaw in pads:
                mb.ball((px, py, pz), (0.62, 0.8, 0.16), green, rot=(rnd.uniform(-20, 20), yaw, rnd.uniform(-25, 25)))
                for _ in range(3):
                    mb.ball((px + rnd.uniform(-0.2, 0.2), py + rnd.uniform(-0.25, 0.25), pz + rnd.uniform(-0.05, 0.05)),
                            0.03, spine)
            for (px, py, pz), _ in pads[-3:]:                              # red fruit on the top pads
                mb.ball((px, py + 0.4, pz), (0.12, 0.15, 0.12), (0.75, 0.15, 0.25))
            radius = 0.7
        self.add_obstacle(x, z, radius)
        self.cacti.setdefault((math.floor(x / GRID), math.floor(z / GRID)), []).append((x, z))

    def touching_cactus(self, x, z, reach=1.45):
        """Is a body at (x, z) brushing against a cactus or its arms?"""
        for cx in (math.floor((x - reach) / GRID), math.floor((x + reach) / GRID)):
            for cz in (math.floor((z - reach) / GRID), math.floor((z + reach) / GRID)):
                for px, pz in self.cacti.get((cx, cz), ()):
                    if (px - x) ** 2 + (pz - z) ** 2 < reach * reach:
                        return True
        return False

    ROCK_COLOURS = ((0.64, 0.49, 0.38), (0.60, 0.52, 0.44), (0.72, 0.56, 0.40), (0.54, 0.44, 0.37))

    def rock(self, mb, rnd, x, z, size=None):
        """A faceted desert boulder, darker where it sits in the sand, often with a smaller one beside it
        and a scatter of pebbles around."""
        s = size or rnd.uniform(0.8, 3.2)
        light = rnd.uniform(0.88, 1.06)
        col = tuple(v * light for v in rnd.choice(self.ROCK_COLOURS))
        pieces = [(x, z, s)]
        if s > 1.4:                                                       # a smaller boulder leaning beside it
            for _ in range(rnd.randint(1, 2)):
                a = rnd.uniform(0, 2 * math.pi)
                small = s * rnd.uniform(0.35, 0.6)
                pieces.append((x + math.cos(a) * (s * 0.6 + small * 0.4), z + math.sin(a) * (s * 0.6 + small * 0.4),
                               small))
        for _ in range(rnd.randint(2, 4)):                                # pebbles
            a, d = rnd.uniform(0, 2 * math.pi), s * rnd.uniform(0.8, 1.6)
            pieces.append((x + math.cos(a) * d, z + math.sin(a) * d, rnd.uniform(0.15, 0.32)))
        for px, pz, size_ in pieces:
            data, heights = rnd.choice(BOULDERS if size_ > 0.6 else PEBBLES)      # pebbles don't need the detail
            scale = (size_ * rnd.uniform(1.0, 1.5), size_ * rnd.uniform(0.65, 0.95), size_ * rnd.uniform(1.0, 1.4))
            shades = [0.7 + 0.45 * (h + 0.5) for h in heights]          # sand-stained bottom, sun-bleached top
            base = self.low_ground(px, pz, max(scale[0], scale[2]) * 0.45)   # bedded into the slope, not perched
            mb.add_shaded(data, col, shades, euler(rnd.uniform(-8, 8), rnd.uniform(0, 360), rnd.uniform(-8, 8)),
                          scale, (px, base + scale[1] * 0.18, pz))
        if s > 1.6:
            self.add_obstacle(x, z, s * 0.9)

    def bones(self, mb, rnd, x, z):
        g = self.terrain_height(x, z)
        bone = (0.93, 0.90, 0.80)
        mb.ball((x, g + 0.25, z), (0.7, 0.5, 0.9), bone)
        yaw = rnd.uniform(0, math.pi * 2)
        for k in range(5):
            rib_x = x + math.cos(yaw) * (1.2 + k * 0.45)
            rib_z = z + math.sin(yaw) * (1.2 + k * 0.45)
            for s in (-1, 1):
                mb.tube((rib_x - s * math.sin(yaw) * 0.8, g - 0.1, rib_z + s * math.cos(yaw) * 0.8),
                        (rib_x, g + 0.7, rib_z), 0.07, 0.06, bone, 5)
        mb.tube((x + math.cos(yaw) * 0.8, g + 0.6, z + math.sin(yaw) * 0.8),
                (x + math.cos(yaw) * 3.6, g + 0.6, z + math.sin(yaw) * 3.6), 0.09, 0.07, bone, 5)

    def add_platform(self, mb, cx, cz, sx, sz, top, col):
        mb.box((cx, top - 1.5, cz), (sx, 3.0, sz), col)
        self.platforms.append((cx - sx / 2, cx + sx / 2, cz - sz / 2, cz + sz / 2, top))

    def pillar(self, mb, rnd, x, z, base, h, col, broken=False):
        mb.box((x, base + 0.3, z), (2.0, 0.6, 2.0), mix(col, (0, 0, 0), 0.12))
        seg = 1.6
        y = base + 0.6
        for k in range(max(1, int(h / seg))):
            off = (rnd.uniform(-0.06, 0.06), rnd.uniform(-0.06, 0.06)) if broken else (0, 0)
            mb.cylinder((x + off[0], y, z + off[1]), 0.72, seg * 0.98, mix(col, (1, 1, 1), 0.05 * (k % 2)), 12)
            y += seg
        if not broken:
            mb.box((x, y + 0.35, z), (2.2, 0.7, 2.2), mix(col, (0, 0, 0), 0.1))
        else:
            for _ in range(3):   # rubble
                mb.ball((x + rnd.uniform(-2.5, 2.5), base + 0.2, z + rnd.uniform(-2.5, 2.5)),
                        (rnd.uniform(0.6, 1.2), 0.6, rnd.uniform(0.6, 1.2)), mix(col, (0, 0, 0), 0.2),
                        (0, rnd.uniform(0, 360), 0))
        self.add_obstacle(x, z, 1.15)

    def wall(self, mb, x, z, yaw, length, height, base, col):
        mb.box((x, base + height / 2 - 0.5, z), (length, height, 1.2), col, (0, yaw, 0))
        a = math.radians(yaw)
        dx, dz = math.cos(a), -math.sin(a)      # where the wall's local +x points in the world
        count = int(length / 1.6) + 1
        for i in range(count):
            t = -length / 2 + i * length / max(1, count - 1)
            self.add_obstacle(x + dx * t, z + dz * t, 0.95)

    def ruin(self, mb, chunk, rnd, index, rx, rz):
        col = rnd.choice([(0.90, 0.78, 0.60), (0.80, 0.66, 0.52), (0.88, 0.80, 0.70), (0.84, 0.70, 0.55)])
        g = self.terrain_height(rx, rz)
        self.add_platform(mb, rx, rz, 14, 14, g + 0.5, col)
        self.add_platform(mb, rx, rz, 8, 8, g + 1.0, mix(col, (0, 0, 0), 0.08))
        mb.box((rx, g + 1.7, rz), (1.8, 1.4, 1.8), mix(col, (0, 0, 0), 0.15))
        self.add_obstacle(rx, rz, 1.3)
        for k in range(8):
            a = k * math.pi / 4 + index * 0.3
            px, pz = rx + math.cos(a) * 10, rz + math.sin(a) * 10
            broken = rnd.random() < 0.45
            h = rnd.uniform(2.0, 5.0) if broken else rnd.uniform(7.5, 9.5)
            self.pillar(mb, rnd, px, pz, self.terrain_height(px, pz) - 0.2, h, col, broken)
        for _ in range(2):     # fallen pillars
            a = rnd.uniform(0, 2 * math.pi)
            px, pz = rx + math.cos(a) * 15, rz + math.sin(a) * 15
            qx, qz = px + math.cos(a + 1.3) * 6, pz + math.sin(a + 1.3) * 6
            mb.tube((px, self.terrain_height(px, pz) + 0.5, pz), (qx, self.terrain_height(qx, qz) + 0.5, qz),
                    0.7, 0.7, col, 12)
        for _ in range(3):     # broken walls
            a = rnd.uniform(0, 2 * math.pi)
            wx, wz = rx + math.cos(a) * 17, rz + math.sin(a) * 17
            self.wall(mb, wx, wz, math.degrees(-a) + 90, rnd.uniform(5, 9), rnd.uniform(1.5, 4.0),
                      self.terrain_height(wx, wz), col)
        if index % 2 == 0:     # obelisk
            ox, oz = rx + 13, rz - 13
            mb.cylinder((ox, self.terrain_height(ox, oz) - 0.3, oz), 1.4, 14, mix(col, (0, 0, 0), 0.1), 4, 0.35)
            self.add_obstacle(ox, oz, 1.6)
        self.chests.append(self.make_chest(chunk.fx, ("ruin", index), "ruin", rx, g + 2.4, rz))
        self.camps.append(Camp(rx, rz, [], [], "scorpion_king", Vec3(rx + 13, g, rz + 4)))

    def make_chest(self, parent, key, loot, x, y, z):
        holder = parent.attachNewNode("chest")
        holder.setPos(x, y, z)
        wood, dark, brass = (0.55, 0.34, 0.16), (0.40, 0.24, 0.11), (0.86, 0.68, 0.28)
        body = MeshBuilder()
        body.box((0, 0.3, 0), (1.3, 0.6, 0.85), wood)
        for bx in (-0.42, 0.42):
            body.box((bx, 0.3, 0), (0.12, 0.62, 0.88), brass)
        body.box((0, 0.48, 0.44), (0.2, 0.22, 0.06), brass)
        body.node(holder)
        lid = holder.attachNewNode("lid")
        lid.setPos(0, 0.6, -0.42)
        top = MeshBuilder()
        top.box((0, 0.12, 0.42), (1.32, 0.24, 0.87), dark)
        for bx in (-0.42, 0.42):
            top.box((bx, 0.12, 0.42), (0.12, 0.26, 0.9), brass)
        top.node(lid)
        halo = additive(glowing(quad_node(holder, self.textures.glow, 3.2, (1, 0.85, 0.5, 0.75)), fog=True))
        halo.setY(0.6)
        return Chest(key, loot, lid, halo, x, y, z)

    def oasis(self, mb, chunk, rnd, ox, oz):
        level = self.terrain_height(ox, oz)
        for k in range(6):
            a = k * math.pi / 3 + rnd.uniform(-0.3, 0.3)
            d = rnd.uniform(12.5, 15.5)
            self.palm(mb, rnd, ox + math.cos(a) * d, oz + math.sin(a) * d)
        for _ in range(30):    # reeds
            a = rnd.uniform(0, 2 * math.pi)
            d = rnd.uniform(10.5, 12.5)
            x, z = ox + math.cos(a) * d, oz + math.sin(a) * d
            gy = self.terrain_height(x, z)
            mb.tube((x, gy - 0.2, z),
                    (x + rnd.uniform(-0.3, 0.3), gy + rnd.uniform(1.2, 2.2), z + rnd.uniform(-0.3, 0.3)),
                    0.06, 0.02, (0.35, 0.55, 0.25), 4)
        for _ in range(5):
            a = rnd.uniform(0, 2 * math.pi)
            self.rock(mb, rnd, ox + math.cos(a) * 18, oz + math.sin(a) * 18, rnd.uniform(1.0, 2.0))
        water = MeshBuilder()
        water.add(cylinder_data(32, 11.5, 11.5, 0.2), (0.32, 0.66, 0.84, 0.85))
        pool = alpha_blend(glowing(water.node(chunk.fx), fog=True))
        pool.setPos(ox, level + 0.9, oz)
        pool.setDepthWrite(False)
        shine = additive(glowing(quad_node(chunk.fx, self.textures.glow_blue, 20, (1, 1, 1, 0.35), False), fog=True))
        shine.setPos(ox, level + 1.15, oz)
        shine.setP(-90)
        self.pools.append((ox, oz, shine))

    def camp(self, mb, chunk, rnd):
        cx, cz = CAMP_POS
        g = self.terrain_height(cx, cz)
        wood = (0.50, 0.32, 0.18)
        mb.box((cx, g + 1.4, cz), (3.2, 1.4, 6.0), wood, (6, 25, 12))
        mb.box((cx + 0.4, g + 0.6, cz + 0.2), (3.6, 0.3, 6.4), mix(wood, (0, 0, 0), 0.3), (6, 25, 12))
        for s, k in ((1, 1), (-1, 1), (1, -1)):
            mb.cylinder((cx + 1.7 * s, g + 0.9, cz + 2.3 * k), 1.0, 0.25, (0.38, 0.24, 0.13), 12, rot=(0, 25, 90))
        mb.cylinder((cx + 4.5, g + 0.05, cz + 3), 1.0, 0.25, (0.38, 0.24, 0.13), 12)
        for k in range(3):    # torn canvas
            mb.box((cx - 0.5, g + 3.2, cz - 2 + k * 2), (3.4, 0.15, 1.9), (0.92, 0.86, 0.72),
                   (6 + k * 8, 25, 20 - k * 6))
        for _ in range(5):
            mb.box((cx + rnd.uniform(-6, 6), g + 0.5, cz + rnd.uniform(-6, 6)), (1, 1, 1),
                   (0.62, 0.44, 0.24), (0, rnd.uniform(0, 90), 0))
            mb.ball((cx + rnd.uniform(-7, 7), g + 0.35, cz + rnd.uniform(-7, 7)), (1.0, 0.7, 0.9), (0.80, 0.70, 0.52))
        for k in range(8):    # fire ring
            a = k * math.pi / 4
            mb.ball((cx - 6 + math.cos(a) * 1.2, g + 0.15, cz - 4 + math.sin(a) * 1.2), 0.5, (0.45, 0.4, 0.36))
        for ox, oz, radius in ((cx, cz, 2.6), (cx + 0.8, cz + 2, 2.2), (cx - 0.8, cz - 2, 2.2)):
            self.add_obstacle(ox, oz, radius)
        for tint, size in (((1, 0.45, 0.1), 1.4), ((1, 0.8, 0.25), 0.9)):
            flame = MeshBuilder()
            flame.add(cylinder_data(7, 0.55 * size, 0.0, 1.6 * size), tint)
            node = glowing(flame.node(chunk.fx), fog=True)
            node.setPos(cx - 6, g + 0.1, cz - 4)
            self.fire.append(node)
        self.fire_glow = additive(glowing(quad_node(chunk.fx, self.textures.glow, 5, (1, 0.6, 0.3, 0.8)), fog=True))
        self.fire_glow.setPos(cx - 6, g + 1.2, cz - 4)

    # ---- big structures ----------------------------------------------------------
    def torch(self, chunk, pos, size=2.2):
        glow = additive(glowing(quad_node(chunk.fx, self.textures.glow, size, (1, 0.62, 0.3, 0.85)), fog=True))
        glow.setPos(*pos)
        self.flames.append((glow, size, random.uniform(0, 6)))

    def campfire(self, chunk, pos, scale=1.0):
        for tint, size in (((1, 0.45, 0.1), 1.1 * scale), ((1, 0.8, 0.25), 0.7 * scale)):
            flame = MeshBuilder()
            flame.add(cylinder_data(7, 0.55 * size, 0.0, 1.6 * size), tint)
            node = glowing(flame.node(chunk.fx), fog=True)
            node.setPos(*pos)
            self.fire.append(node)
        self.torch(chunk, (pos[0], pos[1] + 1.0 * scale, pos[2]), 4.5 * scale)

    def temple(self, mb, chunk, index, tx, tz, turns):
        """A sandstone temple: gate towers, a stepped roof, a pillared hall - and a dart trap before the altar."""
        g = self.terrain_height(tx, tz)
        s = Placer(self, mb, tx, tz, g, turns)
        sand, band, dark = (0.93, 0.79, 0.55), (0.80, 0.45, 0.25), (0.52, 0.38, 0.25)
        s.box(-11, 0, -11, 11, 0.6, 11, sand)                                   # floor
        s.box(-11, 0.6, 9.8, 11, 7.6, 11, sand)                                 # back wall
        s.box(-11, 0.6, -11, -9.8, 7.6, 11, sand)                               # side walls
        s.box(9.8, 0.6, -11, 11, 7.6, 11, sand)
        s.box(-11, 0.6, -11, -1.8, 7.6, -9.8, sand)                             # front wall with a doorway
        s.box(1.8, 0.6, -11, 11, 7.6, -9.8, sand)
        s.box(-1.8, 4.8, -11, 1.8, 7.6, -9.8, sand)
        s.box(-11.6, 7.6, -11.6, 11.6, 8.6, 11.6, mix(sand, dark, 0.15))         # roof
        s.box(-8, 8.6, -8, 8, 10.4, 8, sand)                                    # stepped pyramid on top
        s.box(-5.5, 10.4, -5.5, 5.5, 12.2, 5.5, sand)
        s.box(-3, 12.2, -3, 3, 13.8, 3, band)
        for side in (-1, 1):                                                    # gate towers
            s.box(side * 11, 0, -15, side * 15, 13, -11, sand)
            for y in (4.0, 8.0, 11.4):
                s.box(side * 10.9, y, -15.1, side * 15.1, y + 0.6, -10.9, band, solid=False)
            s.box(side * 10.6, 13, -15.4, side * 15.4, 13.8, -10.6, mix(sand, dark, 0.15))
            s.column(side * 2.7, -12.8, 0, 6.6, 0.55, sand)                    # portico
            s.box(side * 9.7, 2.5, -6, side * 9.75, 6.0, 6, dark, solid=False)  # carved glyph panels
            for lz in (-3.0, 4.0):                                              # hall pillars
                s.column(side * 5, lz, 0.6, 7.0, 0.7, mix(sand, band, 0.2))
        s.box(-3.8, 6.6, -14.0, 3.8, 7.6, -11, band)                            # portico lintel
        s.box(-3.4, 0, -14.6, 3.4, 0.3, -11, sand)                              # entrance step
        s.box(-1.6, 0.6, 4.2, 1.6, 1.5, 7.4, band)                              # altar
        chest_pos = s.point(0, 1.5, 5.8)
        self.chests.append(self.make_chest(chunk.fx, ("temple", index), "temple", *chest_pos))
        for side in (-1, 1):
            for lz in (-6.0, 6.0):
                self.torch(chunk, s.point(side * 9.3, 4.2, lz))
        # hidden pressure plates: 2-3 per temple, somewhere different in every temple (but the same each time
        # you come back to this map), each made of the very same stone as the floor - only the tiny dart
        # holes in the walls beside it give it away
        rnd = random.Random(self.seed * 7919 + index)
        plates, wanted = [], rnd.choice((2, 3))
        pillars = [(side * 5, lz) for side in (-1, 1) for lz in (-3.0, 4.0)]
        for _ in range(200):
            if len(plates) >= wanted:
                break
            lx, lz = rnd.uniform(-8.0, 8.0), rnd.uniform(-8.5, 3.0)
            if (all(math.hypot(lx - px, lz - pz) > 1.9 for px, pz in pillars) and abs(lx) + abs(lz + 3.0) > 1.5
                    and all(math.hypot(lx - qx, lz - qz) > 3.2 for qx, qz in plates)):
                plates.append((lx, lz))
        for lx, lz in plates:
            origins = []
            side = 1 if lx > 0 else -1                   # darts come from the nearer wall (and a few from the far one)
            for wall in (side, -side):
                for oz in (lz - 0.8, lz, lz + 0.8):
                    for ly in ((1.3, 2.0) if wall == side else (1.6,)):
                        s.box(wall * 9.74, ly - 0.06, oz - 0.06, wall * 9.8, ly + 0.06, oz + 0.06,
                              (0.3, 0.24, 0.17), solid=False)
                        origins.append(Vec3(*s.point(wall * 9.5, ly, oz)))
            half = 0.65
            a, b = s.point(lx - half, 0.6, lz - half), s.point(lx + half, 0.6, lz + half)
            x0, x1, z0, z1 = min(a[0], b[0]), max(a[0], b[0]), min(a[2], b[2]), max(a[2], b[2])
            plate = MeshBuilder()
            plate.box(((x0 + x1) / 2, g + 0.6 + 0.004, (z0 + z1) / 2), (x1 - x0, 0.008, z1 - z0), sand)
            plate_node = plate.node(chunk.fx, self.textures.stone)
            self.traps.append(Trap((x0, x1, z0, z1), g + 0.6, origins, plate_node))
        self.camps.append(Camp(tx, tz, [], [], "pharaoh", Vec3(*s.point(0, 0.6, -3.0))))

    def pyramid(self, mb, chunk, index, px, pz, turns):
        """A great stepped pyramid you can climb to its golden cap - and a dark tunnel into the burial
        chamber, where the mummies sleep around the pharaoh's sarcophagus and treasure."""
        g = self.terrain_height(px, pz)
        s = Placer(self, mb, px, pz, g, turns)
        lime, lime2 = (0.94, 0.83, 0.61), (0.88, 0.76, 0.55)
        dark, gold, lapis = (0.42, 0.31, 0.20), (1.0, 0.80, 0.28), (0.15, 0.25, 0.65)
        step, inset, base_half = 1.2, 1.55, 19.0      # every step is low enough to jump up
        room, room_h = 7.0, 6.0                       # the burial chamber (half width, height)
        lane, lane_h = 1.6, 3.6                       # the entrance tunnel (half width, height)
        y = 0.0
        for i in range(12):
            y0, y1, half = i * step, (i + 1) * step, base_half - i * inset
            col = lime if i % 2 == 0 else lime2
            if y0 < room_h:                           # hollow layers: walls around the chamber and the tunnel
                s.box(-half, y0, -half, -room, y1, half, col)
                s.box(room, y0, -half, half, y1, half, col)
                s.box(-room, y0, room, room, y1, half, col)
                if y0 < lane_h:
                    s.box(-room, y0, -half, -lane, y1, -room, col)
                    s.box(lane, y0, -half, room, y1, -room, col)
                else:
                    s.box(-room, y0, -half, room, y1, -room, col)
            else:
                s.box(-half, y0, -half, half, y1, half, col)
            y = y1
        s.box(-1.25, y, -1.25, 1.25, y + 1.7, 1.25, gold)                         # the golden capstone
        mouth = -(base_half - 3 * inset)                                          # where the tunnel goes under
        s.box(-lane - 0.6, lane_h, mouth - 0.35, lane + 0.6, lane_h + 0.8, mouth + 0.1, dark, solid=False)
        for side in (-1, 1):
            s.box(side * lane, 0, mouth - 0.3, side * (lane + 0.5), lane_h, mouth + 0.1, dark, solid=False)
        # inside: a dusty floor, pillars, painted walls, the sarcophagus and the treasure
        s.box(-room, 0, -room, room, 0.12, room, (0.62, 0.50, 0.34))
        s.box(-lane, 0, mouth, lane, 0.12, -room, (0.62, 0.50, 0.34))
        for sx in (-1, 1):
            for sz in (-1, 1):
                s.column(sx * 4.2, sz * 3.4, 0.12, room_h - 0.12, 0.55, lime2)
            for k, gz in enumerate((-4.5, -1.5, 1.5, 4.5)):                       # glyph panels and gold bands
                s.box(sx * 6.95, 1.6, gz - 0.9, sx * 6.98, 4.2, gz + 0.9, lapis if k % 2 else dark, solid=False)
            s.box(sx * 6.94, 4.6, -room, sx * 6.99, 4.8, room, gold, solid=False)
            self.torch(chunk, s.point(sx * 6.7, 3.0, 0.0))
            self.torch(chunk, s.point(sx * (lane - 0.2), 2.4, (mouth - room) / 2))
        s.box(-1.0, 0.12, 3.4, 1.0, 1.15, 6.0, gold)                               # the sarcophagus
        s.box(-0.9, 1.15, 3.5, 0.9, 1.45, 5.9, lapis)
        s.box(-0.35, 1.45, 5.0, 0.35, 1.6, 5.6, gold, solid=False)                # the painted face
        for gx, gz in ((-3.0, 5.6), (-2.5, 6.2), (2.6, 5.9)):                     # heaps of gold
            s.ball(gx, 0.3, gz, (0.9, 0.45, 0.9), gold)
        chest_pos = s.point(3.2, 0.12, 5.4)
        self.chests.append(self.make_chest(chunk.fx, ("pyramid", index), "pyramid", *chest_pos))
        spots = [Vec3(*s.point(lx, 0.12, lz)) for lx, lz in
                 ((-5.0, 5.5), (5.0, 5.5), (-5.5, 0.0), (5.5, 0.0), (-2.5, -4.5), (2.5, -4.5))]
        spots += [Vec3(*s.point(lx, 0.0, mouth - 4.0)) for lx in (-3.0, 3.0)]      # two stand guard outside
        self.camps.append(Camp(px, pz, ["mummy"] * len(spots), spots, together=True))

    def cave(self, mb, chunk, rnd, index, cx, cz, turns, kind, spring):
        """A rocky hill with a hollow inside: a bandit hideout, a spring, or a ghoul's lair."""
        g = self.terrain_height(cx, cz)
        s = Placer(self, mb, cx, cz, g, turns)
        bandits = kind == "bandits"
        iw, depth, ih = (8.0, 7.0, 6.0) if bandits else (rnd.uniform(5, 7), rnd.uniform(5, 7.5), rnd.uniform(4.5, 5.5))
        rock, dark = (0.74, 0.58, 0.44), (0.56, 0.43, 0.33)
        t = 2.0
        s.box(-iw - t, 0, -depth - t, -iw, ih, depth + t, rock)                 # walls
        s.box(iw, 0, -depth - t, iw + t, ih, depth + t, rock)
        s.box(-iw, 0, depth, iw, ih, depth + t, rock)
        s.box(-iw, 0, -depth - t, -2.2, ih, -depth, rock)
        s.box(2.2, 0, -depth - t, iw, ih, -depth, rock)
        s.box(-2.2, 3.6, -depth - t, 2.2, ih, -depth, rock)
        s.box(-iw - t, ih, -depth - t, iw + t, ih + 2.2, depth + t, dark)       # roof
        s.box(-iw, -0.3, -depth, iw, 0.05, depth, dark, solid=False)            # cave floor
        for _ in range(int((iw + depth) * 2.2)):                                # a rough rocky skin outside
            edge = rnd.random()
            if edge < 0.25:
                lx, lz = -iw - t - 0.3, rnd.uniform(-depth - t, depth + t)
            elif edge < 0.5:
                lx, lz = iw + t + 0.3, rnd.uniform(-depth - t, depth + t)
            elif edge < 0.75:
                lx, lz = rnd.uniform(-iw - t, iw + t), depth + t + 0.3
            else:
                lx, lz = rnd.uniform(-iw - t, iw + t), -depth - t - 0.3
            size = rnd.uniform(2.5, 5.0)
            ly = rnd.uniform(0.5, ih + 1.5)
            if lz < -depth and abs(lx) < 3.8 and ly < 4.5:
                continue                                                         # keep the entrance open
            s.ball(lx, ly, lz, (size, size * 0.8, size), mix(rock, dark, rnd.random()))
        for _ in range(int(iw * depth / 6)):                                    # boulders on the roof
            s.ball(rnd.uniform(-iw, iw), ih + 2.0, rnd.uniform(-depth, depth),
                   (rnd.uniform(3, 6), rnd.uniform(1.5, 3), rnd.uniform(3, 6)), mix(rock, dark, rnd.random()))
        sx, sz = rnd.uniform(-iw * 0.5, iw * 0.5), rnd.uniform(0, depth * 0.6)  # a tall rock spire: seen from afar
        for k in range(6):
            r = 4.2 - k * 0.6
            s.ball(sx + rnd.uniform(-0.4, 0.4), ih + 3 + k * 3.2, sz + rnd.uniform(-0.4, 0.4), (r, 3.0, r),
                   mix(rock, dark, 0.3 + 0.1 * k))
        for side in (-1, 1):
            self.torch(chunk, s.point(side * 2.8, 2.6, -depth - t - 0.4), 1.8)
        if bandits:
            self.campfire(chunk, s.point(0, 0.1, 1.5))
            for lx, lz in ((-5.5, 4.5), (5.5, 4.5), (-5.5, -1.5)):              # bedrolls
                s.box(lx - 0.6, 0.05, lz - 1.1, lx + 0.6, 0.25, lz + 1.1, (0.55, 0.22, 0.18), solid=False)
            for lx, lz in ((6.2, -4.5), (-6.4, 0.8), (6.3, 1.5)):               # crates
                s.box(lx - 0.6, 0, lz - 0.6, lx + 0.6, 1.2, lz + 0.6, (0.55, 0.38, 0.2))
            for side in (-1, 1):
                self.torch(chunk, s.point(side * (iw - 0.4), 3.2, 3.0))
            chest_pos = s.point(0, 0.05, depth - 1.4)
            self.chests.append(self.make_chest(chunk.fx, ("bandits", index), "bandits", *chest_pos))
            spots = [Vec3(*s.point(lx, 0, lz)) for lx, lz in ((-3, 3), (3, 3), (0, -2), (-4, -3))]
            self.camps.append(Camp(cx, cz, ["raider", "raider", "gunman", "raider"], spots, "bandit_king",
                                   Vec3(*s.point(0, 0, depth - 3.5))))
        elif spring:
            self.camps.append(Camp(cx, cz, [], [], "cave_mother", Vec3(*s.point(0, 0, -depth + 2.5))))
            water = MeshBuilder()
            water.add(cylinder_data(24, 2.6, 2.6, 0.15), (0.32, 0.66, 0.84, 0.85))
            pool = alpha_blend(glowing(water.node(chunk.fx), fog=True))
            pool.setPos(*s.point(0, 0.08, 1.0))
            pool.setDepthWrite(False)
            self.torch(chunk, s.point(0, 0.6, 1.0), 4.0)
            wx, _, wz = s.point(0, 0, 1.0)
            self.springs.append((wx, wz, 3.0))
        else:
            for _ in range(4):                                                  # bones of earlier visitors
                lx, lz = rnd.uniform(-iw + 1, iw - 1), rnd.uniform(-depth + 1, depth - 1)
                s.ball(lx, 0.15, lz, (0.5, 0.3, 0.7), (0.9, 0.87, 0.78))
            spots = [Vec3(*s.point(rnd.uniform(-iw + 1.5, iw - 1.5), 0, rnd.uniform(0, depth - 1.5))) for _ in range(2)]
            self.camps.append(Camp(cx, cz, ["ghoul"] * (1 + index % 2), spots, "cave_mother",
                                   Vec3(*s.point(0, 0, 0))))

    @staticmethod
    def _house(s, cx, cz, w, d, h, door, mud, dark, wood, props):
        """A flat-roofed mud-brick house with a doorway on one side (`door` is "-z", "+z", "-x" or "+x")."""
        t = 0.4
        x0, x1, z0, z1 = cx - w / 2, cx + w / 2, cz - d / 2, cz + d / 2
        walls = {"-z": (x0, z0, x1, z0 + t), "+z": (x0, z1 - t, x1, z1),
                 "-x": (x0, z0 + t, x0 + t, z1 - t), "+x": (x1 - t, z0 + t, x1, z1 - t)}
        for side, (ax, az, bx, bz) in walls.items():
            if side != door:
                s.box(ax, -0.6, az, bx, h, bz, mud)
            elif side in ("-z", "+z"):                                          # doorway with a lintel
                s.box(ax, -0.6, az, cx - 0.8, h, bz, mud)
                s.box(cx + 0.8, -0.6, az, bx, h, bz, mud)
                s.box(cx - 0.8, 2.4, az, cx + 0.8, h, bz, mud)
                s.box(cx - 1.0, 2.4, az - 0.05, cx + 1.0, 2.6, bz + 0.05, wood, solid=False, mb=props)
            else:
                s.box(ax, -0.6, az, bx, h, cz - 0.8, mud)
                s.box(ax, -0.6, cz + 0.8, bx, h, bz, mud)
                s.box(ax, 2.4, cz - 0.8, bx, h, cz + 0.8, mud)
                s.box(ax - 0.05, 2.4, cz - 1.0, bx + 0.05, 2.6, cz + 1.0, wood, solid=False, mb=props)
        s.box(x0 - 0.3, h, z0 - 0.3, x1 + 0.3, h + 0.35, z1 + 0.3, dark)        # flat roof you can stand on
        for ax, az, bx, bz in ((x0 - 0.3, z0 - 0.3, x1 + 0.3, z0), (x0 - 0.3, z1, x1 + 0.3, z1 + 0.3),
                               (x0 - 0.3, z0, x0, z1), (x1, z0, x1 + 0.3, z1)):  # low parapet
            s.box(ax, h + 0.35, az, bx, h + 0.7, bz, mud, solid=False)
        for k in range(int(w / 1.3)):                                           # beam ends poking out
            bx = x0 + 0.65 + k * 1.3
            for z_out, z_in in ((z0 - 0.45, z0), (z1, z1 + 0.45)):
                s.box(bx - 0.08, h - 0.32, z_out, bx + 0.08, h - 0.14, z_in, wood, solid=False, mb=props)
        shutter = (0.12, 0.08, 0.06)                                           # dark window openings
        if door in ("-z", "+z"):
            for wx in (x0 - 0.02, x1 - 0.02):
                s.box(wx, 1.3, cz - 0.4, wx + 0.04, 1.9, cz + 0.4, shutter, solid=False, mb=props)
        else:
            for wz in (z0 - 0.02, z1 - 0.02):
                s.box(cx - 0.4, 1.3, wz, cx + 0.4, 1.9, wz + 0.04, shutter, solid=False, mb=props)
        s.box(x0 + t, 0, z0 + t, x1 - t, 0.06, z1 - t, mix(dark, (0, 0, 0), 0.2), solid=False)    # earthen floor
        return h + 0.35                                                         # roof top

    def village(self, mb, props, chunk, rnd, index, vx, vz, turns):
        """A small walled mud-brick village: houses, a well, market stalls - and archers on every lookout."""
        g = self.terrain_height(vx, vz)
        s = Placer(self, mb, vx, vz, g, turns)
        mud, dark, wood = (0.86, 0.66, 0.46), (0.68, 0.50, 0.34), (0.42, 0.28, 0.15)
        stone = (0.66, 0.62, 0.56)
        roofs = {}
        for name, (cx, cz, w, d, h, door) in {"a": (-11, -6, 7, 6, 3.2, "+x"), "b": (11, -6, 7, 6, 3.0, "-x"),
                                              "c": (-11, 8, 6, 7, 3.4, "+x"), "d": (11, 8, 6, 6, 3.0, "-x"),
                                              "e": (0, 14, 9, 6, 3.8, "-z")}.items():
            roofs[name] = self._house(s, cx, cz, w, d, h, door, mix(mud, dark, rnd.uniform(0, 0.3)), dark, wood,
                                      props)
        wall_h = 1.5                                                            # low perimeter wall with gates
        for ax, az, bx, bz in ((-20, -20.3, -7, -19.7), (7, -20.3, 20, -19.7),          # front, between the towers
                               (-20, 19.7, -2.2, 20.3), (2.2, 19.7, 20, 20.3),          # back, with a gap
                               (-20.3, -20, -19.7, -2.2), (-20.3, 2.2, -19.7, 20),      # sides, with gaps
                               (19.7, -20, 20.3, -2.2), (19.7, 2.2, 20.3, 20)):
            s.box(ax, -0.6, az, bx, wall_h, bz, mud)
            s.box(ax - 0.05, wall_h, az - 0.05, bx + 0.05, wall_h + 0.15, bz + 0.05, dark, solid=False)
        tower_top = 6.0
        for side in (-1, 1):                                                    # gate towers
            tx = side * 5.5
            s.box(tx - 1.5, -0.6, -21.5, tx + 1.5, tower_top, -18.5, mud)
            s.box(tx - 1.7, tower_top - 0.3, -21.7, tx + 1.7, tower_top, -18.3, dark)
            for cx_, cz_ in ((-1.4, -1.4), (1.4, -1.4), (-1.4, 1.4), (1.4, 1.4), (0, -1.4), (0, 1.4),
                             (-1.4, 0), (1.4, 0)):                              # crenellations
                s.box(tx + cx_ - 0.25, tower_top, -20 + cz_ - 0.25, tx + cx_ + 0.25, tower_top + 0.6,
                      -20 + cz_ + 0.25, mud, solid=False)
            for k in range(9):                                                  # ladder on the inside face
                y = 0.4 + k * 0.65
                s.box(tx - 0.45, y, -18.45, tx + 0.45, y + 0.07, -18.35, wood, solid=False, mb=props)
            for lx in (-0.45, 0.45):
                s.box(tx + lx - 0.05, 0, -18.45, tx + lx + 0.05, tower_top, -18.35, wood, solid=False, mb=props)
            self.torch(chunk, s.point(tx, tower_top + 1.0, -20), 2.6)
            self.torch(chunk, s.point(side * 3.6, 2.2, -21.0), 1.8)
        s.column(0, 0, -0.2, 1.0, 1.3, stone)                                   # the village well
        wx, wy, wz = s.point(0, 0, 0)
        props.cylinder((wx, wy + 0.75, wz), 1.05, 0.12, (0.22, 0.18, 0.15), 16)
        for lx in (-1.15, 1.15):
            a, b = s.point(lx, 0.8, 0), s.point(lx, 3.0, 0)
            props.tube(a, b, 0.08, 0.08, wood, 6)
        props.tube(s.point(-1.3, 2.7, 0), s.point(1.3, 2.7, 0), 0.06, 0.06, wood, 6)
        props.tube(s.point(0, 2.7, 0), s.point(0, 1.6, 0), 0.01, 0.01, (0.8, 0.75, 0.6), 3)    # rope
        props.ball(s.point(0, 1.5, 0), (0.28, 0.24, 0.28), (0.45, 0.3, 0.16))                 # bucket
        s.box(-1.6, 3.0, -1.0, 1.6, 3.12, 1.0, wood, solid=False, mb=props)
        water = MeshBuilder()
        water.add(cylinder_data(20, 1.0, 1.0, 0.05), (0.32, 0.66, 0.84, 0.85))
        pool = alpha_blend(glowing(water.node(chunk.fx), fog=True))
        pool.setPos(wx, wy + 0.88, wz)
        pool.setDepthWrite(False)
        self.springs.append((wx, wz, 2.6))                                      # drink from the well
        for side, canvas in ((-1, (0.80, 0.26, 0.18)), (1, (0.20, 0.45, 0.70))):   # market stalls by the street
            sx, sz = side * 4.2, -10.0
            s.box(sx - 1.0, 0, sz - 0.5, sx + 1.0, 0.9, sz + 0.5, wood, mb=props)
            for k in range(3):
                s.ball(sx - 0.6 + k * 0.6, 1.1, sz, (0.32, 0.4, 0.32), (0.72, 0.42, 0.26), mb=props)
            for px_, pz_ in ((-1.1, -0.9), (1.1, -0.9), (-1.1, 0.9), (1.1, 0.9)):
                props.tube(s.point(sx + px_, 0, sz + pz_), s.point(sx + px_, 2.4, sz + pz_), 0.05, 0.05, wood, 5)
            s.box(sx - 1.3, 2.4, sz - 1.1, sx + 1.3, 2.5, sz + 1.1, canvas, solid=False, mb=props)
        for lx, lz in ((-16.5, 15.5), (16.5, -13.5), (-17.0, -1.0), (16.5, 15.0)):
            self.palm(props, rnd, *s.point(lx, 0, lz)[::2])
        for _ in range(10):                                                     # clay pots by the walls
            lx, lz = rnd.choice(((-7.2, rnd.uniform(-8, -4)), (7.2, rnd.uniform(-8, -4)),
                                 (rnd.uniform(-3, 3), 10.6), (-7.8, rnd.uniform(6, 10))))
            r = rnd.uniform(0.25, 0.4)
            s.ball(lx, r, lz, (r, r * 1.3, r), (0.74, 0.44, 0.28), mb=props)
        for lx, lz in ((-7.3, -6), (7.3, -6), (0, 10.8)):                      # torches by the doors
            self.torch(chunk, s.point(lx, 2.9, lz), 1.6)
        chest_pos = s.point(0, 0.06, 15.6)
        self.chests.append(self.make_chest(chunk.fx, ("village", index), "village", *chest_pos))
        guards = [((-5.5, tower_top, -20), True), ((5.5, tower_top, -20), True),
                  ((-11, roofs["a"], -6), True), ((11, roofs["d"], 8), True),
                  ((-3, 0, 3), False), ((4, 0, -4), False), ((0, 0, 8), False)]
        spots = [Vec3(*s.point(*pos)) for pos, _ in guards]
        self.camps.append(Camp(vx, vz, ["archer"] * len(guards), spots, perched=[p for _, p in guards],
                               together=True))

    def balloon(self, chunk, index, bx, bz):
        """A red-and-white hot-air balloon drifting high above the dunes. Shoot it down to reach its supplies."""
        g = self.terrain_height(bx, bz)
        root = chunk.fx.attachNewNode("balloon")
        root.setPos(bx, g + BALLOON_HEIGHT, bz)
        wicker = (0.62, 0.44, 0.24)
        basket = MeshBuilder()
        basket.box((0, 0.55, 0), (1.8, 1.1, 1.8), wicker)
        basket.box((0, 1.1, 0), (2.0, 0.2, 2.0), mix(wicker, (0, 0, 0), 0.3))
        for cx_, cz_ in ((-0.8, -0.8), (0.8, -0.8), (-0.8, 0.8), (0.8, 0.8)):  # ropes to the envelope
            basket.tube((cx_, 1.0, cz_), (cx_ * 1.4, 5.0, cz_ * 1.4), 0.025, 0.025, (0.85, 0.8, 0.7), 4)
        basket.box((0, 4.9, 0), (0.6, 0.4, 0.6), (0.3, 0.3, 0.33))                # burner
        basket.node(root)
        envelope = root.attachNewNode("envelope")
        fabric = MeshBuilder()
        balloon_envelope(fabric, 11.0)
        fabric.node(envelope)
        flame = additive(glowing(quad_node(root, self.textures.glow, 1.8, (1, 0.6, 0.25, 0.9)), fog=True))
        flame.setPos(0, 5.3, 0)
        chest = self.make_chest(root, ("balloon", index), "balloon", 0, 1.2, 0)
        chest.locked = True
        self.chests.append(chest)
        self.balloon_list.append(Balloon(root, envelope, flame, chest, bx, bz))


class Balloon:
    """A hot-air balloon drifting far above the vultures. Its supply crate can only be reached by shooting it down."""

    def __init__(self, root, envelope, flame, chest, x, z):
        self.root = root
        self.envelope = envelope
        self.flame = flame
        self.chest = chest
        self.anchor = (x, z)
        self.drift = random.uniform(0, 2 * math.pi)
        self.hp = 3.0
        self.state = "floating"
        self.fall_speed = 0.0

    def centre(self):
        return Vec3(self.root.getX(), self.root.getY() + 11.0, self.root.getZ())

    def reset(self, ground):
        self.hp, self.state, self.fall_speed = 3.0, "floating", 0.0
        self.envelope.setScale(1)
        self.root.setHpr(0, 0, 0)
        self.root.setPos(self.anchor[0], ground + BALLOON_HEIGHT, self.anchor[1])
        set_visible(self.flame, True)
        self.chest.locked = True


def balloon_envelope(mb, centre_y, radius=5.0, segments=16, rings=12):
    """A teardrop envelope with alternating red and white panels, open at the bottom."""
    red, white = (0.86, 0.12, 0.10), (0.96, 0.94, 0.9)

    def ring_point(latitude, angle):
        r = radius * math.cos(latitude)
        y = radius * math.sin(latitude) * (1.35 if latitude < 0 else 1.0)
        return ((r * math.cos(angle), centre_y + y, r * math.sin(angle)),
                (math.cos(latitude) * math.cos(angle), math.sin(latitude), math.cos(latitude) * math.sin(angle)))

    lats = [math.radians(-72 + 162 * i / rings) for i in range(rings + 1)]
    for j in range(segments):
        a0, a1 = 2 * math.pi * j / segments, 2 * math.pi * (j + 1) / segments
        vertices, norms, tris, uvs = [], [], [], []
        for i, lat in enumerate(lats):
            for az in (a0, a1):
                p, n = ring_point(lat, az)
                vertices.append(p)
                norms.append(n)
                uvs.append((0, 0))
            if i:
                b = (i - 1) * 2
                tris += [b, b + 1, b + 2, b + 1, b + 3, b + 2]
        mb.add((vertices, norms, tris, uvs), red if j % 2 == 0 else white)
    mouth_r = radius * math.cos(lats[0])
    mouth_y = centre_y + radius * math.sin(lats[0]) * 1.35
    mb.add(cylinder_data(segments, 0.9, mouth_r, 1.3, False), (0.75, 0.1, 0.08), IDENT, (1, 1, 1),
           (0, mouth_y - 1.3, 0))


# --------------------------------------------------------------------------
#  The badlands: the land beyond the desert's edge
# --------------------------------------------------------------------------
BADLANDS_HAZE = (0.96, 0.70, 0.52)       # the reddish dust in the air out there


class Badlands(World):
    """Beyond the edge of the desert: red and orange badlands with giant hoodoo spires, old mines and the camps
    of the people who live here. No wandering creatures or sandworms - but gangs, storms and the vulture come."""

    biome = "badlands"
    empty = True
    has_wreck = False
    STRATA = ((0.80, 0.36, 0.20), (0.90, 0.50, 0.26), (0.95, 0.62, 0.34), (0.84, 0.42, 0.22),
              (0.94, 0.74, 0.54), (0.76, 0.33, 0.19))
    ROCK_COLOURS = ((0.66, 0.32, 0.20), (0.74, 0.42, 0.26), (0.58, 0.30, 0.22), (0.80, 0.52, 0.34))

    def _plan(self):
        rnd = random.Random(self.seed)
        span = WORLD_HALF - 90
        for _ in range(12):                                   # old mines dug into red mesas
            x, z = self._find_spot(rnd, span, 60, 110)
            self.mines.append((x, z, rnd.randrange(4)))
            self._add_flat(x, z, 34.0, 0.0)
        for _ in range(4):                                    # the camps of the people who live out here
            x, z = self._find_spot(rnd, span, 90, 120)
            self.encampments.append((x, z, rnd.randrange(4)))
            self._add_flat(x, z, 32.0, 0.0)
        for _ in range(rnd.randint(2, 4)):                    # two to four saloons out here too
            x, z = self._find_spot(rnd, span, 90, 120)
            self.bars.append((x, z, rnd.randrange(4)))
            self._add_flat(x, z, 26.0, 0.0)
        x, z = self._find_spot(rnd, span, 140, 150)           # the great market, dug deep under the rock
        self.market = (x, z, rnd.randrange(4))
        self._add_flat(x, z, MARKET_HALF + 40, 0.0)
        self.pits.append((x, z, MARKET_HALF + 2.0, self.raw_height(x, z) - MARKET_DEPTH))
        for _ in range(40):                                   # giant hoodoo spires, well apart
            x, z = self._find_spot(rnd, span, 70, 75)
            self.spires.append((x, z, rnd.uniform(90, 200), rnd.uniform(12, 26), rnd.randrange(1 << 20)))

    @staticmethod
    def raw_height(x, z):
        """Broad red flats that step up in low terraces, rising to tall cliffs at the edge of the land."""
        h = 3.2 * math.sin(x * 0.012 + 1.1 * math.sin(z * 0.009)) * math.cos(z * 0.014 + 0.5 * math.sin(x * 0.008))
        h += 2.2 * math.sin(x * 0.033 + z * 0.021) + 0.9 * math.sin(z * 0.07 - x * 0.045)
        step = h / 1.8                                        # terraces: flat ledges joined by short slopes
        h = (math.floor(step) + smooth_step((step - math.floor(step) - 0.35) / 0.3)) * 1.8
        edge = max(abs(x), abs(z)) - (WORLD_HALF - 60)
        if edge > 0:
            h += 28.0 * smooth_step(edge / 35.0)
        return h

    def ground_colour(self, x, z, height, rnd, near_oases, near_ruins):
        """Bands of red, rust, orange and cream - the layers of the rock show in the ground at each height."""
        band = int(math.floor((height + 40.0) / 1.4)) % len(self.STRATA)
        k = 0.92 + rnd.uniform(-0.04, 0.04)
        r, g, b = self.STRATA[band]
        return r * k, g * k, b * k

    def scatter(self, props, rock, rnd, x, z):
        """Red boulders, dry brush and the odd bleached skeleton (the giant hoodoos are planned in _plan)."""
        roll = rnd.random()
        if roll < 0.55:
            self.rock(props, rnd, x, z)
        elif roll < 0.85:
            self.dry_brush(props, rnd, x, z)
        else:
            self.bones(props, rnd, x, z)

    def dry_brush(self, mb, rnd, x, z):
        """A dead, twiggy desert shrub."""
        g = self.terrain_height(x, z)
        twig = (0.42, 0.30, 0.20)
        for _ in range(rnd.randint(6, 10)):
            a = rnd.uniform(0, 2 * math.pi)
            lean = rnd.uniform(0.3, 0.9)
            tip = (x + math.cos(a) * lean, g + rnd.uniform(0.5, 1.2), z + math.sin(a) * lean)
            mb.tube((x, g - 0.05, z), tip, 0.04, 0.012, twig, 4)
            mb.tube(tip, (tip[0] + math.cos(a + 0.8) * 0.3, tip[1] + 0.2, tip[2] + math.sin(a + 0.8) * 0.3),
                    0.015, 0.005, twig, 3)


# --------------------------------------------------------------------------
#  Building blocks
# --------------------------------------------------------------------------
class Door:
    """A three-block-tall wooden door that swings open on a hinge."""

    def __init__(self, base, along_x, holder, hinge):
        self.base = base
        self.cells = tuple((base[0], base[1] + k, base[2]) for k in range(DOOR_HEIGHT))
        self.along_x = along_x
        self.holder = holder
        self.hinge = hinge
        self.open = False
        self.angle = 0.0
        self.hp = DOOR_HP


class Blocks:
    """A grid of building blocks (and doors) you can stand on, hide behind and build with."""

    def __init__(self, root, textures):
        self.root = root
        self.textures = {"brick": textures.brick, "planks": textures.planks, "rock": textures.rock}
        self.texture = textures.brick
        self.door_texture = textures.planks
        self.cells = {}         # (i, k, j) -> hit points
        self.kinds = {}         # (i, k, j) -> block type (see BLOCK_TYPES)
        self.groups = {}        # mesh group -> set of cells
        self.nodes = {}         # mesh group -> NodePath
        self.dirty = set()
        self.doors = {}         # base cell -> Door
        self.door_cells = {}    # every cell a door fills -> its Door

    def blocking(self, cell):
        """True for a block or a closed door - things you can't walk or shoot through."""
        if cell in self.cells:
            return True
        door = self.door_cells.get(cell)
        return door is not None and not door.open

    def taken(self, cell):
        """True when a block or a door (open or shut) already fills this cell."""
        return cell in self.cells or cell in self.door_cells

    def add_door(self, base, along_x):
        holder = self.root.attachNewNode("door")
        holder.setPos(base[0] * BLOCK + BLOCK / 2, base[1] * BLOCK, base[2] * BLOCK + BLOCK / 2)
        if not along_x:
            holder.setH(90)
        hinge = holder.attachNewNode("hinge")
        hinge.setPos(-BLOCK / 2 + 0.08, 0, 0)
        frame = MeshBuilder()
        frame_col = (0.62, 0.52, 0.40)
        tall = BLOCK * DOOR_HEIGHT
        for side in (-1, 1):
            frame.box((side * (BLOCK / 2 - 0.06), tall / 2, 0), (0.12, tall, 0.34), frame_col)
        frame.box((0, tall - 0.06, 0), (BLOCK, 0.12, 0.34), frame_col)
        frame.node(holder, self.texture)
        panel = MeshBuilder()
        panel.box((BLOCK / 2 - 0.08, tall / 2 - 0.02, 0), (BLOCK - 0.28, tall - 0.16, 0.16), (1, 1, 1), tile=4.0)
        for rail in (0.55, tall - 0.55):                                                  # iron bands
            panel.box((BLOCK / 2 - 0.08, rail, 0), (BLOCK - 0.3, 0.07, 0.19), (0.25, 0.24, 0.26))
        for side in (-1, 1):
            panel.ball((BLOCK - 0.42, BLOCK, side * 0.11), 0.09, (0.85, 0.68, 0.3))          # handles (hand height)
        panel.node(hinge, self.door_texture)
        door = Door(base, along_x, holder, hinge)
        self.doors[base] = door
        for cell in door.cells:
            self.door_cells[cell] = door
        return door

    def remove_door(self, door):
        door.holder.removeNode()
        self.doors.pop(door.base, None)
        for cell in door.cells:
            self.door_cells.pop(cell, None)

    def animate_doors(self, dt):
        for door in self.doors.values():
            target = 100.0 if door.open else 0.0
            if abs(door.angle - target) > 0.5:
                door.angle += (target - door.angle) * min(1.0, dt * 10)
                door.hinge.setH(door.angle)

    @staticmethod
    def cell_of(x, y, z):
        return math.floor(x / BLOCK), math.floor(y / BLOCK), math.floor(z / BLOCK)

    @staticmethod
    def group_of(cell):
        return cell[0] // 8, cell[2] // 8

    @staticmethod
    def centre(cell):
        return Vec3((cell[0] + 0.5) * BLOCK, (cell[1] + 0.5) * BLOCK, (cell[2] + 0.5) * BLOCK)

    def solid(self, x, y, z):
        return self.blocking(self.cell_of(x, y, z))

    def add(self, cell, kind="sandstone"):
        self.cells[cell] = BLOCK_HP
        self.kinds[cell] = kind
        group = self.group_of(cell)
        self.groups.setdefault(group, set()).add(cell)
        self.dirty.add(group)

    def remove(self, cell):
        """Take a block away. Returns its type (or None if nothing was there)."""
        if cell not in self.cells:
            return None
        del self.cells[cell]
        group = self.group_of(cell)
        self.groups[group].discard(cell)
        self.dirty.add(group)
        return self.kinds.pop(cell, "sandstone")

    def damage(self, cell, amount):
        """Chip a block or a door. Returns True when it breaks."""
        door = self.door_cells.get(cell)
        if door is not None:
            door.hp -= amount
            if door.hp <= 0:
                self.remove_door(door)
                return True
            return False
        if cell not in self.cells:
            return False
        before = self.cells[cell]
        self.cells[cell] -= amount
        if self.cells[cell] <= 0:
            self.remove(cell)
            return True
        if int(before) != int(self.cells[cell]):
            self.dirty.add(self.group_of(cell))     # cracks darken the block
        return False

    def clear(self):
        for cell in list(self.cells):
            self.remove(cell)
        for door in list(self.doors.values()):
            self.remove_door(door)
        self.rebuild()

    def rebuild(self):
        for group in self.dirty:
            for old in self.nodes.pop(group, []):
                old.removeNode()
            cells = self.groups.get(group)
            if not cells:
                continue
            builders = {}           # one mesh per texture in this group
            for cell in cells:
                _, texture, base = BLOCK_TYPES[self.kinds.get(cell, "sandstone")]
                tone_k = 0.9 + 0.1 * ((cell[0] * 7 + cell[1] * 13 + cell[2] * 5) % 5) / 4
                worn = 0.55 + 0.45 * self.cells[cell] / BLOCK_HP
                tint = tuple(v * tone_k * worn for v in base)
                centre = self.centre(cell)
                mb = builders.setdefault(texture, MeshBuilder())
                mb.box((centre.x, centre.y, centre.z), (BLOCK, BLOCK, BLOCK), tint, tile=BLOCK)
            self.nodes[group] = [mb.node(self.root, self.textures[texture], two_sided=True)   # every face solid
                                 for texture, mb in builders.items()]
        self.dirty.clear()

    def body_blocked(self, x, z, feet, radius, height):
        """Would a body standing at (x, feet, z) overlap a block (ignoring the bottom step)?"""
        for y in (feet + 0.72, feet + height * 0.55, feet + height - 0.05):
            for dx, dz in ((-radius, -radius), (radius, -radius), (-radius, radius), (radius, radius)):
                if self.blocking((math.floor((x + dx) / BLOCK), math.floor(y / BLOCK), math.floor((z + dz) / BLOCK))):
                    return True
        return False

    def ground_under(self, x, z, feet, radius):
        """Top of the highest block under the body that it can step onto (or -inf)."""
        if not self.cells and not self.doors:
            return -1e9
        best = -1e9
        top_k = math.floor((feet + 0.72) / BLOCK)
        for dx, dz in ((0, 0), (-radius, -radius), (radius, -radius), (-radius, radius), (radius, radius)):
            i, j = math.floor((x + dx) / BLOCK), math.floor((z + dz) / BLOCK)
            for k in range(top_k, top_k - 4, -1):
                if self.blocking((i, k, j)):
                    best = max(best, (k + 1) * BLOCK)
                    break
        return best


# --------------------------------------------------------------------------
#  Blood, smoke and dust
# --------------------------------------------------------------------------
class Particle:
    __slots__ = ("node", "pos", "vel", "life", "max_life", "size", "kind", "tint")

    def __init__(self, node):
        self.node = node
        self.pos = Vec3(0, 0, 0)
        self.vel = Vec3(0, 0, 0)
        self.life = 0.0
        self.max_life = 1.0
        self.size = 1.0
        self.kind = "blood"
        self.tint = (1.0, 1.0, 1.0, 1.0)


class Particles:
    def __init__(self, fx_root, unlit_root, textures):
        self.textures = textures
        self.free_drops, self.free_puffs, self.free_splats = [], [], []
        self.active, self.splats = [], []
        drop = MeshBuilder()
        drop.box((0, 0, 0), (1, 1, 1), (1, 1, 1))
        template = drop.node(fx_root)
        for _ in range(180):
            node = template.copyTo(fx_root)
            set_visible(node, False)
            self.free_drops.append(Particle(node))
        template.removeNode()
        for _ in range(70):
            node = alpha_blend(quad_node(unlit_root, textures.smoke, 1.0, (1, 1, 1, 0)))
            node.setDepthWrite(False)
            set_visible(node, False)
            self.free_puffs.append(Particle(node))
        for _ in range(60):
            node = alpha_blend(glowing(quad_node(fx_root, textures.splats[0], 1.0, (1, 1, 1, 0), False), fog=True))
            node.setP(-90)
            node.setDepthWrite(False)
            node.setBin("transparent", 0)
            set_visible(node, False)
            self.free_splats.append(Particle(node))

    def _launch(self, pool, kind, pos, vel, life, size, tint):
        if not pool:
            return None
        p = pool.pop()
        p.kind, p.pos, p.vel, p.life, p.max_life, p.size, p.tint = kind, Vec3(pos), Vec3(vel), life, life, size, tint
        p.node.setPos(p.pos)
        p.node.setScale(size)
        p.node.setColorScale(*tint)
        set_visible(p.node, True)
        self.active.append(p)
        return p

    def blood(self, pos, direction, count, power=5.0):
        for _ in range(count):
            spray = Vec3(direction.x + random.uniform(-0.7, 0.7), random.uniform(0.2, 1.3),
                         direction.z + random.uniform(-0.7, 0.7)) * random.uniform(0.4, 1.0) * power
            dark = random.uniform(0.55, 1.0)
            self._launch(self.free_drops, "blood", pos, spray, random.uniform(0.6, 1.4), random.uniform(0.07, 0.2),
                         (0.55 * dark, 0.02, 0.02, 1.0))

    def smoke(self, pos, count, tint=(0.82, 0.8, 0.76), size=0.25, rise=0.9, life=1.3):
        for _ in range(count):
            vel = Vec3(random.uniform(-0.3, 0.3), rise * random.uniform(0.6, 1.2), random.uniform(-0.3, 0.3))
            self._launch(self.free_puffs, "smoke", pos, vel, life * random.uniform(0.7, 1.2), size,
                         (tint[0], tint[1], tint[2], 0.55))

    def dust(self, pos, count=8):
        self.smoke(pos, count, (0.92, 0.78, 0.55), 0.6, 1.4, 1.0)

    def splat(self, x, y, z, size):
        if not self.free_splats:                 # recycle the oldest stain
            oldest = self.splats.pop(0)
            set_visible(oldest.node, False)
            self.free_splats.append(oldest)
        p = self.free_splats.pop()
        p.pos, p.life, p.max_life, p.size = Vec3(x, y + 0.06, z), 28.0, 28.0, size
        p.node.setPos(p.pos)
        p.node.setScale(size)
        p.node.setH(random.uniform(0, 360))
        p.node.setTexture(random.choice(self.textures.splats), 1)
        p.node.setColorScale(1, 1, 1, 0.9)
        set_visible(p.node, True)
        self.splats.append(p)

    def update(self, dt, ground):
        for p in self.active[:]:
            p.life -= dt
            if p.kind == "blood":
                p.vel.y -= 20 * dt
                p.pos += p.vel * dt
                floor = ground(p.pos.x, p.pos.z)
                if p.pos.y <= floor or p.life <= 0:
                    if p.pos.y <= floor and random.random() < 0.18:
                        self.splat(p.pos.x, floor, p.pos.z, random.uniform(0.3, 0.8))
                    self._retire(p, self.free_drops)
                    continue
                p.node.setPos(p.pos)
            else:
                if p.life <= 0:
                    self._retire(p, self.free_puffs)
                    continue
                age = 1 - p.life / p.max_life
                p.pos += p.vel * dt
                p.node.setPos(p.pos)
                p.node.setScale(p.size * (1 + age * 3))
                p.node.setColorScale(p.tint[0], p.tint[1], p.tint[2], p.tint[3] * (1 - age))
        for p in self.splats[:]:
            p.life -= dt
            if p.life <= 0:
                set_visible(p.node, False)
                self.splats.remove(p)
                self.free_splats.append(p)
            elif p.life < 5:
                p.node.setColorScale(1, 1, 1, 0.9 * p.life / 5)

    def _retire(self, p, pool):
        set_visible(p.node, False)
        self.active.remove(p)
        pool.append(p)

    def clear(self):
        for p in self.active[:]:
            self._retire(p, self.free_drops if p.kind == "blood" else self.free_puffs)
        for p in self.splats:
            set_visible(p.node, False)
            self.free_splats.append(p)
        self.splats = []


# --------------------------------------------------------------------------
#  Enemies
# --------------------------------------------------------------------------
class Enemy(Entity):
    """Base for every creature. Bodies are a few baked meshes on plain nodes (cheap to update)."""

    def __init__(self, kind, hp, speed, damage, reach, radius, hit_height, hit_radius, size=1.0, flying=False):
        super().__init__(shader=desert_shader, enabled=False)
        self.kind = kind
        self.max_hp = hp
        self.hp = hp
        self.speed = speed * ENEMY_SPEED * (BOSS_SPEED if kind in BOSS_NAMES else 1.0)
        self.damage = damage
        self.reach = reach
        self.radius = radius
        self.hit_height = hit_height
        self.hit_radius = hit_radius
        self.size = size
        self.flying = flying
        self.dead = False
        self.death_time = 0.0
        self.fall_speed = 0.0
        self.cool = 0.0
        self.flash = 0.0
        self.t = random.uniform(0, 10)
        self.detour = 0.0
        self.detour_sign = 1
        self.phase = "circle"
        self.phase_time = 0.0
        self.next_dive = 4.0
        self.orbit = 0.0
        self.heading = 0.0
        self.sense = SENSE_RANGE[kind]      # how close you must be before it notices you
        self.body = BODY_RADIUS[kind]       # solid circle used to bump into other creatures and you
        self.humanoid = False
        self.boss = False                   # bosses guard a structure (see Camp)
        self.camp = None
        self.returning = False              # a boss heading back home
        self.toss = None                    # velocity while a tornado has thrown it
        self.hidden = False                 # sandworms under the sand can't be seen or shot
        self.swing = 0.0                   # time left in a melee swing
        self.muzzle_flash = None
        self.flash_time = 0.0
        self.aware = False
        self.raiding = False                # the day's motorcycle gang: it comes for you, wherever you are
        self.home_x = self.home_z = 0.0
        self.roam_x = self.roam_z = 0.0
        self.roam_clock = 0.0
        self.gang = None                    # motorcycle bandits riding together
        self.ring = 17.0                    # how wide a biker circles you
        self.circle_dir = 1                 # which way a biker circles
        self.perched = False                # archers on towers and roofs hold their post
        self.bumped = -9.0                  # when a motorcycle you ride last hit it
        self.summon_clock = 0.0             # bosses that call minions: time until the next call
        self.minions = []
        self.recoil = 0.0                   # time left in a gun kick / bowstring snap
        self.flinch = 0.0                   # time left in the "I've been hit" jolt
        self.bike_node = None               # motorcycle bandits' bike (see Humanoid)
        self.net_key = ""                   # co-op: its name on both computers (see Horde)
        self.net_goal = None                # co-op guest: where the host last saw it (x, y, z, heading)
        self.net_vel = (0.0, 0.0)           # ...how fast it was moving then (x, z per second)
        self.net_time = 0.0                 # ...and when that news arrived
        self.fogged = False                 # too far off to see (not drawn - see Game.fog_hide)
        self.idle_dt = 0.0                  # far from everyone, it thinks less often: time saved up till next
        self.legs = []
        self.wings = []
        self.tail = self.attachNewNode("tail")
        self.position = (0, 0, 0)
        self.rotation = (0, 0, 0)
        self.scale = size
        self.color = color.white

    def spawn(self, x, y, z):
        if self.fogged:                  # (a reused body that was last hidden in the fog)
            self.fogged = False
            set_visible(self, True)
        self.net_goal, self.net_vel = None, (0.0, 0.0)
        self.hp = self.max_hp
        self.dead = False
        self.death_time = 0.0
        self.fall_speed = 0.0
        self.cool = 1.0
        self.flash = 0.0
        self.detour = 0.0
        self.phase, self.phase_time, self.next_dive = "circle", 0.0, random.uniform(3, 6)
        self.orbit = random.uniform(0, 2 * math.pi)
        self.aware = self.raiding = False
        self.returning, self.toss, self.hidden = False, None, False
        self.home_x, self.home_z = x, z
        self.roam_x, self.roam_z = x, z
        self.roam_clock = random.uniform(0, 3)
        self.gang, self.perched = None, False
        self.recoil = self.flinch = 0.0
        self.summon_clock, self.minions = 3.0, []
        self.ring, self.circle_dir = random.uniform(13, 22), random.choice((-1, 1))
        if self.bike_node is not None:
            set_visible(self.bike_node, True)     # a rider always arrives on a bike
        self.enabled = True
        self.scale = self.size
        self.color = color.white
        self.position = (x, y, z)
        self.rotation = (0, random.uniform(0, 360), 0)

    def centre(self):
        return Vec3(self.x, self.y + self.hit_height * self.size, self.z)

    def hurt(self, amount):
        """Returns True when this hit kills it."""
        self.hp -= amount
        self.flash = 0.12
        if amount > 0.3:                    # a real blow, not a slow burn
            self.flinch = 0.18
        if self.hp <= 0 and not self.dead:
            self.dead = True
            self.death_time = 0.0
            self.color = color.rgba(0.55, 0.45, 0.42, 1)
            self.animate_rotation(self.death_pose(), 0.45)
            return True
        return False

    def death_pose(self):
        """Creatures flip onto their backs."""
        return 0, self.rotation_y, random.choice((-1, 1)) * 150

    def animate_body(self, rate):
        for pivot, side, k in self.legs:
            pivot.setH(math.sin(self.t * rate + k * 2 + side) * 18)
        for wing, side in self.wings:
            wing.setR(side * math.sin(self.t * rate) * 38)
        if self.swing > 0:                       # stinger strike: the tail whips forward over the back
            self.tail.setP(-55 * math.sin(math.pi * (1 - self.swing / 0.4)))
        else:
            self.tail.setP(math.sin(self.t * 3) * 6)

    def add_legs(self, count, spacing, start_z, hip_y, hip_x, reach, drop, thick, col):
        for s in (-1, 1):
            for k in range(count):
                pivot = self.attachNewNode("leg")
                pivot.setPos(hip_x * s, hip_y, start_z - k * spacing)
                leg = MeshBuilder()
                knee = (reach * 0.58 * s, 0.16, 0.0)
                ankle = (reach * 0.92 * s, -drop * 0.8, 0.06)
                tip = mix(col, (0, 0, 0), 0.5)
                leg.ball((0, 0, 0), thick * 1.5, col)                                           # hip joint
                leg.tube((0, 0, 0), knee, thick, thick * 0.85, col, 6)                         # upper leg
                leg.ball(knee, thick * 1.15, mix(col, (1, 1, 1), 0.08))                         # knee
                leg.tube(knee, ankle, thick * 0.85, thick * 0.55, col, 6)                      # lower leg
                leg.tube(ankle, (reach * s, -drop, 0.1), thick * 0.55, thick * 0.12, tip, 5)    # hooked tip
                for k2 in (0.35, 0.65):                                                         # little spines
                    spot = tuple(knee[i] + (ankle[i] - knee[i]) * k2 for i in range(3))
                    leg.tube(spot, (spot[0] + 0.02 * s, spot[1] + thick * 1.2, spot[2] - 0.03), thick * 0.25, 0.0,
                             tip, 3)
                leg.node(pivot)
                self.legs.append((pivot, s, k))


class Scorpion(Enemy):
    BODY = (0.30, 0.13, 0.08)
    DARK = (0.18, 0.08, 0.05)

    def __init__(self, kind="scorpion"):
        if kind == "scorpion_king":
            super().__init__(kind, hp=34, speed=8.0, damage=30, reach=4.2, radius=1.7, hit_height=0.7,
                             hit_radius=1.4, size=2.2)
            self.boss = True
            body_col, dark_col = (0.55, 0.40, 0.08), (0.20, 0.12, 0.03)
        elif kind == "giant":
            super().__init__(kind, hp=12, speed=4.6, damage=22, reach=4.2, radius=1.6, hit_height=0.7,
                             hit_radius=1.35, size=2.3)
            body_col, dark_col = (0.22, 0.10, 0.12), (0.12, 0.05, 0.07)
        else:
            super().__init__(kind, hp=3, speed=5.8, damage=10, reach=2.5, radius=0.8, hit_height=0.6,
                             hit_radius=1.1, size=1.35)
            body_col, dark_col = self.BODY, self.DARK
        body = MeshBuilder()
        light_col = mix(body_col, (1, 0.9, 0.7), 0.18)
        for k in range(6):                                   # segmented armour plates down the back
            z = 0.75 - k * 0.27
            body.ball((0, 0.55 + 0.03 * math.sin(k), z), (1.0 - k * 0.05, 0.48, 0.42),
                      body_col if k % 2 else light_col)
            body.box((0, 0.78, z - 0.12), (0.7 - k * 0.04, 0.035, 0.05), dark_col)           # plate seams
        body.ball((0, 0.5, 0.0), (0.9, 0.36, 1.4), mix(body_col, (0, 0, 0), 0.25))          # belly
        body.ball((0, 0.56, 0.95), (0.78, 0.38, 0.55), dark_col)                            # head shield
        for s in (-1, 1):                                     # small mouth pincers
            body.tube((0.1 * s, 0.48, 1.2), (0.16 * s, 0.42, 1.42), 0.05, 0.02, light_col, 5)
            # the big claws: an arm, a swollen hand and two pincer fingers
            body.tube((0.3 * s, 0.55, 0.95), (0.75 * s, 0.62, 1.4), 0.12, 0.1, body_col, 7)
            body.ball((0.75 * s, 0.62, 1.4), 0.13, light_col)                                # elbow
            body.tube((0.75 * s, 0.62, 1.4), (0.95 * s, 0.6, 1.72), 0.11, 0.13, body_col, 7)
            body.ball((1.0 * s, 0.6, 1.92), (0.42, 0.3, 0.55), dark_col)                     # hand
            body.tube((1.08 * s, 0.62, 2.12), (1.0 * s, 0.66, 2.55), 0.1, 0.02, dark_col, 6)  # outer finger
            body.tube((0.9 * s, 0.6, 2.12), (0.96 * s, 0.58, 2.48), 0.08, 0.02, light_col, 6)  # inner finger
        body.node(self)
        eyes = MeshBuilder()
        for s in (-1, 1):
            eyes.ball((0.16 * s, 0.76, 1.12), 0.09, (1.0, 0.2, 0.1))
            eyes.ball((0.38 * s, 0.7, 1.0), 0.05, (1.0, 0.3, 0.1))                           # side eyes
        glowing(eyes.node(self), fog=True)
        self.add_legs(4, 0.34, 0.5, 0.55, 0.42, 1.1, 0.55, 0.065, dark_col)
        self.tail.setPos(0, 0.6, -0.7)
        tail = MeshBuilder()
        joints = [(0, 0.3, -0.4), (0, 0.72, -0.62), (0, 1.15, -0.62), (0, 1.52, -0.42), (0, 1.76, -0.08),
                  (0, 1.82, 0.28)]
        for k, (a, b) in enumerate(zip(joints, joints[1:])):  # each tail segment a little smaller
            r = 0.34 - k * 0.04
            tail.ball(a, (r, r * 0.9, r), body_col if k % 2 else light_col)
            tail.tube(a, b, r * 0.8, r * 0.7, dark_col, 7)
        tail.ball((0, 1.78, 0.42), (0.22, 0.2, 0.3), (0.62, 0.36, 0.12))                    # venom bulb
        tail.tube((0, 1.76, 0.6), (0, 1.55, 0.82), 0.09, 0.03, (0.12, 0.06, 0.03), 6)       # curved stinger
        tail.tube((0, 1.55, 0.82), (0, 1.32, 0.86), 0.03, 0.0, (0.12, 0.06, 0.03), 5)
        tail.node(self.tail)
        if kind == "scorpion_king":              # a golden crown of spikes on its back
            crown = MeshBuilder()
            for k in range(5):
                a = k / 5 * 2 * math.pi
                crown.tube((math.sin(a) * 0.3, 0.95, 0.85 + math.cos(a) * 0.25),
                           (math.sin(a) * 0.38, 1.3, 0.85 + math.cos(a) * 0.3), 0.07, 0.0, (1.0, 0.8, 0.2), 5)
            glowing(crown.node(self), fog=True)


class Beetle(Enemy):
    """Slow, armoured and able to chew through your walls."""

    def __init__(self, kind="beetle"):
        if kind == "cave_mother":
            super().__init__(kind, hp=30, speed=7.0, damage=28, reach=3.6, radius=1.7, hit_height=0.75,
                             hit_radius=1.45, size=1.8)
            self.boss = True
            shell, under = (0.36, 0.10, 0.30), (0.14, 0.05, 0.12)
        else:
            super().__init__(kind, hp=8, speed=3.6, damage=18, reach=3.0, radius=1.3, hit_height=0.75,
                             hit_radius=1.4, size=1.25)
            shell, under = (0.12, 0.20, 0.22), (0.08, 0.10, 0.12)
        body = MeshBuilder()
        sheen = mix(shell, (0.7, 0.9, 1.0), 0.25)
        for s in (-1, 1):                                                            # two wing-case halves
            body.ball((0.42 * s, 0.86, -0.15), (0.92, 0.98, 2.15), shell)
            body.ball((0.5 * s, 1.08, -0.3), (0.5, 0.45, 1.5), sheen)                # glossy highlight ridge
            for k in range(3):                                                        # ridges along each half
                body.tube((0.42 * s + 0.18 * (k - 1), 1.2 - abs(k - 1) * 0.12, 0.7),
                          (0.42 * s + 0.18 * (k - 1), 1.05 - abs(k - 1) * 0.12, -1.05), 0.025, 0.02,
                          mix(shell, (0, 0, 0), 0.4), 4)
        body.box((0, 1.25, -0.15), (0.05, 0.12, 2.0), (0.03, 0.05, 0.06))             # the seam between them
        body.ball((0, 0.62, -0.1), (1.5, 0.6, 2.0), under)                           # underside
        body.ball((0, 0.78, 0.98), (1.1, 0.72, 0.62), mix(shell, (0, 0, 0), 0.2))    # head shield
        body.ball((0, 0.6, 1.25), (0.8, 0.55, 0.55), under)                          # head
        horn = [(0, 0.85, 1.35), (0, 1.25, 1.85), (0, 1.75, 2.1), (0, 2.05, 1.95)]   # a curved horn
        for k, (a, b) in enumerate(zip(horn, horn[1:])):
            body.tube(a, b, 0.17 - k * 0.05, 0.12 - k * 0.05, (0.38, 0.32, 0.22), 7)
        for s in (-1, 1):
            body.tube((0.35 * s, 1.0, 1.2), (0.5 * s, 1.35, 1.55), 0.07, 0.0, (0.38, 0.32, 0.22), 5)  # side horns
            body.tube((0.3 * s, 0.45, 1.45), (0.55 * s, 0.35, 1.95), 0.08, 0.02, (0.3, 0.25, 0.15), 5)  # jaws
            body.tube((0.25 * s, 0.75, 1.55), (0.7 * s, 1.05, 2.1), 0.02, 0.012, (0.15, 0.12, 0.1), 4)  # antenna
            body.ball((0.7 * s, 1.05, 2.1), 0.05, (0.15, 0.12, 0.1))
        body.node(self)
        eyes = MeshBuilder()
        for s in (-1, 1):
            eyes.ball((0.35 * s, 0.8, 1.42), 0.12, (1.0, 0.65, 0.1))
        glowing(eyes.node(self), fog=True)
        self.add_legs(3, 0.6, 0.6, 0.6, 0.6, 1.3, 0.6, 0.11, under)


class Vulture(Enemy):
    """Circles overhead, then dives. Cannot reach you under a roof."""

    def __init__(self, kind="vulture"):
        roc = kind == "roc"
        super().__init__(kind, hp=16 if roc else 2, speed=17.0 if roc else 11.0, damage=8, reach=2.2, radius=0.6,
                         hit_height=0.0, hit_radius=0.9 if roc else 1.2, size=4.5 if roc else 1.2, flying=True)
        if roc:     # the giant night vulture: black feathers, a bald red head and huge yellow talons
            feather, dark, skin = (0.14, 0.11, 0.10), (0.06, 0.05, 0.05), (0.75, 0.22, 0.18)
            talons = MeshBuilder()
            for s in (-1, 1):
                talons.tube((0.2 * s, -0.25, 0.1), (0.25 * s, -0.75, 0.05), 0.07, 0.05, (0.85, 0.7, 0.25), 5)
                for k in (-1, 0, 1):
                    talons.tube((0.25 * s, -0.75, 0.05), (0.25 * s + k * 0.12, -0.85, 0.22), 0.04, 0.0,
                                (0.15, 0.12, 0.1), 4)
            talons.node(self)
        else:
            feather, dark, skin = (0.30, 0.22, 0.17), (0.17, 0.12, 0.10), (0.85, 0.55, 0.5)
        body = MeshBuilder()
        ruff = (0.32, 0.28, 0.27) if roc else (0.88, 0.84, 0.76)
        beak = (0.95, 0.85, 0.45)
        body.ball((0, 0, 0), (0.6, 0.55, 1.2), feather)
        body.ball((0, -0.12, 0.1), (0.5, 0.4, 0.9), mix(feather, (1, 1, 1), 0.12))     # paler belly
        for k in range(4):                                                             # layered back feathers
            body.slab((0.0, 0.25 - k * 0.02, 0.35 - k * 0.25), (0.0, 0.2 - k * 0.02, 0.05 - k * 0.25),
                      0.62 - k * 0.06, 0.05, dark if k % 2 else feather)
        body.ball((0, 0.12, 0.55), (0.42, 0.36, 0.3), ruff)                           # fluffy neck ruff
        body.tube((0, 0.1, 0.5), (0, 0.35, 0.95), 0.11, 0.08, skin, 7)               # bare neck
        body.ball((0, 0.4, 1.05), (0.28, 0.25, 0.35), skin)                          # bald head
        body.ball((0, 0.47, 1.02), (0.2, 0.12, 0.22), mix(skin, (0, 0, 0), 0.2))     # brow
        body.tube((0, 0.38, 1.2), (0, 0.36, 1.4), 0.07, 0.05, beak, 6)               # hooked beak
        body.tube((0, 0.36, 1.4), (0, 0.25, 1.48), 0.05, 0.0, (0.25, 0.2, 0.12), 5)
        for k in range(5):                                                            # tail feathers fanned out
            a = (k - 2) * 0.22
            body.slab((0, 0, -0.5), (math.sin(a) * 0.4, -0.05, -0.5 - math.cos(a) * 0.8), 0.22, 0.04,
                      dark if k % 2 else feather)
        body.node(self)
        for s in (-1, 1):
            pivot = self.attachNewNode("wing")
            pivot.setPos(0.25 * s, 0.1, 0.1)
            wing = MeshBuilder()
            wing.slab((0, 0, 0), (1.3 * s, 0.05, -0.15), 0.9, 0.06, feather)                 # inner wing
            wing.slab((0.1 * s, -0.02, -0.25), (1.25 * s, 0.02, -0.4), 0.45, 0.05, dark)     # covert feathers
            wing.slab((1.3 * s, 0.05, -0.15), (2.1 * s, -0.05, -0.35), 0.75, 0.05, dark)     # outer wing
            for k in range(5):                                                                # fingered tips
                a = -0.35 + k * 0.17
                start = (2.0 * s, -0.04, -0.25 + (k - 2) * 0.13)
                wing.slab(start, (start[0] + math.cos(a) * 0.65 * s, -0.1 - k * 0.02,
                                  start[2] + math.sin(a) * 0.65 - 0.1), 0.13, 0.03,
                          dark if k % 2 else mix(dark, (0, 0, 0), 0.3))
            wing.node(pivot)
            self.wings.append((pivot, s))


def motorcycle_mesh(parent, kind="bike"):
    """A desert motorcycle (front towards +z) in the colours of its kind (see BIKES).
    Returns its root node and the two wheel hubs."""
    root = parent.attachNewNode("motorcycle")
    look = BIKES[kind]
    frame, chrome, tyre = look["frame"], look["trim"], (0.07, 0.07, 0.07)
    bike = MeshBuilder()
    if kind == "scrambler":                                                       # off-road: tall knobbly mudguard
        bike.box((0, 1.0, 0.9), (0.22, 0.05, 0.5), frame)
        bike.tube((-0.2, 0.4, -0.2), (-0.24, 0.48, -1.0), 0.06, 0.05, chrome, 6)  # twin exhausts
    elif kind == "racer":                                                         # racing fairing and a white stripe
        bike.box((0, 0.95, 0.62), (0.4, 0.38, 0.34), frame)
        bike.box((0, 1.17, 0.5), (0.3, 0.12, 0.08), (0.55, 0.75, 0.95))           # windscreen
        bike.box((0, 0.77, 0.1), (0.1, 0.02, 1.0), chrome)
    elif kind == "phantom":                                                       # long, low and mean
        bike.box((0, 0.95, 0.62), (0.4, 0.38, 0.34), frame)
        bike.box((0, 0.55, -0.6), (0.34, 0.14, 0.6), frame)
        for s in (-1, 1):
            bike.tube((0.2 * s, 0.4, -0.2), (0.26 * s, 0.5, -1.05), 0.065, 0.055, chrome, 6)
    bike.box((0, 0.6, 0.1), (0.3, 0.32, 1.1), frame)                              # tank and body
    bike.box((0, 0.6, 0.1), (0.3, 0.32, 1.1), frame)                              # tank and body
    bike.box((0, 0.83, -0.3), (0.34, 0.1, 0.7), (0.12, 0.09, 0.07))               # seat
    bike.box((0, 0.42, 0.0), (0.26, 0.24, 0.5), (0.25, 0.25, 0.28))               # engine
    bike.tube((0, 0.5, 0.82), (0, 1.15, 0.7), 0.045, 0.045, chrome, 6)            # front fork
    bike.tube((-0.36, 1.15, 0.68), (0.36, 1.15, 0.68), 0.03, 0.03, chrome, 6)     # handlebar
    for s in (-1, 1):
        bike.tube((0.3 * s, 1.15, 0.68), (0.4 * s, 1.15, 0.68), 0.045, 0.045, (0.1, 0.1, 0.1), 6)   # grips
    bike.tube((0.2, 0.4, -0.2), (0.24, 0.48, -1.0), 0.06, 0.05, chrome, 6)        # exhaust pipe
    bike.box((0, 0.72, -0.8), (0.3, 0.06, 0.45), frame)                           # rear mudguard
    bike.node(root)
    light = MeshBuilder()
    light.ball((0, 0.95, 0.86), 0.2, (1.0, 0.95, 0.7))
    if look["glow"] is not None:                                                  # glowing side stripes
        for s in (-1, 1):
            light.box((0.155 * s, 0.62, 0.1), (0.02, 0.05, 1.0), look["glow"])
            light.box((0.175 * s, 0.55, -0.6), (0.02, 0.04, 0.55), look["glow"])
    glowing(light.node(root), fog=True)
    wheels = []
    for z in (0.85, -0.78):
        hub = root.attachNewNode("wheel")
        hub.setPos(0, 0.36, z)
        wheel = MeshBuilder()
        wheel.tube((-0.09, 0, 0), (0.09, 0, 0), 0.36, 0.36, tyre, 14)
        wheel.box((0, 0, 0), (0.2, 0.56, 0.06), chrome)                          # spokes
        wheel.box((0, 0, 0), (0.2, 0.06, 0.56), chrome)
        wheel.node(hub)
        wheels.append(hub)
    return root, wheels


class Waypoint:
    """A marker you place with the middle mouse button: a beam of light in the world and a pin on the compass."""

    def __init__(self, x, y, z, colour, world_root, hud_root, textures):
        self.x, self.y, self.z = x, y, z
        self.colour = colour
        self.net_id = None              # co-op: the same waypoint's name on both computers
        tint = tuple(v / 255 for v in WAYPOINT_COLOURS[colour])
        beam = MeshBuilder()                                   # a tall beam, visible from far across the dunes
        beam.add(cylinder_data(10, 0.35, 0.12, 90.0, False), (*tint, 0.45))
        self.beam = additive(glowing(beam.node(world_root)))
        self.beam.setPos(x, y, z)
        self.beam.setDepthWrite(False)
        self.glow = additive(glowing(quad_node(world_root, textures.glow, 5.0, (*tint, 0.9))))
        self.glow.setPos(x, y + 0.8, z)
        self.icon = Entity(parent=hud_root, model="quad", texture=textures.waypoints[colour], y=0.447, scale=0.045,
                           z=-0.03)
        self.label = Text(parent=hud_root, text="", origin=(0, 0.5), y=0.398, scale=0.75,
                          color=color.rgb32(*WAYPOINT_COLOURS[colour]), z=-0.03)

    def remove(self):
        self.beam.removeNode()
        self.glow.removeNode()
        destroy(self.icon)
        destroy(self.label)

    def show(self, on):
        """Hide the waypoints of a land you've left (they come back when you return)."""
        set_visible(self.beam, on)
        set_visible(self.glow, on)
        self.icon.enabled = on
        self.label.enabled = on


class Motorcycle:
    """A bike left behind by a dead motorcycle bandit. Walk up to it and press F to ride it."""

    def __init__(self, parent, x, y, z, heading, kind="bike"):
        self.kind = kind
        self.top, self.accel = BIKES[kind]["top"], BIKES[kind]["accel"]
        self.root, self.wheels = motorcycle_mesh(parent, kind)
        self.root.setShaderInput("shine", 0.7)    # paint and chrome
        self.x, self.y, self.z = x, y, z
        self.heading = heading          # degrees, same convention as an entity's rotation_y
        self.speed = 0.0
        self.lean = 12.0                # parked bikes lean on their kickstand
        self.spin = 0.0
        self.seat = 0.0                 # how much higher you sit than standing (animals carry you higher)
        self.tune = {"engine": 0, "springs": 0, "frame": 0}    # bike tuner upgrades (your main bike only)
        self.pennant = None             # the little flag that marks your main bike
        self.place()

    def retune(self):
        """Engine upgrades: +15% top speed and +20% pick-up per level."""
        level = self.tune["engine"]
        self.top = BIKES[self.kind]["top"] * (1 + 0.15 * level)
        self.accel = BIKES[self.kind]["accel"] * (1 + 0.2 * level)

    def mark(self, on):
        """A tall pennant on the back marks your main bike, so you can spot it from afar."""
        if self.pennant is not None:
            self.pennant.removeNode()
            self.pennant = None
        if not on:
            return
        self.pennant = self.root.attachNewNode("pennant")
        mb = MeshBuilder()
        mb.tube((0, 0.7, -0.75), (0, 2.3, -0.85), 0.012, 0.01, (0.2, 0.2, 0.22), 5)
        mb.slab((0, 2.25, -0.86), (0, 2.25, -1.45), 0.32, 0.01, (0.95, 0.75, 0.15))
        mb.slab((0, 2.06, -0.86), (0, 2.06, -1.3), 0.06, 0.012, (0.8, 0.15, 0.1))
        glowing(mb.node(self.pennant))

    def place(self, tilt=None):
        rad = math.radians(self.heading)        # (x, z) is the seat: the bike's centre is a little ahead
        self.root.setPos(self.x + math.sin(rad) * 0.3, self.y, self.z + math.cos(rad) * 0.3)
        self.root.setHpr(-self.heading, 0, self.lean if tilt is None else tilt)     # ursina flips heading

    def animate(self, dt):
        self.spin += self.speed * dt / 0.36
        for hub in self.wheels:
            hub.setP(math.degrees(self.spin))

    def remove(self):
        self.root.removeNode()


def animal_mesh(parent, kind):
    """A horse or a camel (head towards +z), standing at the origin. Returns its root and four leg pivots."""
    root = parent.attachNewNode(kind)
    mb = MeshBuilder()
    if kind == "camel":
        coat, dark = (0.78, 0.62, 0.40), (0.50, 0.38, 0.24)
        hip, leg_len = 1.55, 1.55
        mb.ball((0, 1.75, 0), (0.95, 0.85, 2.0), coat)                                  # body
        mb.ball((0, 2.25, -0.1), (0.75, 0.75, 0.9), coat)                               # the hump
        mb.box((0, 2.42, -0.1), (0.95, 0.08, 0.9), (0.65, 0.16, 0.14))                  # striped blanket
        mb.box((0, 2.43, -0.1), (0.97, 0.081, 0.25), (0.92, 0.75, 0.25))
        mb.tube((0, 1.85, 0.85), (0, 2.1, 1.55), 0.2, 0.16, coat, 8)                    # neck: out...
        mb.tube((0, 2.1, 1.55), (0, 2.75, 1.7), 0.16, 0.14, coat, 8)                    # ...and up
        mb.tube((0, 2.8, 1.65), (0, 2.7, 2.1), 0.16, 0.11, coat, 8)                     # head and long muzzle
        for s in (-1, 1):
            mb.ball((0.09 * s, 2.95, 1.62), (0.06, 0.12, 0.06), dark)                   # ears
        mb.tube((0, 1.8, -0.95), (0, 1.1, -1.15), 0.06, 0.03, dark, 5)                  # tail
    else:
        coat, dark = (0.42, 0.26, 0.15), (0.12, 0.09, 0.07)
        hip, leg_len = 0.95, 0.95
        mb.ball((0, 1.05, 0), (0.7, 0.72, 1.6), coat)                                   # body
        mb.box((0, 1.4, -0.05), (0.62, 0.1, 0.6), (0.30, 0.18, 0.10))                   # saddle
        mb.box((0, 1.36, -0.05), (0.75, 0.04, 0.75), (0.16, 0.30, 0.52))                # saddle blanket
        mb.tube((0, 1.25, 0.6), (0, 1.85, 0.95), 0.22, 0.16, coat, 8)                   # neck
        mb.tube((0, 1.85, 0.95), (0, 1.6, 1.4), 0.15, 0.1, coat, 8)                     # head
        mb.tube((0, 1.45, 0.55), (0, 1.95, 0.9), 0.06, 0.05, dark, 5)                   # mane
        for s in (-1, 1):
            mb.tube((0.07 * s, 1.95, 0.95), (0.08 * s, 2.1, 0.9), 0.035, 0.01, coat, 4)  # ears
        mb.tube((0, 1.2, -0.75), (0, 0.55, -1.0), 0.08, 0.04, dark, 5)                  # tail
    mb.node(root)
    legs = []
    for x, z, phase in ((-0.22, 0.55, 0.0), (0.22, 0.55, math.pi), (-0.22, -0.55, math.pi), (0.22, -0.55, 0.0)):
        pivot = root.attachNewNode("leg")
        pivot.setPos(x * (1.3 if kind == "camel" else 1.0), hip, z * (1.3 if kind == "camel" else 1.0))
        leg = MeshBuilder()
        leg.tube((0, 0, 0), (0, -leg_len * 0.55, 0.03), 0.09, 0.07, coat, 6)
        leg.tube((0, -leg_len * 0.55, 0.03), (0, -leg_len, 0), 0.065, 0.06, coat, 6)
        leg.cylinder((0, -leg_len, 0), 0.08, 0.08, dark, 6)                              # hoof / pad
        leg.node(pivot)
        legs.append((pivot, phase))
    return root, legs


class AnimalMount:
    """A horse or a camel you can ride: steered just like a motorcycle, legs galloping instead of wheels."""

    def __init__(self, parent, x, y, z, heading, kind="horse"):
        self.kind = kind
        info = MOUNTS[kind]
        self.top, self.accel, self.seat = info["top"], info["accel"], info["seat"]
        self.root, self.legs = animal_mesh(parent, kind)
        self.wheels = []
        self.x, self.y, self.z = x, y, z
        self.heading = heading
        self.speed = 0.0
        self.lean = 0.0
        self.spin = 0.0
        self.walking = False            # left alone, a camel wanders (see Game.camel_life)
        self.wander_clock = random.uniform(0, 5)
        self.place()

    def place(self, tilt=None):
        self.root.setPos(self.x, self.y, self.z)
        self.root.setHpr(-self.heading, 0, (self.lean if tilt is None else 0.0) * 0.4)   # leans a little in turns

    def animate(self, dt):
        """Legs swing faster the faster it goes; standing still they come to rest."""
        pace = clamp(abs(self.speed) / 4.0, 0.0, 1.0)
        self.spin += dt * (3.0 + abs(self.speed) * 0.7)
        for pivot, phase in self.legs:
            pivot.setP(math.sin(self.spin + phase) * 32 * pace)

    def remove(self):
        self.root.removeNode()


def make_mount(parent, x, y, z, heading, kind):
    """A motorcycle - or a horse or camel."""
    if kind in MOUNTS:
        return AnimalMount(parent, x, y, z, heading, kind)
    return Motorcycle(parent, x, y, z, heading, kind)


def four_legs(root, hip, length, spread_x, front_z, back_z, thick, col, paw):
    """Four leg pivots hanging from the hips (they swing to walk). Returns [(pivot, phase)]."""
    legs = []
    for x, z, phase in ((-spread_x, front_z, 0.0), (spread_x, front_z, math.pi),
                        (-spread_x, back_z, math.pi), (spread_x, back_z, 0.0)):
        pivot = root.attachNewNode("leg")
        pivot.setPos(x, hip, z)
        leg = MeshBuilder()
        leg.tube((0, 0, 0), (0, -length * 0.55, 0.02), thick, thick * 0.8, col, 6)
        leg.tube((0, -length * 0.55, 0.02), (0, -length, 0), thick * 0.75, thick * 0.65, col, 6)
        leg.cylinder((0, -length, 0.03), thick * 0.9, thick * 0.6, paw, 6)
        leg.node(pivot)
        legs.append((pivot, phase))
    return legs


def pet_mesh(parent, kind):
    """A friendly animal (head towards +z) standing at the origin. Returns its root, leg pivots and wiggle
    nodes (a snake's body segments, or a tail that wags)."""
    root = parent.attachNewNode(kind)

    def orb(builder, pos, radius, col):           # a ball given by its radius (ball() takes a diameter)
        size = tuple(r * 2 for r in radius) if isinstance(radius, tuple) else radius * 2
        builder.ball(pos, size, col)

    mb = MeshBuilder()
    legs, wiggle = [], []
    eye = (0.05, 0.04, 0.03)
    if kind == "rabbit":
        fur, light = (0.62, 0.52, 0.40), (0.86, 0.80, 0.70)
        orb(mb, (0, 0.3, -0.05), (0.27, 0.25, 0.38), fur)                               # body
        orb(mb, (0, 0.24, 0.05), (0.2, 0.17, 0.26), light)                              # pale belly
        orb(mb, (0, 0.46, 0.28), (0.15, 0.15, 0.18), fur)                               # head
        orb(mb, (0, 0.43, 0.42), (0.07, 0.06, 0.06), light)                             # muzzle
        orb(mb, (0, 0.45, 0.47), 0.025, (0.75, 0.45, 0.45))                             # pink nose
        for s in (-1, 1):
            orb(mb, (0.1 * s, 0.5, 0.36), 0.03, eye)
            mb.slab((0.05 * s, 0.56, 0.24), (0.09 * s, 0.92, 0.16), 0.09, 0.03, fur)    # long ears
            mb.slab((0.05 * s, 0.6, 0.245), (0.085 * s, 0.86, 0.17), 0.05, 0.035, (0.85, 0.62, 0.58))
            orb(mb, (0.13 * s, 0.17, -0.2), (0.09, 0.12, 0.2), fur)                     # big back feet
        orb(mb, (0, 0.36, -0.42), 0.09, (0.97, 0.96, 0.94))                             # cotton tail
        legs = four_legs(root, 0.2, 0.2, 0.09, 0.18, 0.05, 0.035, fur, light)
        for pivot, _ in legs[2:]:                     # (the back legs are the big folded feet)
            pivot.removeNode()
        legs = legs[:2]
    elif kind == "snake":
        scales, belly = (0.62, 0.50, 0.30), (0.85, 0.76, 0.52)
        orb(mb, (0, 0.1, 0.12), (0.12, 0.08, 0.17), scales)                             # head
        orb(mb, (0, 0.08, 0.2), (0.08, 0.05, 0.08), belly)
        for s in (-1, 1):
            orb(mb, (0.07 * s, 0.14, 0.17), 0.025, eye)
        mb.tube((0, 0.08, 0.27), (0, 0.07, 0.38), 0.012, 0.004, (0.75, 0.15, 0.2), 3)   # flicking tongue
        for k in range(14):                                   # the body: a chain of segments that slither
            seg = root.attachNewNode("seg")
            seg.setPos(0, 0, -k * 0.13)
            r = 0.085 - max(0, k - 8) * 0.012
            part = MeshBuilder()
            orb(part, (0, 0.07, 0), (r, r * 0.8, 0.1), scales if k % 3 else (0.36, 0.26, 0.16))   # banded
            part.node(seg)
            wiggle.append(seg)
    elif kind == "roadrunner":
        feather, dark, pale = (0.45, 0.36, 0.26), (0.18, 0.16, 0.15), (0.86, 0.82, 0.74)
        orb(mb, (0, 0.72, 0), (0.2, 0.2, 0.36), feather)                                # body
        orb(mb, (0, 0.66, 0.08), (0.15, 0.15, 0.24), pale)                              # pale breast
        mb.tube((0, 0.8, 0.22), (0, 1.0, 0.33), 0.1, 0.08, feather, 6)                 # neck
        orb(mb, (0, 1.04, 0.36), (0.1, 0.1, 0.13), feather)                             # head
        mb.tube((0, 1.03, 0.45), (0, 0.99, 0.68), 0.03, 0.006, (0.3, 0.28, 0.24), 5)   # long beak
        for k in range(4):                                                              # shaggy crest
            mb.tube((0, 1.1, 0.33 - k * 0.04), (0, 1.22 - k * 0.02, 0.24 - k * 0.06), 0.025, 0.005, dark, 3)
        for s in (-1, 1):
            orb(mb, (0.07 * s, 1.07, 0.4), 0.022, eye)
            orb(mb, (0.075 * s, 1.07, 0.37), (0.01, 0.025, 0.05), (0.4, 0.6, 0.9))      # blue-and-red eye patch
            mb.slab((0.17 * s, 0.75, 0.1), (0.19 * s, 0.7, -0.3), 0.18, 0.04, dark)     # folded wings
        tail = root.attachNewNode("tail")
        tail.setPos(0, 0.76, -0.3)
        tb = MeshBuilder()
        tb.slab((0, 0, 0), (0, 0.32, -0.62), 0.13, 0.03, dark)                          # long upturned tail
        tb.slab((0, 0, 0), (0, 0.25, -0.55), 0.1, 0.04, feather)
        tb.node(tail)
        wiggle.append(tail)
        for s in (-1, 1):                                                               # two long running legs
            pivot = root.attachNewNode("leg")
            pivot.setPos(0.08 * s, 0.6, 0.0)
            leg = MeshBuilder()
            leg.tube((0, 0, 0), (0, -0.3, -0.05), 0.035, 0.02, (0.45, 0.42, 0.38), 5)
            leg.tube((0, -0.3, -0.05), (0, -0.6, 0.02), 0.02, 0.018, (0.45, 0.42, 0.38), 5)
            leg.tube((0, -0.6, 0.02), (0, -0.6, 0.14), 0.02, 0.008, (0.45, 0.42, 0.38), 3)   # toes
            leg.node(pivot)
            legs.append((pivot, 0.0 if s < 0 else math.pi))
    elif kind == "coyote":
        fur, light, dark = (0.66, 0.55, 0.42), (0.86, 0.80, 0.70), (0.25, 0.20, 0.17)
        orb(mb, (0, 0.72, -0.05), (0.27, 0.28, 0.62), fur)                              # body
        orb(mb, (0, 0.66, 0.1), (0.2, 0.2, 0.45), light)                                # pale belly
        mb.tube((0, 0.8, 0.45), (0, 0.95, 0.65), 0.15, 0.12, fur, 7)                    # neck
        orb(mb, (0, 0.98, 0.72), (0.15, 0.15, 0.17), fur)                               # head
        mb.tube((0, 0.95, 0.8), (0, 0.9, 1.04), 0.08, 0.035, light, 6)                  # narrow snout
        orb(mb, (0, 0.91, 1.04), 0.03, dark)                                            # nose
        for s in (-1, 1):
            orb(mb, (0.07 * s, 1.03, 0.84), 0.022, (0.55, 0.42, 0.12))                  # amber eyes
            mb.tube((0.08 * s, 1.08, 0.7), (0.1 * s, 1.26, 0.66), 0.05, 0.008, fur, 4)  # big pointed ears
        tail = root.attachNewNode("tail")
        tail.setPos(0, 0.78, -0.6)
        tb = MeshBuilder()
        tb.tube((0, 0, 0), (0, -0.25, -0.35), 0.06, 0.09, fur, 6)                       # bushy tail...
        tb.tube((0, -0.25, -0.35), (0, -0.4, -0.55), 0.09, 0.03, dark, 6)               # ...with a black tip
        tb.node(tail)
        wiggle.append(tail)
        legs = four_legs(root, 0.62, 0.62, 0.13, 0.4, -0.45, 0.05, fur, dark)
    else:                                                                               # bison
        hide, shag, horn = (0.36, 0.24, 0.15), (0.22, 0.14, 0.09), (0.15, 0.13, 0.11)
        orb(mb, (0, 1.3, -0.35), (0.7, 0.72, 1.25), hide)                               # body
        orb(mb, (0, 1.62, 0.45), (0.82, 0.88, 0.75), shag)                              # the great shaggy hump
        orb(mb, (0, 1.2, 1.05), (0.42, 0.5, 0.45), shag)                                # head, held low
        orb(mb, (0, 1.08, 1.4), (0.28, 0.25, 0.2), (0.18, 0.12, 0.08))                  # muzzle
        orb(mb, (0, 0.82, 1.2), (0.22, 0.3, 0.18), shag)                                # beard
        for s in (-1, 1):
            orb(mb, (0.3 * s, 1.3, 1.25), 0.04, eye)
            mb.tube((0.32 * s, 1.45, 1.05), (0.52 * s, 1.5, 1.1), 0.07, 0.05, horn, 5)   # short curved horns
            mb.tube((0.52 * s, 1.5, 1.1), (0.55 * s, 1.68, 1.15), 0.05, 0.01, horn, 5)
        tail = root.attachNewNode("tail")
        tail.setPos(0, 1.5, -1.5)
        tb = MeshBuilder()
        tb.tube((0, 0, 0), (0, -0.65, -0.12), 0.05, 0.03, hide, 5)
        orb(tb, (0, -0.7, -0.12), (0.07, 0.15, 0.07), shag)                             # tufted end
        tb.node(tail)
        wiggle.append(tail)
        legs = four_legs(root, 1.0, 1.0, 0.36, 0.55, -1.05, 0.12, hide, horn)
    mb.node(root)
    return root, legs, wiggle


class Helicopter:
    """The rescue helicopter (nose towards +z, skids at the origin): red and white, blades turning, and a rope
    ladder it lets down for you."""

    def __init__(self, parent):
        self.root = parent.attachNewNode("helicopter")
        red, white, dark, glass = (0.78, 0.13, 0.1), (0.92, 0.9, 0.86), (0.16, 0.16, 0.17), (0.5, 0.72, 0.84)
        mb = MeshBuilder()
        mb.ball((0, 2.2, 0.2), (3.0, 2.6, 5.6), red)                                     # the cabin
        mb.ball((0, 2.45, 2.1), (2.4, 1.9, 2.4), glass)                                  # the big cockpit window
        mb.box((0, 3.55, -0.6), (1.6, 0.8, 2.6), white)                                  # engine housing
        mb.box((1.42, 2.15, 0.1), (0.12, 1.3, 1.4), dark)                                # the open side door
        mb.box((-1.42, 2.15, 0.1), (0.12, 1.1, 1.2), white)                              # a white cross panel
        mb.box((-1.5, 2.15, 0.1), (0.04, 0.8, 0.22), red)
        mb.box((-1.5, 2.15, 0.1), (0.04, 0.22, 0.8), red)
        mb.tube((0, 2.6, -2.2), (0, 3.0, -8.5), 0.45, 0.2, white, 8)                     # tail boom
        mb.box((0, 3.8, -8.45), (0.12, 1.8, 1.0), red)                                   # tail fin
        mb.box((0, 3.0, -7.4), (2.2, 0.1, 0.6), red)                                     # tail plane
        mb.tube((0, 3.9, -0.2), (0, 4.5, -0.2), 0.16, 0.12, dark, 6)                     # rotor mast
        for s in (-1, 1):                                                                 # the landing skids
            mb.tube((1.3 * s, 0.15, -2.0), (1.3 * s, 0.15, 2.4), 0.08, 0.08, dark, 6)
            mb.tube((1.3 * s, 0.15, 2.4), (1.3 * s, 0.45, 2.9), 0.08, 0.06, dark, 6)
            for z in (-1.0, 1.4):
                mb.tube((0.85 * s, 1.15, z), (1.3 * s, 0.15, z), 0.06, 0.06, dark, 5)
        mb.node(self.root)
        self.rotor = self.root.attachNewNode("rotor")
        self.rotor.setPos(0, 4.5, -0.2)
        blades = MeshBuilder()
        blades.box((0, 0, 0), (11.5, 0.06, 0.38), dark)
        blades.box((0, 0, 0), (0.38, 0.06, 11.5), dark)
        blades.ball((0, 0.05, 0), 0.4, (0.35, 0.35, 0.36))
        blades.node(self.rotor)
        self.tail = self.root.attachNewNode("tail rotor")
        self.tail.setPos(0.18, 3.1, -8.6)
        small = MeshBuilder()
        small.box((0, 0, 0), (0.06, 2.2, 0.22), dark)
        small.box((0, 0, 0), (0.06, 0.22, 2.2), dark)
        small.node(self.tail)
        self.ladder = self.root.attachNewNode("ladder")              # a rope ladder down from the side door
        rope = MeshBuilder()
        for z in (-0.25, 0.45):
            rope.tube((1.5, 1.6, z), (1.55, -8.5, z), 0.03, 0.03, (0.62, 0.5, 0.32), 4)
        for k in range(22):
            rope.box((1.53, 1.3 - k * 0.45, 0.1), (0.06, 0.05, 0.72), (0.45, 0.32, 0.18))
        rope.node(self.ladder)
        set_visible(self.ladder, False)
        self.x = self.y = self.z = 0.0
        self.heading = 0.0
        self.tilt = 0.0                  # nose down when it flies fast

    def place(self, dt):
        self.rotor.setH(self.rotor.getH() + dt * 1100)            # the blades turn - a blur at full speed
        self.tail.setP(self.tail.getP() + dt * 2000)
        self.root.setPos(self.x, self.y, self.z)
        self.root.setHpr(-self.heading, self.tilt, 0)

    def door(self):
        """Where something at this spot on the helicopter is in the world (default: just inside the side door)."""
        return self.point(0.9, 1.1, 0.1)

    def point(self, x, y, z):
        at = self.root.getParent().getRelativePoint(self.root, Vec3(x, y, z))
        return at[0], at[1], at[2]

    def remove(self):
        self.root.removeNode()


class Pet:
    """A friendly desert animal. Wild, it wanders about; fed a healing bottle, it follows you everywhere."""

    def __init__(self, parent, kind, x, y, z):
        self.kind = kind
        info = PETS[kind]
        self.name, self.speed, self.gap = info["name"], info["speed"], info["gap"]
        self.root, self.legs, self.wiggle = pet_mesh(parent, kind)
        self.x, self.y, self.z = x, y, z
        self.heading = random.uniform(0, 360)
        self.pace = 0.0                  # how fast it is moving right now
        self.t = random.uniform(0, 10)
        self.tame = False
        self.walking = False
        self.wander_clock = random.uniform(0, 4)
        self.happy = 0.0                 # tail wagging / hopping for joy after a treat
        self.place()

    def place(self):
        hop = 0.0
        if self.kind == "rabbit" and self.pace > 0.3:          # rabbits bound along
            hop = abs(math.sin(self.t * 9)) * 0.25
        self.root.setPos(self.x, self.y + hop, self.z)
        self.root.setHpr(-self.heading, 0, 0)

    def animate(self, dt):
        self.t += dt
        self.happy = max(0.0, self.happy - dt)
        stride = clamp(self.pace / 3.0, 0.0, 1.0)
        rate = 6 + self.pace * 2.2
        for pivot, phase in self.legs:
            pivot.setP(math.sin(self.t * rate + phase) * 38 * stride)
        if self.kind == "snake":                              # an S-curve rippling down its body
            for k, seg in enumerate(self.wiggle):
                seg.setX(math.sin(self.t * (3 + self.pace * 2) - k * 0.75) * (0.04 + 0.11 * min(1.0, k / 4))
                         * (0.3 + stride))
        else:
            wag = 40 if self.happy > 0 or (self.tame and self.pace < 0.3) else 8
            for tail in self.wiggle:
                tail.setH(math.sin(self.t * (14 if wag > 10 else 3)) * wag)

    def remove(self):
        self.root.removeNode()


class Humanoid(Enemy):
    """Raiders, riflemen and ghouls: people (or what is left of them) on two legs."""

    STYLES = {
        "raider": {"hp": 4, "speed": 6.2, "damage": 14, "reach": 2.3, "robe": (0.58, 0.24, 0.16),
                   "wrap": (0.88, 0.82, 0.70), "skin": (0.62, 0.43, 0.30)},
        "gunman": {"hp": 4, "speed": 5.2, "damage": 8, "reach": 1.8, "robe": (0.26, 0.28, 0.40),
                   "wrap": (0.14, 0.14, 0.16), "skin": (0.55, 0.38, 0.27)},
        "ghoul": {"hp": 7, "speed": 3.3, "damage": 16, "reach": 2.1, "robe": (0.70, 0.64, 0.50),
                  "wrap": (0.62, 0.56, 0.44), "skin": (0.45, 0.44, 0.36)},
        "biker": {"hp": 3.5, "speed": 20.0, "damage": 5, "reach": 1.8, "robe": (0.28, 0.19, 0.13),
                  "wrap": (0.16, 0.15, 0.15), "skin": (0.58, 0.40, 0.28)},
        "archer": {"hp": 3, "speed": 5.6, "damage": 11, "reach": 1.8, "robe": (0.40, 0.44, 0.24),
                   "wrap": (0.84, 0.76, 0.58), "skin": (0.60, 0.42, 0.29)},
        "pharaoh": {"hp": 28, "speed": 7.2, "damage": 26, "reach": 2.8, "robe": (0.85, 0.68, 0.20),
                    "wrap": (0.70, 0.64, 0.50), "skin": (0.40, 0.38, 0.30), "size": 1.2},
        "bandit_king": {"hp": 24, "speed": 8.6, "damage": 24, "reach": 2.6, "robe": (0.45, 0.06, 0.08),
                        "wrap": (0.10, 0.08, 0.08), "skin": (0.60, 0.42, 0.30), "size": 1.1},
        "mummy": {"hp": 9, "speed": 3.6, "damage": 18, "reach": 2.2, "robe": (0.80, 0.74, 0.60),
                  "wrap": (0.90, 0.85, 0.72), "skin": (0.66, 0.60, 0.47), "size": 1.05},
        # the people of the badlands camps: friendly, never in the enemy horde (see Game.camp_people)
        "native": {"hp": 1, "speed": 1.4, "damage": 0, "reach": 1.0, "robe": (0.70, 0.54, 0.36),
                   "wrap": (0.08, 0.07, 0.07), "skin": (0.60, 0.40, 0.28)},
        # the Red Rock Outlaws: a fictional gang of mounted bandits in the badlands (half of them use bows)
        "outlaw": {"hp": 3.5, "speed": 15.0, "damage": 6, "reach": 1.8, "robe": (0.46, 0.34, 0.22),
                   "wrap": (0.70, 0.14, 0.12), "skin": (0.66, 0.46, 0.33)},
        # the trader behind a bar counter (friendly - never in the enemy horde)
        "trader": {"hp": 1, "speed": 0.0, "damage": 0, "reach": 1.0, "robe": (0.92, 0.88, 0.80),
                   "wrap": (0.16, 0.12, 0.10), "skin": (0.78, 0.58, 0.44)},
        # drinkers in the bars (friendly - their shirt colour comes from PATRON_LOOKS)
        "patron": {"hp": 1, "speed": 0.0, "damage": 0, "reach": 1.0, "robe": (0.50, 0.30, 0.22),
                   "wrap": (0.30, 0.22, 0.14), "skin": (0.72, 0.52, 0.38)},
        # the biker you can hire at a bar: rides with you and shoots what comes for you
        "buddy": {"hp": 1, "speed": 15.0, "damage": 0, "reach": 1.0, "robe": (0.14, 0.40, 0.46),
                  "wrap": (0.10, 0.09, 0.08), "skin": (0.68, 0.48, 0.34)},
    }
    # (shirt, hat, skin) for the bar patrons
    PATRON_LOOKS = (((0.50, 0.30, 0.22), (0.30, 0.22, 0.14), (0.72, 0.52, 0.38)),
                    ((0.30, 0.40, 0.55), (0.15, 0.12, 0.10), (0.58, 0.40, 0.28)),
                    ((0.75, 0.70, 0.58), (0.45, 0.32, 0.20), (0.80, 0.62, 0.48)),
                    ((0.42, 0.48, 0.30), (0.22, 0.16, 0.10), (0.50, 0.34, 0.24)),
                    ((0.62, 0.20, 0.18), (0.12, 0.10, 0.09), (0.66, 0.46, 0.33)))
    # clothing colours for the camp people: (tunic, beadwork 1, beadwork 2, skin)
    NATIVE_LOOKS = (((0.72, 0.56, 0.38), (0.18, 0.62, 0.66), (0.86, 0.20, 0.16), (0.60, 0.40, 0.28)),
                    ((0.62, 0.46, 0.30), (0.95, 0.92, 0.85), (0.16, 0.32, 0.66), (0.55, 0.36, 0.25)),
                    ((0.78, 0.64, 0.46), (0.86, 0.20, 0.16), (0.95, 0.75, 0.20), (0.64, 0.44, 0.31)),
                    ((0.55, 0.40, 0.28), (0.20, 0.55, 0.40), (0.95, 0.92, 0.85), (0.58, 0.38, 0.27)))

    def __init__(self, kind, textures, variant=0):
        style = dict(self.STYLES[kind])
        if kind == "native":
            look = self.NATIVE_LOOKS[variant % len(self.NATIVE_LOOKS)]
            style["robe"], style["skin"] = look[0], look[3]
            self.beads = look[1], look[2]
        elif kind in ("patron", "buddy") and variant >= 100:      # co-op: your partner, in the outfit they picked
            look = OUTFITS[list(OUTFITS)[(variant - 100) % len(OUTFITS)]]
            style["robe"], style["wrap"], style["skin"] = look["shirt"], look["boots"], look["skin"]
        elif kind == "patron":
            style["robe"], style["wrap"], style["skin"] = self.PATRON_LOOKS[variant % len(self.PATRON_LOOKS)]
        self.role = ROLE_NAMES[variant % len(ROLE_NAMES)] if kind == "trader" else None   # what a trader sells
        if self.role:
            style["robe"] = TRADER_ROLES[self.role]["robe"]
        self.bow = kind == "outlaw" and variant % 2 == 0    # every other outlaw shoots arrows instead
        size = style.get("size", 1.0)
        biker = kind in RIDERS           # rider and mount together make a bigger target
        super().__init__(kind, hp=style["hp"], speed=style["speed"], damage=style["damage"], reach=style["reach"],
                         radius=0.45 * size, hit_height=0.95 if biker else 1.0, hit_radius=1.25 if biker else 0.8,
                         size=size)
        self.humanoid = True
        self.boss = kind in BOSS_NAMES
        self.arms = []
        self.gun = None
        self.wheels = []
        self.gallop = []                         # a ridden horse's legs (see animate_body)
        self.bike_node = None
        self.bike_kind = "bike"
        robe, wrap, skin = style["robe"], style["wrap"], style["skin"]
        ghoul = kind in ("ghoul", "pharaoh", "mummy")       # the walking dead: bandages, glowing eyes
        body = MeshBuilder()
        self._torso(body, robe, skin, ghoul)
        self._outfit(body, kind, robe, wrap, ghoul)
        body.node(self)
        self._eyes(ghoul)
        self._limbs(kind, robe, wrap, skin, ghoul)
        self._gear(kind, textures)
        self.base_speed = self.speed
        if kind in RIDERS:                       # a motorcycle (or, for an outlaw, a horse) under the rider
            self.set_bike("horse" if kind == "outlaw" else "bike")
            self.muzzle_flash = additive(glowing(quad_node(self, textures.glow, 0.6, (1, 0.8, 0.4, 1))))
            self.muzzle_flash.setPos(0.15, 1.5, 0.96)
            set_visible(self.muzzle_flash, False)

    @staticmethod
    def _torso(body, robe, skin, ghoul):
        """Chest, robe and belt, and one smooth rounded head with a friendly stylized face (no sharp jaw or brow)."""
        dark = mix(robe, (0, 0, 0), 0.35)
        shade = mix(skin, (0, 0, 0), 0.25)
        body.box((0, 1.33, 0), (0.46, 0.34, 0.25), robe)                       # broad chest
        body.box((0, 1.09, 0), (0.38, 0.2, 0.22), robe)                         # narrower waist
        body.box((0, 1.33, 0.115), (0.3, 0.27, 0.03), mix(robe, (1, 1, 1), 0.12))   # tunic front panel
        body.box((0, 1.45, 0.125), (0.14, 0.05, 0.02), shade)                   # open collar
        for s in (-1, 1):
            body.ball((0.24 * s, 1.45, 0), (0.17, 0.14, 0.16), robe)            # rounded shoulders
        body.cylinder((0, 0.5, 0), 0.28, 0.52, robe, 12, r1=0.21)              # robe skirt
        body.cylinder((0, 0.5, 0), 0.285, 0.05, dark, 12)                       # its hem
        body.box((0, 0.98, 0), (0.42, 0.08, 0.26), dark)                        # belt
        body.box((0, 0.98, 0.135), (0.08, 0.06, 0.02), (0.78, 0.62, 0.3))       # buckle
        body.tube((0, 1.48, 0), (0, 1.62, 0), 0.075, 0.07, skin, 8)            # neck
        body.ball((0, 1.755, 0), (0.25, 0.28, 0.255), skin)                     # head
        body.ball((0, 1.7, 0.012), (0.21, 0.17, 0.22), skin)                    # soft cheeks and chin
        if not ghoul:
            body.ball((0, 1.738, 0.121), (0.03, 0.026, 0.024), mix(skin, (0.4, 0.15, 0.1), 0.08))   # small nose
            body.box((0, 1.698, 0.118), (0.042, 0.007, 0.008), mix(skin, (0.25, 0.08, 0.06), 0.55))  # mouth
            for s in (-1, 1):                                                    # thin eyebrows, a little raised
                body.box((0.055 * s, 1.812, 0.118), (0.045, 0.01, 0.01), mix(shade, (0.1, 0.07, 0.05), 0.6),
                         rot=(0, 0, -8 * s))
                body.ball((0.075 * s, 1.715, 0.108), (0.04, 0.025, 0.012), mix(skin, (0.85, 0.35, 0.3), 0.12))
        for s in (-1, 1):
            body.ball((0.128 * s, 1.76, 0), (0.04, 0.065, 0.045), skin)         # ears

    def _outfit(self, body, kind, robe, wrap, ghoul):
        """What each kind of person wears over the basic body: hats, scarves, bandoliers, bandages..."""
        if kind == "gunman":                                                     # a bandolier of rifle rounds
            body.slab((0.2, 1.47, 0.135), (-0.17, 1.03, 0.135), 0.07, 0.03, (0.32, 0.22, 0.12))
            for k in range(5):
                bx, by = 0.15 - k * 0.075, 1.41 - k * 0.09
                body.box((bx, by, 0.155), (0.022, 0.05, 0.02), (0.85, 0.66, 0.3), rot=(0, 0, 40))
        elif kind in ("biker", "buddy"):                                         # leather vest and goggles
            for s in (-1, 1):
                body.box((0.13 * s, 1.3, 0.125), (0.15, 0.36, 0.03), (0.14, 0.1, 0.08))
                body.ball((0.06 * s, 1.86, 0.1), (0.06, 0.05, 0.03), (0.3, 0.45, 0.5))
            body.box((0, 1.86, 0.07), (0.27, 0.03, 0.03), (0.12, 0.1, 0.08))
        if ghoul:
            for y in (1.62, 1.7, 1.78, 1.86):                                   # bandage wraps
                body.cylinder((0, y, 0), 0.14, 0.05, wrap, 10)
        elif kind == "outlaw":                       # wide-brimmed hat, red bandana over the face, long duster
            hat = (0.28, 0.20, 0.13)
            body.cylinder((0, 1.86, 0), 0.32, 0.03, hat, 14)                    # brim
            body.cylinder((0, 1.88, 0), 0.16, 0.17, hat, 12, r1=0.14)           # crown
            body.cylinder((0, 1.9, 0), 0.165, 0.035, (0.12, 0.08, 0.06), 12)    # hat band
            body.box((0, 1.68, 0.11), (0.25, 0.13, 0.07), wrap)                 # bandana
            body.slab((0, 1.62, 0.13), (0, 1.52, 0.16), 0.12, 0.02, wrap)       # its knot hanging down
            for s in (-1, 1):                                                    # duster tails over the legs
                body.slab((0.13 * s, 0.98, -0.1), (0.16 * s, 0.35, -0.18), 0.2, 0.03, robe)
        elif kind == "patron":                       # a cowboy hat and a neckerchief
            body.cylinder((0, 1.86, 0), 0.3, 0.03, wrap, 14)                    # brim
            body.cylinder((0, 1.88, 0), 0.15, 0.15, wrap, 12, r1=0.13)          # crown
            body.box((0, 1.5, 0.11), (0.2, 0.06, 0.06), mix(robe, (1, 1, 1), 0.4))
        elif kind == "trader":
            self._trader_clothes(body)
        elif kind == "native":
            self._native_clothes(body, robe)
        else:
            body.ball((0, 1.86, -0.01), (0.33, 0.2, 0.33), wrap)               # turban
            body.box((0, 1.69, 0.12), (0.24, 0.12, 0.06), wrap)                # face scarf
            body.slab((0.05, 1.85, -0.14), (0.12, 1.45, -0.2), 0.12, 0.03, wrap)
        if kind == "pharaoh":                                                   # striped royal headdress
            for k in range(5):
                body.slab((0, 1.95 - k * 0.12, -0.02), (0, 1.83 - k * 0.12, -0.18), 0.5 - k * 0.02, 0.04,
                          (0.15, 0.25, 0.65) if k % 2 else (0.95, 0.78, 0.25))
            body.box((0, 1.12, 0.15), (0.4, 0.14, 0.04), (0.15, 0.25, 0.65))   # collar
        elif kind == "bandit_king":                                             # gold band and cape
            body.cylinder((0, 1.92, 0), 0.17, 0.06, (1.0, 0.8, 0.2), 10)
            body.slab((0, 1.5, -0.16), (0, 0.35, -0.32), 0.55, 0.03, (0.30, 0.03, 0.05))
        elif kind == "mummy":                                                   # wrapped from head to toe
            grime = (0.62, 0.56, 0.42)
            for k, y in enumerate((1.04, 1.13, 1.22, 1.31, 1.40, 1.49)):        # crossing torso bandages
                body.box((0, y, 0), (0.47, 0.045, 0.29), wrap if k % 2 else grime, rot=(0, 0, 7 if k % 2 else -7))
            for y in (0.5, 0.65, 0.8):
                body.cylinder((0, y, 0), 0.27 - (y - 0.5) * 0.15, 0.05, grime, 10)
            body.ball((0, 1.75, 0), (0.29, 0.32, 0.29), wrap)                  # wrapped head
            for k in range(3):                                                  # loose trailing strips
                body.slab((-0.12 + k * 0.12, 1.0 - k * 0.05, -0.13), (-0.1 + k * 0.12, 0.55 - k * 0.1, -0.2),
                          0.06, 0.012, wrap)

    def _trader_clothes(self, body):
        """The hat and apron of his trade, a moustache and a vest."""
        look = TRADER_ROLES[self.role]
        hat, shape = look["hat"], look["hat_shape"]
        if shape == "chef":                                                  # a tall white chef's hat
            body.cylinder((0, 1.86, 0), 0.16, 0.3, hat, 12, r1=0.14)
            body.ball((0, 2.17, 0), (0.36, 0.16, 0.36), hat)
        elif shape == "wide":                                                # a wide-brimmed hat
            body.cylinder((0, 1.86, 0), 0.32, 0.03, hat, 14)
            body.cylinder((0, 1.88, 0), 0.16, 0.17, hat, 12, r1=0.14)
        elif shape == "turban":
            body.ball((0, 1.9, 0), (0.33, 0.22, 0.33), hat)
            body.ball((0, 1.88, 0.12), 0.05, (0.85, 0.65, 0.2))              # a brooch on the front
        elif shape == "cone":                                                # a tall pointed hat
            body.cylinder((0, 1.84, 0), 0.3, 0.03, hat, 14)
            body.cylinder((0, 1.86, 0), 0.15, 0.42, hat, 12, r1=0.01)
        elif shape == "cap":                                                 # a flat cap with a peak
            body.ball((0, 1.9, 0), (0.28, 0.12, 0.28), hat)
            body.box((0, 1.87, 0.15), (0.2, 0.02, 0.1), hat)
        else:                                                                # a bowler
            body.cylinder((0, 1.86, 0), 0.2, 0.03, hat, 12)
            body.ball((0, 1.92, 0), (0.27, 0.18, 0.27), hat)
        for s in (-1, 1):                                                    # a curled moustache, and a vest
            body.box((0.026 * s, 1.716, 0.118), (0.05, 0.016, 0.014), (0.22, 0.14, 0.09), rot=(0, 0, 14 * s))
            body.box((0.12 * s, 1.32, 0.13), (0.14, 0.34, 0.02), mix(look["robe"], (0, 0, 0), 0.45))
        body.box((0, 0.85, 0.15), (0.34, 0.6, 0.02), look["apron"])        # apron

    def _native_clothes(self, body, robe):
        """Buckskin with beadwork, long braided hair and a beaded headband."""
        bead_a, bead_b = self.beads
        hair = (0.06, 0.05, 0.05)
        body.ball((0, 1.83, -0.02), (0.27, 0.2, 0.28), hair)                # hair over the crown
        body.box((0, 1.74, -0.1), (0.25, 0.26, 0.08), hair)                 # ...falling at the back
        body.cylinder((0, 1.82, 0), 0.135, 0.04, bead_a, 12)                # beaded headband
        for s in (-1, 1):                                                    # two long braids
            body.tube((0.12 * s, 1.68, 0.04), (0.14 * s, 1.2, 0.1), 0.03, 0.025, hair, 6)
            body.ball((0.14 * s, 1.19, 0.1), 0.035, bead_b)                 # braid ties
        for k in range(5):                                                   # beaded breastplate
            body.box((0, 1.42 - k * 0.07, 0.132), (0.2 - k * 0.02, 0.03, 0.012), bead_a if k % 2 else bead_b)
        for k in range(7):                                                   # fringe along the tunic hem
            body.slab((-0.18 + k * 0.06, 0.52, 0.2), (-0.18 + k * 0.06, 0.36, 0.22), 0.025, 0.01,
                      mix(robe, (0, 0, 0), 0.2))

    def _eyes(self, ghoul):
        eyes = MeshBuilder()
        for s in (-1, 1):
            if ghoul:                                     # the dead keep their slit of green glow
                eyes.box((0.055 * s, 1.775, 0.125), (0.045, 0.022, 0.02), (0.2, 1.0, 0.5))
            else:                                         # round dark eyes with a glint of light: alive, not staring
                eyes.ball((0.052 * s, 1.772, 0.112), (0.034, 0.038, 0.02), (0.1, 0.07, 0.06))
                eyes.ball((0.052 * s + 0.008, 1.781, 0.121), 0.011, (1.0, 1.0, 0.98))
        eye_node = eyes.node(self)
        if ghoul:
            glowing(eye_node, fog=True)

    def _limbs(self, kind, robe, wrap, skin, ghoul):
        """Legs and arms on their own pivots (so they can walk and swing), with whatever is held in the hands."""
        pants = robe if ghoul else mix(robe, (0, 0, 0), 0.35)
        boots = wrap if ghoul else (0.26, 0.17, 0.1)
        for s in (-1, 1):
            hip = self.attachNewNode("hip")
            hip.setPos(0.11 * s, 0.95, 0)
            leg = MeshBuilder()
            leg.tube((0, 0, 0), (0, -0.45, 0.02), 0.098, 0.082, pants, 8)               # thigh
            leg.ball((0, -0.45, 0.02), 0.086, pants)                                    # knee
            leg.tube((0, -0.45, 0.02), (0, -0.76, 0), 0.08, 0.066, pants, 8)            # shin
            leg.tube((0, -0.7, 0), (0, -0.87, 0), 0.084, 0.09, boots, 8)                # boot shaft
            leg.box((0, -0.895, 0.05), (0.14, 0.07, 0.27), boots)                       # foot
            leg.box((0, -0.925, 0.05), (0.145, 0.02, 0.28), mix(boots, (0, 0, 0), 0.5))  # sole
            leg.node(hip)
            self.legs.append((hip, s, 0))
            shoulder = self.attachNewNode("shoulder")
            shoulder.setPos(0.29 * s, 1.46, 0)
            arm = MeshBuilder()
            arm.tube((0, 0, 0), (0, -0.3, 0), 0.085, 0.072, robe, 8)                    # upper arm
            arm.ball((0, -0.3, 0), 0.072, robe)                                         # elbow
            arm.tube((0, -0.3, 0), (0, -0.55, 0.05), 0.07, 0.058, wrap if ghoul else skin, 8)   # forearm
            if not ghoul:
                arm.tube((0, -0.3, 0.0), (0, -0.37, 0.014), 0.078, 0.074, mix(robe, (1, 1, 1), 0.12), 8)  # cuff
            arm.ball((0, -0.61, 0.06), (0.085, 0.1, 0.09), skin)                        # hand
            self._held(arm, kind, s)
            arm.node(shoulder)
            self.arms.append((shoulder, s))

    def _held(self, arm, kind, s):
        """What's in this hand. Arms hang along local -y and are swung forward by a positive pitch; local +z then
        points up, so anything held "in front of" the hand here ends up pointing forward in the world."""
        if kind in ("raider", "bandit_king") and s == 1:     # curved scimitar
            steel = (0.8, 0.8, 0.85)
            arm.box((0, -0.62, 0.1), (0.05, 0.05, 0.16), (0.3, 0.2, 0.1))
            arm.slab((0, -0.62, 0.16), (0, -0.6, 0.62), 0.07, 0.02, steel)
            arm.slab((0, -0.6, 0.62), (0, -0.5, 0.85), 0.06, 0.02, steel)
        if kind in RIDERS and not self.bow and s == 1:       # revolver in the shooting hand
            metal = (0.16, 0.16, 0.18)
            arm.box((0, -0.64, 0.0), (0.05, 0.07, 0.15), (0.35, 0.22, 0.12))     # grip
            arm.box((0, -0.68, 0.1), (0.06, 0.16, 0.08), metal)                   # cylinder and frame
            arm.tube((0, -0.68, 0.11), (0, -0.92, 0.11), 0.022, 0.022, metal, 6)  # barrel
        if (kind == "archer" or self.bow) and s == -1:     # a recurve bow held out in the bow hand
            wood, string = (0.45, 0.28, 0.12), (0.92, 0.9, 0.82)
            tips = [(0, -0.62 - 0.14 * (1 - (z / 0.55) ** 2), 0.06 + z) for z in (-0.55, -0.3, 0.0, 0.3, 0.55)]
            for a, b in zip(tips, tips[1:]):
                arm.tube(a, b, 0.025, 0.025, wood, 5)
            arm.tube(tips[0], tips[-1], 0.006, 0.006, string, 3)

    def _gear(self, kind, textures):
        """A gunman's long rifle, and an archer's quiver."""
        if kind == "gunman":                     # long rifle held across the chest, between both hands
            self.gun = self.attachNewNode("rifle")       # pivots at the shoulder so it can kick when fired
            self.gun.setPos(0.1, 1.33, -0.1)
            rifle = MeshBuilder()
            rifle.tube((0, 0, -0.1), (0, 0.04, 1.05), 0.03, 0.025, (0.2, 0.2, 0.22), 8)
            rifle.slab((0, -0.01, -0.1), (0, -0.07, -0.32), 0.06, 0.1, (0.42, 0.24, 0.1))
            rifle.box((0, -0.02, 0.4), (0.06, 0.08, 0.5), (0.42, 0.24, 0.1))
            rifle.node(self.gun)
            self.muzzle_flash = additive(glowing(quad_node(self.gun, textures.glow, 0.8, (1, 0.8, 0.4, 1))))
            self.muzzle_flash.setPos(0, 0.04, 1.12)
            set_visible(self.muzzle_flash, False)
        if kind == "archer" or self.bow:         # a quiver of arrows on the back
            quiver = MeshBuilder()
            quiver.tube((0.14, 0.95, -0.2), (-0.06, 1.5, -0.2), 0.07, 0.07, (0.42, 0.26, 0.13), 8)
            for k in range(3):
                q = (-0.06 + k * 0.03, 1.5, -0.2 + (k - 1) * 0.03)
                quiver.tube(q, (q[0] - 0.05, q[1] + 0.18, q[2]), 0.012, 0.012, (0.5, 0.36, 0.2), 4)
                quiver.ball((q[0] - 0.05, q[1] + 0.2, q[2]), (0.03, 0.06, 0.03), (0.85, 0.2, 0.15))
            quiver.node(self)

    def set_bike(self, kind):
        """Put a rider on a motorcycle of this kind (or on a horse): its look, and how fast he rides."""
        if self.kind not in RIDERS:
            return
        if kind != self.bike_kind or self.bike_node is None:
            if self.bike_node is not None:
                self.bike_node.removeNode()
            self.wheels, self.gallop = [], []
            if kind in MOUNTS:
                self.bike_node, self.gallop = animal_mesh(self, kind)
            else:
                self.bike_node, self.wheels = motorcycle_mesh(self, kind)
            self.bike_kind = kind
        self.speed = self.base_speed * (BIKES[kind]["rider"] if kind in BIKES else 1.0)

    def animate_body(self, rate):
        # A positive pitch swings a limb FORWARD (y-up-left coordinates); a positive heading turns it
        # towards -x and a positive roll tips it towards -x.
        if self.kind in RIDERS:                  # seated: knees out, a weapon aimed out in front
            for hip, side, _ in self.legs:
                hip.setHpr(0, 60, -side * (30 if self.gallop else 20))
            kick = self.recoil / 0.2 * 25                  # the revolver jumps when it fires
            for shoulder, side in self.arms:
                if self.bow:                               # bow arm out, the other drawing the string
                    shoulder.setHpr(*((4, 86, 0) if side == -1 else (55 - kick * 1.5, 95, 0)))
                elif side == 1:
                    shoulder.setHpr(8, 85 + kick, 0)  # gun arm straight out in front
                else:
                    shoulder.setHpr(6, 64, 0)       # left hand on the handlebar grip (or the reins)
            for hub in self.wheels:
                hub.setP(self.t * rate * 70)
            for pivot, phase in self.gallop:               # the horse's legs gallop
                pivot.setP(math.sin(self.t * rate * 1.1 + phase) * 34 * min(1.0, rate / 6))
            return
        stride = math.sin(self.t * rate * 0.8) if rate > 0 else 0.0
        for hip, side, _ in self.legs:
            hip.setP(stride * 32 * side)
        kick = self.recoil / 0.25 * 10
        if self.gun is not None:
            self.gun.setP(kick)                   # the rifle barrel jumps up when fired
        jab = 40.0 * math.sin(math.pi * (1 - self.swing / 0.4)) if self.swing > 0 else 0.0
        for shoulder, side in self.arms:
            if self.kind == "gunman":             # both hands forward on the rifle, turned in to meet it
                shoulder.setHpr(*((20, 70 + kick, 0) if side == 1 else (-40, 85 + kick, 0)))
                continue
            if self.kind == "archer":             # bow arm out straight, the other drawing the string
                if side == -1:
                    shoulder.setHpr(4, 86, 0)
                elif self.recoil > 0:             # just loosed: the drawing hand flies back and out
                    shoulder.setHpr(0, 58, 0)
                elif self.aware and self.cool < 0.9:      # drawing the string back to the chin
                    shoulder.setHpr(55, 95, 0)
                else:
                    shoulder.setHpr(38, 78, 0)
                continue
            if self.kind in ("ghoul", "pharaoh", "mummy"):     # arms out like a sleepwalker, lunging to strike
                angle = 85.0 + stride * 8 * side + jab
            elif side == 1 and self.swing > 0:     # scimitar slash
                angle = 150.0 * math.sin(math.pi * (1 - self.swing / 0.4))
            else:
                angle = -stride * 30 * side
            shoulder.setP(angle)

    def death_pose(self):
        """People fall flat on their backs."""
        return -85, self.rotation_y, 0


class Sandworm(Enemy):
    """A huge worm that swims unseen under the sand, then bursts out in an arc right under you."""

    SEGMENTS = 13
    LENGTH, HEIGHT, DEPTH = 18.0, 11.0, 3.5

    def __init__(self):
        super().__init__("worm", hp=24, speed=9.0, damage=36, reach=3.0, radius=1.0, hit_height=0.0,
                         hit_radius=1.7, size=1.0)
        self.segments = []
        self.arc_t = 0.0
        self.arc_dir = Vec3(0, 0, 1)
        self.breaches = 0
        self.rest = 0.0
        self.struck = False
        skin, ring = (0.74, 0.56, 0.38), (0.50, 0.35, 0.24)
        for k in range(self.SEGMENTS):
            d = 2.6 - k * 0.1
            seg = self.attachNewNode("segment")
            mb = MeshBuilder()
            mb.ball((0, 0, 0), (d, d, d * 0.9), skin if k % 2 else ring)
            if k == 0:                           # a round mouth full of teeth, facing forward (+z)
                mb.ball((0, 0, d * 0.38), (d * 0.75, d * 0.75, 0.3), (0.35, 0.05, 0.05))
                for j in range(10):
                    a = j / 10 * 2 * math.pi
                    base = (math.sin(a) * d * 0.36, math.cos(a) * d * 0.36, d * 0.4)
                    tip = (math.sin(a) * d * 0.18, math.cos(a) * d * 0.18, d * 0.62)
                    mb.tube(base, tip, 0.09, 0.0, (0.95, 0.92, 0.82), 5)
            mb.node(seg)
            self.segments.append(seg)

    def path(self, t):
        """Where the head is (relative to where it burst out) at time 0..1 of a leap."""
        t = clamp(t, 0.0, 1.0)
        rise = self.HEIGHT * 4 * t * (1 - t) - self.DEPTH
        return self.arc_dir * (self.LENGTH * t) + Vec3(0, rise, 0)

    def pose(self):
        for k, seg in enumerate(self.segments):
            tk = self.arc_t - k * 0.05
            point = self.path(tk) - Vec3(0, max(0.0, -tk) * 25, 0)      # the tail still deep in the sand
            seg.setPos(point)
            ahead = self.path(tk + 0.02)
            seg.lookAt(ahead.x, ahead.y, ahead.z)

    def centre(self):
        return Vec3(self.x, self.y, self.z) + self.path(self.arc_t)

    def death_pose(self):
        """A dead worm just sinks back into the sand."""
        return 0, 0, 0


class Horde:
    """Pools of enemies that are reused as they spawn and die (no hitches from creating objects)."""

    def __init__(self, textures):
        self.pools = {"scorpion": [Scorpion() for _ in range(18)],
                      "beetle": [Beetle() for _ in range(8)],
                      "vulture": [Vulture() for _ in range(8)],
                      "roc": [Vulture("roc")],
                      "worm": [Sandworm()],
                      "biker": [Humanoid("biker", textures) for _ in range(12)],
                      "outlaw": [Humanoid("outlaw", textures, k) for k in range(10)],
                      "archer": [Humanoid("archer", textures) for _ in range(14)],
                      "giant": [Scorpion("giant") for _ in range(3)],
                      "raider": [Humanoid("raider", textures) for _ in range(8)],
                      "gunman": [Humanoid("gunman", textures) for _ in range(6)],
                      "ghoul": [Humanoid("ghoul", textures) for _ in range(6)],
                      "mummy": [Humanoid("mummy", textures) for _ in range(14)],
                      "pharaoh": [Humanoid("pharaoh", textures) for _ in range(2)],
                      "bandit_king": [Humanoid("bandit_king", textures) for _ in range(2)],
                      "cave_mother": [Beetle("cave_mother") for _ in range(2)],
                      "scorpion_king": [Scorpion("scorpion_king") for _ in range(2)]}
        self.by_key = {}                 # "kind:n" -> creature: the same name for the same creature on both
        for kind, pool in self.pools.items():       # computers in co-op
            for n, enemy in enumerate(pool):
                enemy.net_key = "%s:%d" % (kind, n)
                self.by_key[enemy.net_key] = enemy
        self.active = []
        self.clock = 6.0

    def reset(self):
        for enemy in self.active:
            enemy.enabled = False
        self.active = []
        self.clock = 6.0

    def take(self, kind):
        for enemy in self.pools[kind]:
            if not enemy.enabled and enemy not in self.active:
                self.active.append(enemy)
                return enemy
        return None

    def release(self, enemy):
        enemy.enabled = False
        if enemy in self.active:
            self.active.remove(enemy)


# --------------------------------------------------------------------------
#  Weather
# --------------------------------------------------------------------------
class Twister:
    """A spinning column of sand (a tornado) or of flame (a firenado) that wanders across the dunes."""

    LIFE = 45.0

    def __init__(self, root, fire):
        self.fire = fire
        self.root = root.attachNewNode("twister")
        self.spin = self.root.attachNewNode("spin")
        self.x = self.z = 0.0
        self.heading = 0.0
        self.life = 0.0
        self.hit_cool = 0.0
        self.active = False
        col = (1.0, 0.42, 0.08) if fire else (0.74, 0.60, 0.44)
        for shell in range(2):              # two counter-spinning shells look like swirling air
            mb = MeshBuilder()
            for k in range(10):
                r = 1.0 + k * 0.95 + shell * 0.5
                mb.cylinder((math.sin(k * 1.7) * 0.5, k * 3.0, math.cos(k * 1.7) * 0.5), r, 3.1,
                            col + (0.42 - k * 0.025 - shell * 0.12,), 14, r1=r + 0.95, caps=False)
            node = alpha_blend(mb.node(self.spin if shell == 0 else self.root.attachNewNode("shell")))
            node.setDepthWrite(False)
            if fire:
                glowing(node, fog=True)
        set_visible(self.root, False)

    def start(self, x, z, heading):
        self.x, self.z, self.heading = x, z, heading
        self.life, self.hit_cool, self.active = self.LIFE, 0.0, True
        set_visible(self.root, True)

    def stop(self):
        self.active = False
        set_visible(self.root, False)

    def update(self, dt, target_x, target_z, ground):
        """Drift towards the target, weaving from side to side."""
        self.life -= dt
        want = math.atan2(target_x - self.x, target_z - self.z)
        turn = (want - self.heading + math.pi) % (2 * math.pi) - math.pi
        self.heading += turn * min(1.0, dt * 0.4) + math.sin(self.life * 0.7) * dt * 0.8
        speed = 5.0 if self.fire else 6.0
        self.x = clamp(self.x + math.sin(self.heading) * speed * dt, -LIMIT, LIMIT)
        self.z = clamp(self.z + math.cos(self.heading) * speed * dt, -LIMIT, LIMIT)
        self.hit_cool = max(0.0, self.hit_cool - dt)
        self.root.setPos(self.x, ground(self.x, self.z) - 0.5, self.z)
        self.spin.setH(self.spin.getH() + dt * 260)
        shell = self.root.getChild(1)
        shell.setH(shell.getH() - dt * 170)
        fade = min(1.0, self.life / 4, (self.LIFE - self.life) / 3)
        self.root.setColorScale(1, 1, 1, max(0.0, fade))
        if self.life <= 0:
            self.stop()


class Sandstorm:
    """Calm spells, a warning, then a sandstorm with blowing sand."""

    def __init__(self, root, textures, count=70):
        self.phase = "calm"
        self.clock = random.uniform(55, 80)
        self.strength = 0.0
        self.wind = Vec3(1, 0, 0)
        self.puffs = []
        for _ in range(count):
            node = alpha_blend(quad_node(root, textures.puff, random.uniform(1.0, 3.0), (0.92, 0.74, 0.52, 0)))
            node.setDepthWrite(False)
            set_visible(node, False)
            self.puffs.append([node, False])

    def reset(self):
        self.phase = "calm"
        self.clock = random.uniform(55, 80)
        self.strength = 0.0
        for puff in self.puffs:
            set_visible(puff[0], False)
            puff[1] = False

    def update(self, dt, say):
        self.clock -= dt
        if self.phase == "calm" and self.clock <= 0:
            self.phase, self.clock = "warning", 7.0
            a = random.uniform(0, 2 * math.pi)
            self.wind = Vec3(math.cos(a), 0, math.sin(a))
            say("A SANDSTORM is coming! Take shelter behind your walls...", 5)
        elif self.phase == "warning" and self.clock <= 0:
            self.phase, self.clock = "storm", random.uniform(26, 38)
        elif self.phase == "storm" and self.clock <= 0:
            self.phase, self.clock = "calm", random.uniform(70, 110)
            say("The storm passes.", 3)
        target = {"calm": 0.0, "warning": 0.15, "storm": 1.0}[self.phase]
        self.strength += (target - self.strength) * min(1.0, dt * 0.45)
        cam = camera.world_position
        live = int(len(self.puffs) * self.strength) if self.strength > 0.05 else 0
        drift = self.wind * (26 * dt)
        for k, puff in enumerate(self.puffs):
            node = puff[0]
            if k >= live:
                if puff[1]:
                    set_visible(node, False)
                    puff[1] = False
                continue
            pos = node.getPos()
            if not puff[1] or (pos - cam).length() > 26:
                start = cam + Vec3(random.uniform(-22, 22), random.uniform(-3, 8), random.uniform(-22, 22)) \
                    - self.wind * 14
                node.setPos(start)
                node.setColorScale(0.92, 0.74, 0.52, random.uniform(0.25, 0.6))
                set_visible(node, True)
                puff[1] = True
            else:
                node.setPos(pos + drift)


# --------------------------------------------------------------------------
#  The people of the badlands camps (friendly - never part of the enemy horde)
# --------------------------------------------------------------------------
class CampPerson:
    """Someone living at a badlands camp: walks about between the lodges and the fire, and stops to greet you."""

    def __init__(self, model):
        self.model = model          # a Humanoid in "native" clothing, never added to the horde, so never a target
        self.home = None            # the (x, z) of their camp while they are out and about
        self.goal = (0.0, 0.0)      # where they are walking to
        self.wait = 0.0             # how long they stand around before walking on
        self.talked = 0.0           # time until they'll speak to you again


CAMP_LINES = ("Welcome, traveller. Sit by our fire a while.",
              "The wind carved those great spires long before anyone's grandmother was born.",
              "Storms come fast over the red rock - keep an eye on the sky.",
              "Our horses can smell water a long way off.",
              "Safe travels, friend. Watch out for the riders on those loud machines.",
              "The old mines are cold and deep. Mind the shafts.")


# --------------------------------------------------------------------------
#  Your own body: legs, boots and belt you see when you look down
# --------------------------------------------------------------------------
class PlayerBody:
    """Your body below the camera, in the outfit you picked. The legs walk with you and sit on a motorcycle.
    It has no arms or head: your arms are drawn in first person with what you hold (see ViewModel)."""

    def __init__(self, parent):
        self.root = parent.attachNewNode("player_body")
        self.parts, self.legs = [], []
        self.phase = 0.0
        self.swing = 0.0

    def build(self, look):
        for node in self.parts:
            node.removeNode()
        self.parts, self.legs = [], []
        body = MeshBuilder()
        body.box((0, 1.22, -0.17), (0.42, 0.5, 0.24), look["shirt"])                # chest (behind the eyes)
        body.box((0, 0.97, -0.15), (0.44, 0.09, 0.26), look["belt"])                # belt
        body.box((0, 0.97, -0.015), (0.09, 0.07, 0.02), look["trim"])               # buckle
        body.box((0, 0.86, -0.15), (0.38, 0.17, 0.22), look["pants"])               # hips
        if look["robe"] is not None:                                                 # a long robe over the legs
            body.cylinder((0, 0.36, -0.13), 0.27, 0.6, look["robe"], 10, r1=0.23)
            body.cylinder((0, 0.34, -0.13), 0.275, 0.05, look["trim"], 10)
        node = body.node(self.root)
        self.parts.append(node)
        for side in (-1, 1):
            hip = self.root.attachNewNode("hip")
            hip.setPos(0.1 * side, 0.9, -0.13)
            leg = MeshBuilder()
            leg.tube((0, 0, 0), (0, -0.44, 0.02), 0.085, 0.075, look["pants"], 8)    # thigh
            leg.tube((0, -0.44, 0.02), (0, -0.7, 0), 0.075, 0.066, look["pants"], 8)  # shin
            leg.tube((0, -0.68, 0), (0, -0.84, 0), 0.075, 0.078, look["boots"], 8)   # boot shaft
            leg.box((0, -0.86, 0.06), (0.12, 0.08, 0.28), look["boots"])              # foot
            leg.box((0, -0.895, 0.06), (0.125, 0.015, 0.29), mix(look["boots"], (0, 0, 0), 0.5))   # sole
            leg.node(hip)
            self.parts.append(hip)
            self.legs.append((hip, side))

    def update(self, dt, position, heading, pace, riding):
        """Follow the player; swing the legs while walking, or sit with them forward on a motorcycle."""
        self.root.setPos(*position)
        self.root.setH(-heading)                            # raw nodes turn the other way to ursina entities
        self.swing += ((1.0 if pace > 0 else 0.0) - self.swing) * min(1.0, dt * 8)
        self.phase += dt * 9.0 * max(pace, 0.4)
        for hip, side in self.legs:
            if riding:
                hip.setHpr(0, 62, -side * 14)                # feet forward on the pegs, knees out
            else:
                hip.setHpr(0, math.sin(self.phase) * 30 * side * self.swing, 0)

    def show(self, visible):
        set_visible(self.root, visible)


# --------------------------------------------------------------------------
#  First-person view of whatever you hold
# --------------------------------------------------------------------------
class ViewModel(Entity):
    # held a little higher than a floating gun would be, so the hands holding them are in view
    POSES = {
        "blocks": (Vec3(0.3, -0.21, 0.7), Vec3(12, -28, 8)),
        "flask": (Vec3(0.27, -0.2, 0.68), Vec3(5, -15, -8)),
        "pistol": (Vec3(0.26, -0.15, 0.78), Vec3(1, -6, -3)),
        "rifle": (Vec3(0.22, -0.17, 0.6), Vec3(1, -3, -2)),
        "bottle": (Vec3(0.27, -0.2, 0.68), Vec3(5, -15, -6)),
        "door": (Vec3(0.31, -0.23, 0.75), Vec3(8, -30, 6)),
        "bed": (Vec3(0.28, -0.24, 0.75), Vec3(10, -30, 4)),
        "blade": (Vec3(0.28, -0.16, 0.62), Vec3(-4, -10, -6)),
    }
    BLADE_POSES = {"knife": (Vec3(0.28, -0.16, 0.62), Vec3(-4, -10, -6)),
                   "cutlass": (Vec3(0.32, -0.18, 0.62), Vec3(-6, -14, -12))}

    def __init__(self, textures):
        super().__init__(parent=camera, shader=desert_shader)
        self.POSES = dict(ViewModel.POSES)      # per instance: the blade pose depends on the blade you chose
        self.items = {name: self.attachNewNode(name) for name in ITEMS}
        self.hands = {}                               # item -> its hand nodes (built in set_outfit)
        self.muzzles, self.flashes = {}, {}
        self.mod_nodes = []                           # gun attachments you bought (see fit_mods)
        self.barrel_extra = 0.0                       # how far a long barrel pushes the muzzle forward
        self.gun_models, self.parts, self.guns = {}, {}, {"pistol": "revolver", "rifle": "rifle"}
        self.track, self.track_t = None, 0.0          # the keyframed gesture playing now (see play)
        self.part_anim = None                         # (kind, time, duration) for reload moving parts
        self._pistol(textures)
        self._rifle(textures)
        self.torches = self._flashlights(textures)
        self.setShaderInput("flash_power", 0.0)        # the torch lights the world, not the gun it sits on
        self.set_gun("pistol", "revolver")
        self.set_gun("rifle", "rifle")
        self.blades = self._blades()
        self.blade = "knife"
        steel, leather, cork = (0.6, 0.6, 0.65), (0.50, 0.32, 0.18), (0.55, 0.38, 0.2)
        flask = MeshBuilder()
        flask.ball((0, 0, 0), (0.22, 0.26, 0.09), leather)
        flask.cylinder((0, 0.12, 0), 0.03, 0.06, steel, 8)
        flask.cylinder((0, 0.18, 0), 0.04, 0.03, cork, 8)
        flask.slab((-0.11, 0.06, 0), (-0.13, -0.2, 0.02), 0.03, 0.01, (0.35, 0.22, 0.12))
        flask.node(self.items["flask"])
        bottle = MeshBuilder()
        bottle.ball((0, 0, 0), 0.17, (0.85, 0.12, 0.16))
        bottle.cylinder((0, 0.07, 0), 0.035, 0.09, (0.85, 0.12, 0.16), 8)
        bottle.cylinder((0, 0.16, 0), 0.042, 0.035, cork, 8)
        bottle.ball((-0.04, 0.03, -0.06), 0.05, (1.0, 0.7, 0.7))
        bottle.node(self.items["bottle"])
        block = MeshBuilder()
        block.box((0, 0, 0), (0.24, 0.24, 0.24), (0.95, 0.82, 0.62), tile=0.24)
        block.node(self.items["blocks"], textures.brick)
        door = MeshBuilder()
        door.box((0, 0, 0), (0.22, 0.42, 0.04), (1, 1, 1), tile=0.45)
        door.ball((0.07, 0, -0.03), 0.02, (0.85, 0.68, 0.3))
        door.node(self.items["door"], textures.planks)
        bed = MeshBuilder()                         # a rolled-up camp bed
        bed.tube((-0.14, 0, 0), (0.14, 0, 0), 0.08, 0.08, (0.75, 0.16, 0.14), 10)
        for x in (-0.08, 0.08):
            bed.tube((x, 0, 0), (x + 0.01, 0, 0), 0.085, 0.085, (0.45, 0.28, 0.14), 10)
        bed.node(self.items["bed"])
        self.current = "pistol"
        self.flash_time = 0.0
        self.bob_t, self.lag = 0.0, 0.0
        for name, node in self.items.items():
            set_visible(node, name == self.current)
        self.position, self.rotation = self.POSES[self.current]
        self.set_blade("knife")
        self.arm_nodes = []
        self.set_outfit(OUTFITS["nomad"])
        self.setShaderInput("no_fog", 1.0)       # drawn on top of everything, never fogged
        self.setBin("fixed", 10)
        # drawn after the world into a sliver of the depth range right in front of the camera: it always stays
        # on top of walls (no poking through them), but hands and guns still hide each other properly
        self.setDepthTest(True)
        self.setDepthWrite(True)
        # noinspection PyArgumentList
        self.setAttrib(DepthOffsetAttrib.make(0, 0.0, 0.004))

    # where your hands hold each item, in the item's own frame: (fist, wrist, elbow) for each hand
    HANDS = {
        "pistol": [((0.0, -0.1, -0.095), (0.01, -0.17, -0.18), (0.1, -0.55, -0.62)),          # shooting hand
                   ((-0.05, -0.135, -0.06), (-0.12, -0.2, -0.12), (-0.45, -0.5, -0.5))],     # supporting hand
        "rifle": [((0.0, -0.075, 0.0), (0.03, -0.14, -0.08), (0.14, -0.48, -0.46)),
                  ((0.0, -0.075, 0.44), (-0.06, -0.15, 0.37), (-0.32, -0.46, 0.04))],      # under the forestock
        "blade": [((0.0, 0.0, -0.05), (0.01, -0.04, -0.14), (0.08, -0.32, -0.52))],
        "flask": [((0.13, -0.03, 0.0), (0.17, -0.11, -0.08), (0.24, -0.42, -0.5))],
        "bottle": [((0.11, -0.05, 0.0), (0.15, -0.13, -0.08), (0.22, -0.44, -0.5))],
        "blocks": [((0.1, -0.1, 0.0), (0.15, -0.17, -0.08), (0.22, -0.46, -0.5))],
        "door": [((0.09, -0.19, 0.0), (0.13, -0.26, -0.07), (0.2, -0.52, -0.5))],
        "bed": [((0.0, -0.1, 0.0), (0.04, -0.17, -0.08), (0.12, -0.46, -0.5))],
    }

    def set_outfit(self, look):
        """Give your first-person arms the sleeves, cuffs and hands (or gloves) of the outfit you picked."""
        for node in self.arm_nodes:
            node.removeNode()
        self.arm_nodes = []
        self.hands = {}                          # item -> one node per hand, so each can move on its own
        hand = look["glove"] or look["skin"]

        def step(point, direction, distance):
            """point moved `distance` along `direction` (plain (x, y, z) tuples)."""
            length = math.sqrt(sum(v * v for v in direction)) or 1.0
            return tuple(point[i] + direction[i] / length * distance for i in range(3))

        for item, hands in self.HANDS.items():
            self.hands[item] = []
            for fist, wrist, elbow in hands:
                mb = MeshBuilder()
                along = tuple(wrist[i] - elbow[i] for i in range(3))
                reach = tuple(fist[i] - wrist[i] for i in range(3))
                mb.tube(elbow, wrist, 0.082, 0.064, look["sleeve"], 10)                         # forearm
                mb.tube(step(wrist, along, -0.05), step(wrist, along, 0.012), 0.072, 0.07, look["trim"], 10)  # cuff
                mb.tube(wrist, step(fist, reach, -0.02), 0.06, 0.07, hand, 10)                   # palm, no fingers
                mb.ball(fist, (0.11, 0.095, 0.11), hand)                                         # one rounded fist
                node = mb.node(self.items[item])
                self.arm_nodes.append(node)
                self.hands[item].append(node)

    def _muzzle(self, name, z, textures):
        item = self.items[name]
        flash = additive(glowing(quad_node(item, textures.glow, 0.35, (1, 0.8, 0.4, 1), billboard=False)))
        flash.setPos(0, 0.02, z)
        set_visible(flash, False)
        muzzle = item.attachNewNode("muzzle")
        muzzle.setPos(0, 0.02, z)
        self.flashes[name], self.muzzles[name] = flash, muzzle

    MUZZLE_Z = {"revolver": 0.45, "deagle": 0.34, "rifle": 0.97, "sniper": 1.3}

    def _pistol(self, textures):
        """Revolver (with a cylinder that spins on reload) and Desert Eagle (slide + drop-out magazine)."""
        steel, dark, brass, wood = (0.36, 0.37, 0.42), (0.18, 0.18, 0.21), (0.85, 0.64, 0.28), (0.45, 0.25, 0.12)
        revolver = self.items["pistol"].attachNewNode("revolver")
        revolver.setScale(0.8)
        mb = MeshBuilder()
        mb.tube((0, 0.02, 0.05), (0, 0.02, 0.48), 0.032, 0.03, steel, 10)          # barrel
        mb.tube((0, -0.015, 0.06), (0, -0.015, 0.36), 0.02, 0.02, dark, 8)         # ejector rod
        mb.box((0, 0.065, 0.46), (0.014, 0.03, 0.03), dark)                         # front sight
        mb.box((0, 0.0, 0.0), (0.075, 0.1, 0.16), dark)                             # frame
        mb.box((0, 0.06, -0.09), (0.03, 0.04, 0.06), dark, (25, 0, 0))              # hammer
        mb.slab((0, -0.04, -0.08), (0, -0.2, -0.16), 0.07, 0.085, wood)             # grip
        mb.box((0, -0.205, -0.163), (0.072, 0.02, 0.09), brass, (-25, 0, 0))        # butt cap
        mb.box((0, -0.075, 0.0), (0.012, 0.05, 0.012), dark)                        # trigger
        mb.tube((0, -0.05, 0.05), (0, -0.1, 0.0), 0.008, 0.008, brass, 4)          # trigger guard
        for side in (-1, 1):                                                       # checkered grip panels
            for k in range(4):
                a = (side * 0.044, -0.06 - k * 0.032, -0.095 - k * 0.016)
                mb.box(a, (0.006, 0.022, 0.05), (0.32, 0.17, 0.08), (25, 0, 0))
            mb.ball((side * 0.04, 0.0, 0.03), 0.009, brass)                        # frame screws
            mb.ball((side * 0.046, -0.12, -0.12), 0.008, brass)                    # grip screw
        mb.box((0, 0.06, 0.02), (0.05, 0.016, 0.2), (0.44, 0.45, 0.5))              # top strap
        mb.box((0, 0.072, -0.06), (0.03, 0.02, 0.016), dark)                        # rear sight notch
        mb.tube((0, 0.02, 0.47), (0, 0.02, 0.49), 0.036, 0.036, (0.5, 0.5, 0.55), 10)   # muzzle crown
        mb.node(revolver)
        cylinder = revolver.attachNewNode("cylinder")
        cylinder.setPos(0, 0.0, 0.01)
        cyl = MeshBuilder()
        cyl.tube((0, 0, -0.06), (0, 0, 0.06), 0.046, 0.046, steel, 6)
        cyl.tube((0, 0, 0.06), (0, 0, 0.07), 0.046, 0.036, dark, 6)
        for k in range(6):                                                         # chamber flutes
            a = k / 6 * 2 * math.pi + math.pi / 6
            cyl.box((math.sin(a) * 0.044, math.cos(a) * 0.044, 0), (0.012, 0.012, 0.1), dark)
        cyl.node(cylinder)
        deagle = self.items["pistol"].attachNewNode("deagle")
        deagle.setScale(0.8)
        frame = MeshBuilder()
        frame.box((0, -0.005, 0.1), (0.066, 0.045, 0.3), dark)                      # frame / dust cover
        frame.slab((0, -0.03, -0.05), (0, -0.22, -0.13), 0.07, 0.09, (0.2, 0.18, 0.17))   # rubber grip
        frame.box((0, -0.07, 0.06), (0.012, 0.05, 0.012), dark)                     # trigger
        frame.tube((0, -0.04, 0.12), (0, -0.1, 0.05), 0.009, 0.009, dark, 4)       # trigger guard
        frame.node(deagle)
        slide = deagle.attachNewNode("slide")
        sl = MeshBuilder()
        sl.box((0, 0.045, 0.13), (0.072, 0.07, 0.42), (0.68, 0.69, 0.72))          # big polished slide
        sl.box((0, 0.082, 0.13), (0.03, 0.006, 0.4), (0.85, 0.86, 0.9))             # top rib glint
        for k in range(5):                                                         # serrations
            sl.box((0, 0.045, -0.03 + k * 0.018), (0.074, 0.05, 0.006), dark)
        sl.box((0, 0.088, 0.32), (0.012, 0.02, 0.02), dark)                         # front sight
        sl.box((0, 0.088, -0.05), (0.03, 0.02, 0.02), dark)                         # rear sight
        sl.tube((0, 0.03, 0.34), (0, 0.03, 0.36), 0.022, 0.022, dark, 8)           # muzzle crown
        sl.node(slide)
        mag = deagle.attachNewNode("magazine")
        mag.setPos(0, -0.13, -0.09)
        mg = MeshBuilder()
        mg.slab((0, 0.08, 0.04), (0, -0.09, -0.04), 0.05, 0.06, (0.3, 0.3, 0.33))
        mg.box((0, -0.1, -0.045), (0.06, 0.02, 0.08), dark)                         # base plate
        mg.node(mag)
        self.gun_models["pistol"] = {"revolver": revolver, "deagle": deagle}
        self.parts.update({"cylinder": cylinder, "slide": slide, "magazine": mag})
        self._muzzle("pistol", self.MUZZLE_Z["revolver"], textures)

    def _rifle(self, textures):
        """Hunting rifle and sniper rifle - both with a bolt you work on reload."""
        steel, dark, wood = (0.34, 0.35, 0.4), (0.16, 0.16, 0.19), (0.48, 0.27, 0.12)
        rifle = self.items["rifle"].attachNewNode("hunting")
        mb = MeshBuilder()
        mb.tube((0, 0.02, 0.15), (0, 0.02, 0.95), 0.02, 0.017, steel, 10)          # barrel
        mb.box((0, 0.0, 0.1), (0.055, 0.075, 0.32), dark)                           # receiver
        mb.box((0, -0.015, 0.45), (0.05, 0.05, 0.5), wood)                          # forestock
        mb.slab((0, -0.01, -0.05), (0, -0.09, -0.48), 0.05, 0.1, wood)              # stock
        mb.tube((0, 0.075, -0.03), (0, 0.075, 0.33), 0.022, 0.022, dark, 10)       # scope
        mb.tube((0, 0.075, 0.3), (0, 0.075, 0.36), 0.03, 0.03, dark, 10)
        mb.box((0, -0.06, 0.08), (0.012, 0.05, 0.012), dark)                        # trigger
        mb.tube((0, -0.03, 0.12), (0, -0.075, 0.04), 0.007, 0.007, dark, 4)        # trigger guard
        for z in (0.03, 0.24):                                                     # scope rings
            mb.tube((0, 0.075, z - 0.012), (0, 0.075, z + 0.012), 0.03, 0.03, steel, 10)
            mb.box((0, 0.04, z), (0.03, 0.05, 0.02), steel)
        mb.tube((0, 0.11, 0.13), (0, 0.125, 0.13), 0.014, 0.014, steel, 8)         # elevation turret
        mb.box((0, 0.045, 0.96), (0.008, 0.03, 0.012), dark)                        # front sight post
        for k in range(3):                                                         # wood grain on the stock
            mb.slab((0, -0.01 - k * 0.022, -0.08), (0, -0.04 - k * 0.022, -0.44), 0.052, 0.006,
                    (0.38, 0.2, 0.08))
            mb.box((0, -0.035 + k * 0.012, 0.45), (0.052, 0.004, 0.46), (0.4, 0.21, 0.09))
        mb.box((0, -0.1, -0.47), (0.055, 0.1, 0.03), (0.15, 0.12, 0.1))             # rubber butt pad
        for z in (-0.3, 0.6):                                                      # sling swivels and sling
            mb.tube((0, -0.07, z), (0, -0.1, z), 0.012, 0.012, steel, 5)
        mb.tube((0.0, -0.11, -0.3), (0.0, -0.16, 0.15), 0.012, 0.012, (0.32, 0.22, 0.14), 4)
        mb.tube((0.0, -0.16, 0.15), (0.0, -0.11, 0.6), 0.012, 0.012, (0.32, 0.22, 0.14), 4)
        mb.node(rifle)
        lens = MeshBuilder()                                                       # the scope lenses glint
        lens.tube((0, 0.075, 0.361), (0, 0.075, 0.365), 0.026, 0.026, (0.35, 0.55, 0.75), 10)
        lens.tube((0, 0.075, -0.034), (0, 0.075, -0.03), 0.018, 0.018, (0.2, 0.3, 0.45), 10)
        glowing(lens.node(rifle))
        sniper = self.items["rifle"].attachNewNode("sniper")
        olive, black = (0.36, 0.38, 0.28), (0.1, 0.1, 0.11)
        sn = MeshBuilder()
        sn.tube((0, 0.02, 0.15), (0, 0.02, 1.24), 0.024, 0.02, black, 10)          # long heavy barrel
        sn.box((0, 0.02, 1.26), (0.06, 0.05, 0.08), black)                           # muzzle brake
        sn.box((0, 0.0, 0.1), (0.06, 0.08, 0.34), black)                             # receiver
        sn.box((0, -0.02, 0.45), (0.06, 0.06, 0.5), olive)                           # synthetic forestock
        sn.slab((0, -0.01, -0.05), (0, -0.1, -0.5), 0.055, 0.12, olive)              # stock
        sn.box((0, 0.02, -0.4), (0.05, 0.05, 0.12), olive)                           # cheek rest
        sn.tube((0, 0.095, -0.08), (0, 0.095, 0.4), 0.032, 0.032, black, 12)       # big scope
        sn.tube((0, 0.095, 0.36), (0, 0.095, 0.46), 0.046, 0.046, black, 12)
        sn.tube((0, 0.095, -0.12), (0, 0.095, -0.06), 0.04, 0.04, black, 12)
        sn.box((0, 0.095, 0.15), (0.03, 0.03, 0.03), black)                          # turret
        for s in (-1, 1):                                                           # folded bipod legs
            sn.tube((0.03 * s, -0.04, 0.62), (0.035 * s, -0.05, 0.9), 0.008, 0.008, steel, 4)
        sn.box((0, -0.065, 0.08), (0.012, 0.05, 0.012), dark)
        for z in (-0.02, 0.32):                                                    # heavy scope rings
            sn.tube((0, 0.095, z - 0.016), (0, 0.095, z + 0.016), 0.04, 0.04, (0.2, 0.2, 0.22), 12)
            sn.box((0, 0.05, z), (0.04, 0.06, 0.03), (0.2, 0.2, 0.22))
        sn.tube((0.035, 0.095, 0.15), (0.05, 0.095, 0.15), 0.016, 0.016, black, 8)  # windage turret
        for k in range(6):                                                         # fluted barrel
            sn.box((0, 0.045, 0.3 + k * 0.12), (0.052, 0.008, 0.08), (0.18, 0.18, 0.2))
        for k in range(4):                                                         # grippy stock texture
            sn.box((0, -0.035, -0.12 - k * 0.07), (0.058, 0.006, 0.04), (0.28, 0.3, 0.22))
        sn.box((0, -0.11, -0.5), (0.06, 0.12, 0.03), (0.12, 0.12, 0.12))            # recoil pad
        sn.node(sniper)
        sn_lens = MeshBuilder()
        sn_lens.tube((0, 0.095, 0.461), (0, 0.095, 0.465), 0.04, 0.04, (0.3, 0.5, 0.75), 12)
        sn_lens.tube((0, 0.095, -0.124), (0, 0.095, -0.12), 0.032, 0.032, (0.2, 0.3, 0.45), 12)
        glowing(sn_lens.node(sniper))
        bolts = []
        for model in (rifle, sniper):                                              # each has its own bolt
            bolt = model.attachNewNode("bolt")
            bt = MeshBuilder()
            bt.tube((0.035, 0.02, 0.05), (0.08, 0.0, 0.02), 0.008, 0.008, steel, 4)
            bt.ball((0.08, 0.0, 0.02), 0.03, steel)
            bt.node(bolt)
            bolts.append(bolt)
        self.gun_models["rifle"] = {"rifle": rifle, "sniper": sniper}
        self.parts.update({"bolt_rifle": bolts[0], "bolt_sniper": bolts[1]})
        self._muzzle("rifle", self.MUZZLE_Z["rifle"], textures)

    def _flashlights(self, textures):
        """A small torch clamped under the barrel of the sidearm and the long gun. Returns {slot: lit parts}."""
        torches = {}
        for slot, (y, z0, z1) in (("pistol", (-0.062, 0.1, 0.26)), ("rifle", (-0.058, 0.4, 0.6))):
            item = self.items[slot]
            body = MeshBuilder()
            body.tube((0, y, z0), (0, y, z1), 0.026, 0.031, (0.11, 0.11, 0.13), 10)
            body.box((0, y + 0.03, (z0 + z1) / 2), (0.018, 0.03, 0.06), (0.08, 0.08, 0.09))    # rail clamp
            body.box((0.03, y, z0 + 0.03), (0.012, 0.012, 0.02), (0.6, 0.15, 0.1))             # switch
            body.node(item)
            lens = MeshBuilder()
            lens.tube((0, y, z1), (0, y, z1 + 0.006), 0.027, 0.027, (1.0, 0.97, 0.82), 10)
            lens_node = glowing(lens.node(item))
            glare = additive(glowing(quad_node(item, textures.glow, 0.14, (1, 0.95, 0.8, 0.8), billboard=False)))
            glare.setPos(0, y, z1 + 0.015)
            for node in (lens_node, glare):
                set_visible(node, False)
            torches[slot] = (lens_node, glare)
        return torches

    def torch_on(self, on):
        for slot, parts in self.torches.items():
            for node in parts:
                set_visible(node, on and slot == self.current)

    def set_gun(self, slot, kind):
        """Show the gun picked in the start menu for this slot and move its muzzle flash to its barrel."""
        self.guns[slot] = kind
        for name, node in self.gun_models[slot].items():
            set_visible(node, name == kind)
        self.flashes[slot].setZ(self.MUZZLE_Z[kind] + self.barrel_extra)
        self.muzzles[slot].setZ(self.MUZZLE_Z[kind] + self.barrel_extra)

    # where attachments go on each gun (its own model coordinates): barrel height, barrel end, barrel radius,
    # laser position, and the magazine extension's position and size (or None)
    MOUNT_POINTS = {
        "revolver": (0.02, 0.49, 0.03, (-0.05, -0.01, 0.26), ((0, -0.24, -0.185), (0.06, 0.06, 0.07))),
        "deagle": (0.03, 0.36, 0.024, (0, -0.055, 0.22), ((0, -0.36, -0.14), (0.05, 0.13, 0.06))),
        "rifle": (0.02, 0.95, 0.018, (0.035, -0.035, 0.72), ((0, -0.085, 0.14), (0.04, 0.13, 0.09))),
        "sniper": (0.02, 1.30, 0.022, (0.04, -0.03, 0.95), ((0, -0.09, 0.14), (0.045, 0.14, 0.09))),
    }

    def fit_mods(self, mods):
        """Show the attachments you bought on every gun: a long barrel, a laser sight, an extended magazine,
        a speed-loader pouch and a gold hair trigger."""
        for node in self.mod_nodes:
            node.removeNode()
        self.mod_nodes = []
        dark, steel, gold = (0.12, 0.12, 0.14), (0.42, 0.43, 0.48), (0.95, 0.75, 0.25)
        long_barrel = "barrel" in mods
        for slot, models in self.gun_models.items():
            for kind, model in models.items():
                by, bz, br, laser, mag = self.MOUNT_POINTS[kind]
                mb = MeshBuilder()
                if long_barrel:                                  # a long, ribbed barrel extension
                    mb.tube((0, by, bz), (0, by, bz + 0.16), br * 1.35, br * 1.25, dark, 10)
                    for k in range(3):
                        mb.tube((0, by, bz + 0.03 + k * 0.045), (0, by, bz + 0.045 + k * 0.045),
                                br * 1.5, br * 1.5, steel, 10)
                if "laser" in mods:                              # a laser sight clamped to the barrel
                    lx, ly, lz = laser
                    mb.box((lx, ly, lz), (0.03, 0.03, 0.1), dark)
                    mb.box((lx, ly + 0.02, lz), (0.02, 0.015, 0.05), steel)
                if "ext_mag" in mods and kind != "revolver":     # a long magazine sticking out below
                    mb.box(mag[0], mag[1], (0.3, 0.3, 0.33))
                    mb.box((mag[0][0], mag[0][1] - mag[1][1] / 2, mag[0][2]), (mag[1][0] * 1.15, 0.02,
                                                                               mag[1][2] * 1.15), dark)
                if "ext_mag" in mods and kind == "revolver":     # a brass drum of spare rounds on the grip
                    mb.box(mag[0], mag[1], gold)
                if "loader" in mods:                             # a speed-loader pouch on the side
                    mb.box((-0.045, -0.03, 0.02 if slot == "pistol" else 0.2), (0.02, 0.05, 0.06),
                           (0.4, 0.26, 0.14))
                if "trigger" in mods:                            # a gold hair trigger
                    mb.box((0, -0.075 if slot == "pistol" else -0.06, 0.0 if kind == "revolver" else 0.07),
                           (0.016, 0.055, 0.016), gold)
                if not mb.vertices:
                    continue
                node = model.attachNewNode("mods")
                mb.node(node)
                self.mod_nodes.append(node)
                if "laser" in mods:                              # the laser's red eye glows
                    lx, ly, lz = laser
                    dot = MeshBuilder()
                    dot.tube((lx, ly, lz + 0.05), (lx, ly, lz + 0.056), 0.008, 0.008, (1.0, 0.1, 0.05), 6)
                    glowing(dot.node(node))
        self.barrel_extra = 0.16 * 0.8 if long_barrel else 0.0     # (the guns are drawn at 0.8 scale)
        for slot, kind in list(self.guns.items()):
            self.set_gun(slot, kind)                 # moves the muzzle flash out to the new barrel end

    def _blades(self):
        """A hunting knife and a curved cutlass; only the one you chose is shown."""
        steel, edge, brass = (0.72, 0.73, 0.78), (0.9, 0.92, 0.96), (0.85, 0.66, 0.28)
        knife_node = self.items["blade"].attachNewNode("knife")
        knife = MeshBuilder()
        knife.tube((0, 0, -0.11), (0, 0, 0.03), 0.022, 0.024, (0.42, 0.24, 0.11), 8)     # wooden handle
        knife.box((0, 0, -0.115), (0.05, 0.05, 0.012), brass)                              # pommel
        knife.box((0, 0, 0.035), (0.03, 0.09, 0.016), brass)                               # cross guard
        knife.box((0, 0.008, 0.16), (0.008, 0.036, 0.24), steel)                          # blade
        knife.box((0, -0.008, 0.16), (0.009, 0.006, 0.23), edge)                          # sharpened edge
        knife.tube((0, 0.008, 0.28), (0, 0.0, 0.33), 0.018, 0.0, steel, 4)                # point
        knife.node(knife_node)
        knife_node.setScale(0.9)
        cutlass_node = self.items["blade"].attachNewNode("cutlass")
        cutlass_node.setScale(0.8)
        cutlass = MeshBuilder()
        cutlass.tube((0, 0, -0.13), (0, 0, 0.02), 0.022, 0.024, (0.30, 0.17, 0.09), 8)   # grip
        cutlass.ball((0, -0.012, 0.045), (0.11, 0.09, 0.05), brass)                       # cup guard
        cutlass.tube((0, -0.05, 0.04), (0, -0.07, -0.05), 0.008, 0.008, brass, 5)         # knuckle bow
        cutlass.tube((0, -0.07, -0.05), (0, -0.02, -0.13), 0.008, 0.008, brass, 5)
        points = [(0.06 + k * 0.1, 0.08 * (k / 5) ** 2) for k in range(6)]                # blade sweeps upward
        for k, ((z0, y0), (z1, y1)) in enumerate(zip(points, points[1:])):
            slope = math.degrees(math.atan2(y1 - y0, z1 - z0))
            height = 0.055 - k * 0.006
            cutlass.box((0, (y0 + y1) / 2, (z0 + z1) / 2), (0.008, height, 0.11), steel, (-slope, 0, 0))
            cutlass.box((0, (y0 + y1) / 2 - height / 2, (z0 + z1) / 2), (0.009, 0.007, 0.11), edge, (-slope, 0, 0))
        tip_z, tip_y = points[-1]
        cutlass.tube((0, tip_y, tip_z), (0, tip_y + 0.03, tip_z + 0.06), 0.018, 0.0, steel, 4)
        cutlass.node(cutlass_node)
        return {"knife": knife_node, "cutlass": cutlass_node}

    def set_blade(self, kind):
        self.blade = kind
        for name, node in self.blades.items():
            set_visible(node, name == kind)
        self.POSES["blade"] = self.BLADE_POSES[kind]
        if self.current == "blade":
            self.position, self.rotation = self.POSES["blade"]

    def play(self, keys):
        """Play a keyframed gesture of the held item.

        keys: [(position offset, rotation offset, seconds to get there), ...] relative to the item's resting pose.
        The last key should be (Vec3(0, 0, 0), Vec3(0, 0, 0), t) so it ends back at rest.
        """
        for anim in list(self.animations):           # stop any ursina tween fighting over position/rotation
            anim.kill()
        self.animations.clear()
        base_pos, base_rot = self.POSES[self.current]
        frames, t = [(Vec3(self.position), Vec3(self.rotation), 0.0)], 0.0
        for offset, turn, seconds in keys:
            t += seconds
            frames.append((base_pos + offset, base_rot + turn, t))
        self.track, self.track_t = frames, 0.0

    def swing(self):
        """Knife: draw back, then a fast stab.  Cutlass: wind up high on the right, then a big diagonal slash."""
        zero = Vec3(0, 0, 0)
        if self.blade == "knife":
            self.play([(Vec3(0.03, -0.03, -0.12), Vec3(12, 8, 10), 0.08),          # draw back
                       (Vec3(-0.07, 0.05, 0.32), Vec3(-10, -18, -5), 0.06),        # stab!
                       (Vec3(-0.06, 0.05, 0.3), Vec3(-8, -16, -5), 0.06),          # hold for the hit
                       (zero, zero, 0.18)])
        else:
            self.play([(Vec3(0.14, 0.2, -0.06), Vec3(-45, 35, 45), 0.2),           # raise it over the shoulder
                       (Vec3(-0.3, 0.06, 0.2), Vec3(12, -55, -50), 0.11),          # slash down and across
                       (Vec3(-0.36, 0.03, 0.17), Vec3(18, -62, -56), 0.1),         # follow through
                       (zero, zero, 0.32)])

    def reload_gesture(self, duration):
        """Each gun is reloaded its own way: the moving parts are animated in tick()."""
        zero = Vec3(0, 0, 0)
        kind = self.guns.get(self.current)
        d = duration
        if kind == "revolver":       # tip it to the side, the cylinder spins as rounds go in, flick it shut
            keys = [(Vec3(-0.1, 0.07, -0.08), Vec3(-15, 10, -60), d * 0.18),
                    (Vec3(-0.1, 0.07, -0.08), Vec3(-12, 10, -62), d * 0.6),
                    (Vec3(0.02, 0.03, 0), Vec3(-6, 0, 12), d * 0.1), (zero, zero, d * 0.12)]
        elif kind == "deagle":       # tilt, mag drops out, new mag slapped in, slide racked
            keys = [(Vec3(-0.04, -0.03, -0.04), Vec3(-25, 12, -25), d * 0.18),
                    (Vec3(-0.04, -0.03, -0.04), Vec3(-22, 12, -25), d * 0.42),
                    (Vec3(-0.04, 0.02, -0.04), Vec3(-30, 12, -25), d * 0.08),          # slap
                    (Vec3(-0.02, 0.0, -0.06), Vec3(-10, 18, -15), d * 0.17),           # rack the slide
                    (zero, zero, d * 0.15)]
        else:                        # bolt action: roll the rifle over, work the bolt, feed rounds, close it
            keys = [(Vec3(-0.06, -0.04, -0.02), Vec3(-12, 12, 35), d * 0.18),
                    (Vec3(-0.06, -0.05, -0.02), Vec3(-10, 12, 38), d * 0.64),
                    (Vec3(0, 0, -0.03), Vec3(-4, 0, 6), d * 0.08), (zero, zero, d * 0.1)]
        self.play(keys)
        self.part_anim = (kind, 0.0, d)

    # how the working hand moves through each reload: (which hand, [(time 0-1, offset in the gun's frame)])
    _BOLT, _BOLT_BACK = (0.08, 0.075, 0.02), (0.08, 0.075, -0.1)           # on the bolt knob, then pulled back
    _FEED, _PRESS = (0.03, 0.12, 0.06), (0.03, 0.085, 0.06)                # thumbing rounds into the rifle
    _BOLT_HAND = (0, [(0.0, (0, 0, 0)), (0.12, _BOLT), (0.2, _BOLT), (0.29, _BOLT_BACK), (0.38, _BOLT),
                      (0.46, _FEED), (0.53, _PRESS), (0.6, _FEED), (0.67, _PRESS), (0.75, _BOLT),
                      (0.84, _BOLT_BACK), (0.93, _BOLT), (1.0, (0, 0, 0))])
    RELOAD_HANDS = {
        # revolver: the support hand drops to the belt for rounds, then pushes them into the cylinder
        "revolver": (1, [(0.0, (0, 0, 0)), (0.16, (0, 0, 0)), (0.28, (-0.12, -0.3, -0.08)),
                         (0.38, (-0.03, 0.03, 0.03)), (0.46, (-0.05, 0.0, 0.01)), (0.54, (-0.03, 0.03, 0.03)),
                         (0.62, (-0.05, 0.0, 0.01)), (0.7, (-0.03, 0.03, 0.03)), (0.8, (0, 0, 0)), (1.0, (0, 0, 0))]),
        # desert eagle: the hand fetches a fresh magazine, slaps it in, then reaches over to rack the slide
        "deagle": (1, [(0.0, (0, 0, 0)), (0.24, (0, 0, 0)), (0.34, (0.0, -0.34, 0.02)), (0.44, (0.0, -0.32, 0.02)),
                       (0.62, (0.02, -0.06, 0.03)), (0.7, (0.04, 0.17, 0.09)), (0.78, (0.04, 0.17, -0.02)),
                       (0.86, (0.04, 0.16, -0.08)), (0.94, (0, 0, 0)), (1.0, (0, 0, 0))]),
        # bolt actions: the trigger hand works the bolt, feeds the rounds, then closes it again
        "rifle": _BOLT_HAND,
        "sniper": _BOLT_HAND,
    }

    def _animate_parts(self, dt):
        """Cylinder spin, magazine swap, slide rack and bolt pull while reloading (and the slide on each shot)."""
        if self.part_anim is None:
            return
        kind, t, d = self.part_anim
        t += dt
        u = t / d
        if kind == "revolver":
            spin = smooth_step(clamp((u - 0.2) / 0.6, 0, 1))
            self.parts["cylinder"].setR(spin * 720)            # two full turns while rounds go in
            self.parts["cylinder"].setX(-0.05 * math.sin(math.pi * clamp((u - 0.15) / 0.7, 0, 1)))   # swung out
        elif kind == "deagle":
            mag = self.parts["magazine"]
            if u < 0.3:                                       # old mag falls out
                mag.setY(-0.13 - 0.5 * smooth_step(clamp((u - 0.15) / 0.15, 0, 1)))
            elif u < 0.68:                                    # new one pushed home
                mag.setY(-0.13 - 0.3 * (1 - smooth_step(clamp((u - 0.45) / 0.23, 0, 1))))
            else:
                mag.setY(-0.13)
            set_visible(mag, not 0.3 <= u < 0.42)
            rack = clamp((u - 0.7) / 0.18, 0, 1)
            self.parts["slide"].setZ(-0.09 * math.sin(math.pi * rack))
        elif kind == "shot":                                  # the Desert Eagle's slide blows back on a shot
            self.parts["slide"].setZ(-0.08 * math.sin(math.pi * clamp(u, 0, 1)))
        elif kind in ("rifle", "sniper"):
            bolt = self.parts["bolt_" + kind]
            pull = 0.0
            for start in (0.2, 0.75):                        # open the bolt, later close it
                pull = max(pull, math.sin(math.pi * clamp((u - start) / 0.18, 0, 1)))
            bolt.setZ(-0.12 * pull)
            bolt.setR(-50 * min(1.0, pull * 2))
        hand_keys = self.RELOAD_HANDS.get(kind)              # and the hand that does the work moves with it
        if hand_keys is not None and self.current in self.hands:
            index, keys = hand_keys
            self.hands[self.current][index].setPos(keyframe(keys, u))
        if t >= d:
            self.reset_parts()
        else:
            self.part_anim = (kind, t, d)

    def reset_parts(self):
        """Every moving part back where it belongs (end of a reload, or a reload cut short)."""
        self.part_anim = None
        rest = {"cylinder": (0, 0, 0.01), "slide": (0, 0, 0), "magazine": (0, -0.13, -0.09),
                "bolt_rifle": (0, 0, 0), "bolt_sniper": (0, 0, 0)}
        for name, pos in rest.items():
            self.parts[name].setPos(*pos)
            self.parts[name].setHpr(0, 0, 0)
        set_visible(self.parts["magazine"], True)
        for nodes in self.hands.values():
            for node in nodes:
                node.setPos(0, 0, 0)

    def select(self, name):
        self.track = None                            # switching items cuts any gesture short
        self.reset_parts()
        set_visible(self.items[self.current], False)
        self.current = name
        set_visible(self.items[name], True)
        pos, rot = self.POSES[name]
        self.position = pos + Vec3(0, -0.35, 0)
        self.rotation = rot + Vec3(30, 0, 0)
        self.animate_position(pos, 0.2)
        self.animate_rotation(rot, 0.2)

    def kick(self, strength):
        flash = self.flashes.get(self.current)
        if flash is not None:
            set_visible(flash, True)
            flash.setR(random.uniform(0, 360))
            flash.setScale(1 + strength * 0.4)
            self.flash_time = 0.05
        if self.guns.get(self.current) == "deagle" and self.part_anim is None:
            self.part_anim = ("shot", 0.0, 0.12)     # the slide slams back and forward
        self.track = None
        pos, rot = self.POSES[self.current]
        self.position = pos + Vec3(0, 0.02 * strength, -0.08 * strength)
        self.rotation = rot + Vec3(-12 * strength, random.uniform(-2, 2), 0)
        self.animate_position(pos, 0.2 + 0.1 * strength)
        self.animate_rotation(rot, 0.2 + 0.1 * strength)

    def motion(self, offset, turn, duration):
        """A quick gesture (drink, place) that returns to the resting pose."""
        zero = Vec3(0, 0, 0)
        self.play([(offset, turn, duration * 0.3), (offset, turn, duration * 0.4), (zero, zero, duration * 0.3)])

    def muzzle_world(self):
        muzzle = self.muzzles.get(self.current)
        return Vec3(*muzzle.getPos(scene)) if muzzle is not None else camera.world_position

    def sway(self, dt, pace, turn):
        """The held item bobs with your steps, breathes when you stand still and lags behind quick turns.

        pace: 0 standing, 1 walking, ~1.5 sprinting.  turn: how fast you are turning (degrees per second).
        """
        self.bob_t += dt * (1.6 + pace * 8.0)
        amp = 0.004 + 0.016 * pace
        self.lag += (clamp(-turn * 0.0004, -0.05, 0.05) - self.lag) * min(1.0, dt * 8)
        node = self.items[self.current]
        node.setPos(math.sin(self.bob_t) * amp + self.lag, -abs(math.cos(self.bob_t)) * amp * 1.4, 0)
        node.setR(self.lag * 160)

    def tick(self, dt):
        if self.track is not None:                   # play the keyframed gesture
            self.track_t += dt
            frames = self.track
            if self.track_t >= frames[-1][2]:
                self.position, self.rotation = frames[-1][0], frames[-1][1]
                self.track = None
            else:
                for (p0, r0, t0), (p1, r1, t1) in zip(frames, frames[1:]):
                    if self.track_t < t1:
                        u = smooth_step((self.track_t - t0) / max(t1 - t0, 1e-4))
                        self.position = p0 + (p1 - p0) * u
                        self.rotation = r0 + (r1 - r0) * u
                        break
        self._animate_parts(dt)
        if self.flash_time > 0:
            self.flash_time -= dt
            if self.flash_time <= 0:
                for flash in self.flashes.values():
                    set_visible(flash, False)


# --------------------------------------------------------------------------
#  Heads-up display and menus
# --------------------------------------------------------------------------
class Hud:
    def __init__(self, textures):
        ui = camera.ui
        aspect = window.aspect_ratio
        self.textures = textures
        self.root = Entity(parent=ui)
        self.bars = {}
        bar_kinds = (("water", textures.drop, color.rgb32(70, 160, 235)),
                     ("health", textures.heart, color.rgb32(220, 60, 50)),
                     ("sunburn", textures.sun_icon, color.rgb32(255, 140, 40)))
        for k, (name, icon, tint) in enumerate(bar_kinds):
            y = -0.44 + k * 0.055
            x = -aspect / 2 + 0.06
            Entity(parent=self.root, model="quad", texture=textures.bar, position=(x + 0.2, y), scale=(0.38, 0.042))
            self.bars[name] = Entity(parent=self.root, model="quad", color=tint, origin=(-0.5, 0),
                                     position=(x + 0.025, y), scale=(0.35, 0.022), z=-0.01)
            Entity(parent=self.root, model="quad", texture=icon, position=(x, y), scale=0.05, z=-0.02)
        self.frames, self.counts, self.slot_icons = [], [], []
        for i, name in enumerate(SLOTS):
            x = (i - (len(SLOTS) - 1) / 2) * 0.1
            self.frames.append(Entity(parent=self.root, model="quad", texture=textures.slot, position=(x, -0.43),
                                      scale=0.09))
            self.slot_icons.append(Entity(parent=self.root, model="quad", texture=textures.icons[name],
                                          position=(x, -0.425), scale=0.07, z=-0.01))
            Text(parent=self.root, text=str(i + 1), origin=(-0.5, 0.5), position=(x - 0.04, -0.39), scale=0.75,
                 color=color.rgb32(255, 230, 170), z=-0.02)
            self.counts.append(Text(parent=self.root, text="", origin=(0.5, -0.5), position=(x + 0.04, -0.47),
                                    scale=0.85, color=color.rgb32(255, 245, 225), z=-0.02))
        self.hint = Text(parent=self.root, text="", origin=(0, 0), y=-0.36, scale=0.9, color=color.rgb32(255, 230, 190))
        self.compass_width = 0.9
        Entity(parent=self.root, model="quad", texture=textures.compass, position=(0, 0.44),
               scale=(self.compass_width, 0.07))
        self.marks = []
        for name, bearing in (("N", 0), ("E", 90), ("S", 180), ("W", 270),
                              ("NE", 45), ("SE", 135), ("SW", 225), ("NW", 315)):
            text = Text(parent=self.root, text=name, origin=(0, 0), y=0.44, scale=1.3 if len(name) == 1 else 0.8,
                        color=color.rgb32(255, 230, 170) if len(name) == 1 else color.rgb32(200, 170, 120), z=-0.01)
            self.marks.append((text, bearing))
        self.icons = [("ruin", Entity(parent=self.root, model="quad", texture=textures.chest, y=0.44, scale=0.04,
                                      z=-0.02)),
                      ("oasis", Entity(parent=self.root, model="quad", texture=textures.drop, y=0.44, scale=0.032,
                                       z=-0.02)),
                      ("cave", Entity(parent=self.root, model="quad", texture=textures.cave, y=0.44, scale=0.042,
                                      z=-0.02))]
        # co-op: your partner on the compass (a bright blue marker with the distance under it)
        self.partner_icon = Entity(parent=self.root, model="circle", color=color.rgb32(90, 210, 255), y=0.44,
                                   scale=0.028, z=-0.03, enabled=False)
        Entity(parent=self.partner_icon, model="circle", color=color.rgb32(20, 40, 60), scale=0.55, z=-0.01)
        self.partner_label = Text(parent=self.root, text="", origin=(0, 0), y=0.486, scale=0.68,
                                  color=color.rgb32(140, 225, 255), z=-0.03, enabled=False)
        # boss health bar (top centre, under the compass)
        self.boss_root = Entity(parent=self.root, y=0.30, enabled=False)
        Entity(parent=self.boss_root, model="quad", texture=textures.bar, scale=(0.62, 0.05))
        self.boss_bar = Entity(parent=self.boss_root, model="quad", color=color.rgb32(170, 25, 30), origin=(-0.5, 0),
                               x=-0.29, scale=(0.58, 0.026), z=-0.01)
        Entity(parent=self.boss_root, model="quad", texture=textures.skull, x=-0.34, scale=0.055, z=-0.02)
        self.boss_name = Text(parent=self.boss_root, text="", origin=(0, 0), y=0.045, scale=1.1,
                              color=color.rgb32(255, 200, 170), z=-0.02)
        self.distance = Text(parent=self.root, text="", origin=(0, 0), y=0.39, scale=0.9,
                             color=color.rgb32(255, 230, 180))
        self.gang_timer = Text(parent=self.root, text="", origin=(0, 0), y=0.35, scale=1.1,
                               color=color.rgb32(255, 170, 110), z=-0.02)     # motorcycle gang countdown
        self.boost_timer = Text(parent=self.root, text="", origin=(0, 0), y=-0.3, scale=1.4,
                                color=color.rgb32(255, 190, 40), z=-0.02)     # adrenaline countdown
        self.crosshair = Entity(parent=self.root, model="quad", texture=textures.crosshair, scale=0.035)
        self.hitmarker = Entity(parent=self.root, model="quad", texture=textures.hitmarker, scale=0.05,
                                color=color.rgba(1, 1, 1, 0), z=-0.01)
        self.stats = Text(parent=self.root, text="", origin=(-0.5, 0.5), position=(-aspect / 2 + 0.04, 0.475),
                          scale=1.0, color=color.rgb32(255, 230, 180))
        Entity(parent=self.root, model="quad", texture=textures.fabric, position=(-aspect / 2 + 0.058, 0.418),
               scale=0.04, z=-0.01)                                      # fabrics: the traders' money
        self.fabric_text = Text(parent=self.root, text="", origin=(-0.5, 0), position=(-aspect / 2 + 0.085, 0.418),
                                scale=1.0, color=color.rgb32(255, 230, 180))
        self.msg = Text(parent=ui, text="", origin=(0, 0), y=-0.22, scale=1.5, color=color.rgb32(255, 236, 200))
        self.msg_time = 0.0
        self.hurt = Entity(parent=ui, model="quad", texture=textures.vignette_red, scale=(aspect, 1),
                           color=color.rgba(1, 1, 1, 0), z=1)
        self.heat = Entity(parent=ui, model="quad", texture=textures.vignette_heat, scale=(aspect, 1),
                           color=color.rgba(1, 1, 1, 0), z=1)
        self.storm_tint = Entity(parent=ui, model="quad", scale=(aspect, 1), color=color.rgba(0.75, 0.5, 0.3, 0), z=2)
        self.indoor = Entity(parent=ui, model="quad", scale=(aspect, 1), color=color.rgba(0.08, 0.05, 0.03, 0), z=2.5)
        self.fade = Entity(parent=ui, model="quad", scale=(aspect, 1), color=color.rgba(0, 0, 0, 0), z=0.2)
        self.scope = Entity(parent=ui, model="quad", texture=ui_texture(scope_image(aspect)), scale=(aspect, 1), z=0.5,
                            enabled=False)
        self.paused = False                      # the Esc menu is up (over the game)
        self.title_ui = self._title_screen(aspect)
        self.dead_ui, self.stat_values, self.rise_button = self._death_screen(aspect)
        self.won_ui, self.won_record, self.again_button = self._victory_screen(aspect)
        self.flare_note = Text(parent=self.root, text="RESCUE FLARE READY  -  press G", origin=(0.5, 0.5),
                               position=(aspect / 2 - 0.04, 0.4), scale=1.1, color=color.rgb32(255, 120, 90),
                               enabled=False)
        # the settings' FPS and RAM read-out, top right on every screen (game and menus)
        self.perf = Text(parent=camera.ui, text="", origin=(0.5, 0.5), position=(aspect / 2 - 0.015, 0.493),
                         scale=0.9, color=color.rgb32(255, 240, 200), z=-3, enabled=False)
        self.motes = self._motes(aspect)         # sand drifting across the menus
        self.menu_t = 0.0
        self.inventory, self.inv_entries = self._inventory(textures)
        self.shop, self.shop_title, self.shop_purse = self._shop(textures)
        self.shop_rows = None                    # the current trader's wares (rebuilt for each trader)
        self.shop_buttons = {}
        self.textures = textures
        self.loadout, self.loadout_buttons, self.begin_button = self._loadout(textures)
        self.lobby = self._lobby()
        self.main_menu, self.menu_buttons = self._main_menu()
        self.pause_menu, self.pause_card, self.pause_buttons = self._pause_menu(aspect)
        self.setting_pages, self.setting_buttons, self.setting_values, self.setting_backs = {}, {}, {}, {}
        for page, title in (("settings", "SETTINGS"), ("sound", "SOUND SETTINGS")):
            card, buttons, values, back = self._settings_page(page, title)
            self.setting_pages[page], self.setting_backs[page] = card, back
            self.setting_buttons.update(buttons)
            self.setting_values.update(values)
        self.page = "main"
        self.cause = Text(parent=self.dead_ui, text="", origin=(0, 0), y=0.04 + 0.42 - DEATH_CAUSE_Y * 0.84 / 900,
                          scale=1.4, color=color.rgb32(130, 26, 16), z=-0.05)
        self.selected = -1

    @staticmethod
    def _title_screen(aspect):
        """The start screen: a film-like frame over the desert at sunset, the SANDBOUND emblem and the story.
        (The gear journal on the right is the loadout, see _loadout.)"""
        root = Entity(parent=camera.ui, enabled=False, z=-0.9)
        Entity(parent=root, model="quad", texture=ui_texture(menu_backdrop_image(aspect)), scale=(aspect, 1), z=0.4)
        Entity(parent=root, model="quad", texture=ui_texture(cinema_image(aspect)), scale=(aspect, 1), z=0.3)
        logo = title_logo_image()
        Entity(parent=root, model="quad", texture=ui_texture(logo), position=(-0.41, 0.2),
               scale=(0.88, 0.88 * logo.size[1] / logo.size[0]), z=0.1)
        story = ("A sandstorm swallowed your caravan. You alone walked out of it.",
                 "Beyond the dunes lie lost temples, outlaw hideouts and the red badlands -",
                 "and every night, things crawl out of the dark.  How long can you last?")
        for k, line in enumerate(story):
            Text(parent=root, text=line, origin=(0, 0), position=(-0.41, -0.29 - k * 0.036), scale=0.95,
                 color=color.rgb32(255, 236, 205), z=0.05)
        guide = ("WASD move  -  Shift sprint  -  Ctrl crouch  -  Space jump  -  1-6 hotbar  -  E inventory  "
                 "-  F use / ride / trade  -  B claim bike  -  R reload  -  L flashlight  -  M / N music",)
        for k, line in enumerate(guide):
            Text(parent=root, text=line, origin=(0, 0), position=(0, -0.475 - k * 0.03), scale=0.75,
                 color=color.rgb32(225, 200, 160), z=0.05)
        return root

    @staticmethod
    def _death_screen(aspect):
        """Death: the screen sinks into a dark red haze and a torn page of your journal tells how it ended."""
        root = Entity(parent=camera.ui, enabled=False, z=-0.9)
        Entity(parent=root, model="quad", color=color.rgba(0.05, 0.01, 0.0, 0.45), scale=(aspect, 1), z=0.35)
        Entity(parent=root, model="quad", texture=ui_texture(cinema_image(aspect, (70, 8, 4))), scale=(aspect, 1),
               z=0.3)
        page = death_page_image()
        height = 0.84
        width = height * page.size[0] / page.size[1]
        Entity(parent=root, model="quad", texture=ui_texture(page), scale=(width, height), position=(0, 0.04), z=0.1)
        unit = height / page.size[1]                     # one page pixel in screen units

        def at(py):
            return 0.04 + height / 2 - py * unit

        values = []
        for k in range(5):
            x = (250 + k * 200 - page.size[0] / 2) * unit
            values.append(Text(parent=root, text="", origin=(0, 0), position=(x, at(DEATH_MEDALS_Y)), scale=1.5,
                               color=color.rgb32(70, 30, 10), z=0.0))
        rise = Button(parent=root, model="quad", color=color.rgb32(150, 34, 22), position=(0, at(790)),
                      scale=(0.36, 0.07), highlight_color=color.rgb32(190, 60, 30),
                      pressed_color=color.rgb32(110, 24, 14), z=0.0)
        Text(parent=root, text="RISE AGAIN   (R)", origin=(0, 0), position=(0, at(790)), scale=1.3,
             color=color.rgb32(255, 232, 196), z=-0.05)
        return root, values, rise

    @staticmethod
    def _victory_screen(aspect):
        """You beat the desert: the calm evening backdrop and a journal page telling how you got out.
        Returns (root, the record text, the PLAY AGAIN button)."""
        root = Entity(parent=camera.ui, enabled=False, z=-0.9)
        Entity(parent=root, model="quad", texture=ui_texture(menu_backdrop_image(aspect)), scale=(aspect, 1), z=0.4)
        Entity(parent=root, model="quad", texture=ui_texture(cinema_image(aspect)), scale=(aspect, 1), z=0.3)
        book = journal_image(1300, 1000, "RESCUED!")
        Entity(parent=root, model="quad", texture=ui_texture(book), scale=(0.84 * 1300 / 1000, 0.84), z=0.1)
        ink, faded = color.rgb32(70, 38, 18), color.rgb32(110, 72, 40)
        Text(parent=root, text="You beat the desert!", origin=(0, 0), y=0.24, scale=2.2,
             color=color.rgb32(150, 60, 20), z=0.0)
        Text(parent=root, text="A helicopter saw your flare and flew you out of the sands, home at last.",
             origin=(0, 0), y=0.17, scale=1.0, color=faded, z=0.0)
        record = Text(parent=root, text="", origin=(0, 0), y=0.02, scale=1.25, color=ink, z=0.0)
        again = Button(parent=root, model="quad", color=color.rgb32(150, 60, 20), position=(0, -0.24),
                       scale=(0.36, 0.07), highlight_color=color.rgb32(205, 95, 35),
                       pressed_color=color.rgb32(120, 45, 15), z=0.0)
        Text(parent=root, text="PLAY AGAIN   (R)", origin=(0, 0), position=(0, -0.24), scale=1.3,
             color=color.rgb32(255, 236, 200), z=-0.05)
        return root, record, again

    @staticmethod
    def _motes(aspect):
        """Grains of sand and dust drifting across the menu screens."""
        motes = []
        for _ in range(40):
            size = random.uniform(0.003, 0.009)
            mote = Entity(parent=camera.ui, model="quad", scale=size, z=-1.05, enabled=False,
                          color=color.rgba(1.0, random.uniform(0.75, 0.9), random.uniform(0.5, 0.65),
                                           random.uniform(0.25, 0.7)))
            mote.x, mote.y = random.uniform(-aspect / 2, aspect / 2), random.uniform(-0.5, 0.5)
            motes.append([mote, random.uniform(0.03, 0.12), random.uniform(0, 6)])
        return motes

    def animate_menu(self, dt, aspect):
        """Drifting sand, and the SET OUT / RISE AGAIN buttons glowing like embers."""
        self.menu_t += dt
        for mote, speed, phase in self.motes:
            mote.x += speed * dt
            mote.y += math.sin(self.menu_t * 1.3 + phase) * 0.01 * dt - speed * 0.15 * dt
            if mote.x > aspect / 2 + 0.02:
                mote.x, mote.y = -aspect / 2 - 0.02, random.uniform(-0.5, 0.5)
        pulse = 0.5 + 0.5 * math.sin(self.menu_t * 3)
        self.begin_button.color = color.rgb32(int(160 + 50 * pulse), int(64 + 30 * pulse), 22)
        self.rise_button.color = color.rgb32(int(140 + 50 * pulse), int(30 + 20 * pulse), 20)
        self.again_button.color = color.rgb32(int(160 + 50 * pulse), int(64 + 30 * pulse), 22)

    @staticmethod
    def _inventory(textures):
        """The E screen: every block type you can build with, plus your other supplies."""
        root = Entity(parent=camera.ui, z=-1.5, enabled=False)
        Entity(parent=root, model="quad", color=color.rgba(0.12, 0.08, 0.05, 0.9), scale=(1.12, 0.88), z=0.02)
        Entity(parent=root, model="quad", color=color.rgba(0.85, 0.68, 0.4, 1), scale=(1.135, 0.895), z=0.03)
        Text(parent=root, text="INVENTORY", origin=(0, 0), y=0.39, scale=2.2, color=color.rgb32(255, 225, 160))
        Text(parent=root, text="Click a block, door or bed to build with it  -  hover and press Q to drop one  -  "
                               "E to close", origin=(0, 0), y=-0.405, scale=0.85, color=color.rgb32(220, 190, 150))
        Text(parent=root, text="Building blocks", origin=(-0.5, 0), position=(-0.52, 0.335), scale=1.1,
             color=color.rgb32(255, 210, 150))
        Text(parent=root, text="Supplies", origin=(-0.5, 0), position=(-0.52, -0.19), scale=1.1,
             color=color.rgb32(255, 210, 150))
        entries = []

        def cell(key, x, y, icon, icon_tint, caption):
            button = Button(parent=root, model="quad", texture=textures.slot, color=color.white,
                            highlight_color=color.rgb(1.25, 1.15, 0.9), pressed_color=color.rgb(0.8, 0.8, 0.8),
                            position=(x, y), scale=0.11)
            Entity(parent=root, model="quad", texture=icon, color=color.rgb(*icon_tint), position=(x, y + 0.005),
                   scale=0.075, z=-0.01)
            Text(parent=root, text=caption, origin=(0, 0), position=(x, y - 0.075), scale=0.7,
                 color=color.rgb32(240, 220, 190), z=-0.01)
            count = Text(parent=root, text="", origin=(0.5, -0.5), position=(x + 0.05, y - 0.05), scale=0.9,
                         color=color.rgb32(255, 245, 225), z=-0.02)
            entries.append((key, button, count))

        # building: every block type, then the door and the bed (built and placed like blocks)
        builds = [(("block", kind), textures.icons["blocks"], tint, name)
                  for kind, (name, _, tint) in BLOCK_TYPES.items()]
        builds += [(("item", "door"), textures.icons["door"], (1, 1, 1), "Door (3 tall)"),
                   (("item", "bed"), textures.icons["bed"], (1, 1, 1), "Bed")]
        for k, (entry, picture, tint, name) in enumerate(builds):
            cell(entry, -0.4 + (k % 5) * 0.2, 0.25 - (k // 5) * 0.155, picture, tint, name)
        supplies = (("flask", "Flask sips"), ("pistol", "Revolver ammo"), ("rifle", "Rifle ammo"),
                    ("bottle", "Healing"))
        for k, (item, label) in enumerate(supplies):
            cell(("item", item), -0.3 + k * 0.2, -0.275, textures.icons[item], (1, 1, 1), label)
        return root, entries

    LOADOUT_ON = color.rgb32(236, 178, 86)          # the picked option
    LOADOUT_OFF = color.rgb32(222, 200, 160)

    @staticmethod
    def _shop(textures):
        """The trader's counter, paid for in fabrics. Returns (root, title, purse); stock_shop fills in the wares."""
        root = Entity(parent=camera.ui, z=-1.5, enabled=False)
        Entity(parent=root, model="quad", color=color.rgba(0.12, 0.08, 0.05, 0.92), scale=(0.9, 0.66), z=0.02)
        Entity(parent=root, model="quad", color=color.rgba(0.85, 0.68, 0.4, 1), scale=(0.915, 0.675), z=0.03)
        title = Text(parent=root, text="TRADER", origin=(0, 0), y=0.27, scale=2.2, color=color.rgb32(255, 225, 160))
        Entity(parent=root, model="quad", texture=textures.fabric, position=(-0.1, 0.2), scale=0.05, z=-0.01)
        purse = Text(parent=root, text="", origin=(-0.5, 0), position=(-0.07, 0.2), scale=1.1,
                     color=color.rgb32(255, 230, 180))
        Text(parent=root, text="Click to buy  -  F or Esc to leave", origin=(0, 0), y=-0.29, scale=0.85,
             color=color.rgb32(220, 190, 150))
        return root, title, purse

    def stock_shop(self, role):
        """Lay out this kind of trader's wares as buttons. Returns {ware id: button}."""
        if self.shop_rows is not None:
            destroy(self.shop_rows)
        self.shop_rows = rows = Entity(parent=self.shop)
        set_text(self.shop_title, TRADER_ROLES[role]["title"].upper())
        buttons = {}
        for k, item in enumerate(TRADER_ROLES[role]["wares"]):
            name, price, about, icon, tint = WARES[item]
            y = 0.1 - k * 0.1
            button = Button(parent=rows, model="quad", color=color.rgb32(222, 200, 160), position=(0, y),
                            scale=(0.8, 0.085), highlight_color=color.rgb32(245, 214, 150),
                            pressed_color=color.rgb32(200, 150, 80))
            Entity(parent=rows, model="quad", texture=self.textures.icons[icon], color=color.rgb(*tint),
                   position=(-0.35, y), scale=0.065, z=-0.02)
            Text(parent=rows, text="%s  -  %s" % (name, about), origin=(-0.5, 0), position=(-0.3, y), scale=0.8,
                 color=color.rgb32(60, 36, 20), z=-0.02)
            Text(parent=rows, text="%d" % price, origin=(0.5, 0), position=(0.33, y), scale=1.1,
                 color=color.rgb32(120, 40, 20), z=-0.02)
            Entity(parent=rows, model="quad", texture=self.textures.fabric, position=(0.36, y), scale=0.04, z=-0.02)
            buttons[item] = button
        self.shop_buttons = buttons
        return buttons

    def _loadout(self, textures):
        """The start menu's gear picker: a sidearm, a long gun and a blade (drawn on the title parchment)."""
        root = Entity(parent=camera.ui, z=-1.2, enabled=False, position=(0.43, 0.0))
        book = journal_image(1000, 1120, "EXPEDITION GEAR")
        Entity(parent=root, model="quad", texture=ui_texture(book), scale=(0.82 * 1000 / 1120, 0.82), z=0.05)
        ink, faded = color.rgb32(70, 38, 18), color.rgb32(110, 72, 40)
        buttons = {}
        rows = (("pistol", "SIDEARM", 0.215), ("rifle", "LONG GUN", 0.105), ("blade", "BLADE", -0.005))
        for slot, label, y in rows:
            Text(parent=root, text=label, origin=(-0.5, 0), position=(-0.29, y + 0.042), scale=0.85, color=faded,
                 z=-0.02)
            for k, kind in enumerate(LOADOUT_CHOICES[slot]):
                info = GUNS[kind] if kind in GUNS else BLADES[kind]
                x = -0.145 + k * 0.29
                button = Button(parent=root, model="quad", color=self.LOADOUT_OFF, position=(x, y), scale=(0.28, 0.07),
                                highlight_color=color.rgb32(245, 214, 150), pressed_color=color.rgb32(200, 150, 80))
                Entity(parent=root, model="quad", texture=textures.icons[kind], position=(x - 0.105, y),
                       scale=0.055, z=-0.02)
                Text(parent=root, text=info["name"], origin=(-0.5, 0), position=(x - 0.07, y + 0.014), scale=0.85,
                     color=ink, z=-0.02)
                Text(parent=root, text=info["about"], origin=(-0.5, 0), position=(x - 0.07, y - 0.016), scale=0.62,
                     color=faded, z=-0.02)
                buttons[(slot, kind)] = button
        y = -0.125                                   # your outfit: five looks, each shown by its colours
        Text(parent=root, text="OUTFIT", origin=(-0.5, 0), position=(-0.29, y + 0.05), scale=0.85, color=faded,
             z=-0.02)
        for k, (kind, look) in enumerate(OUTFITS.items()):
            x = -0.232 + k * 0.116
            button = Button(parent=root, model="quad", color=self.LOADOUT_OFF, position=(x, y), scale=(0.108, 0.075),
                            highlight_color=color.rgb32(245, 214, 150), pressed_color=color.rgb32(200, 150, 80))
            for n, part in enumerate(("shirt", "pants", "skin")):        # little colour swatches
                Entity(parent=root, model="quad", color=color.rgb(*look[part]),
                       position=(x - 0.024 + n * 0.024, y + 0.012), scale=(0.02, 0.02), z=-0.02)
            Text(parent=root, text=look["name"].split()[-1], origin=(0, 0), position=(x, y - 0.018), scale=0.62,
                 color=ink, z=-0.02)
            buttons[("outfit", kind)] = button
        begin = Button(parent=root, model="quad", color=color.rgb32(150, 60, 20), position=(0, -0.255),
                       scale=(0.42, 0.085), highlight_color=color.rgb32(205, 95, 35),
                       pressed_color=color.rgb32(120, 45, 15))
        self.begin_label = Text(parent=root, text="SET OUT", origin=(0, 0), position=(0, -0.247), scale=1.9,
                                color=color.rgb32(255, 236, 200), z=-0.02)
        Text(parent=root, text="press Enter", origin=(0, 0), position=(0, -0.28), scale=0.65,
             color=color.rgb32(255, 210, 170), z=-0.02)
        self.gear_back = self._back_button(root, -0.335)
        return root, buttons, begin

    @staticmethod
    def _back_button(root, y):
        back = Button(parent=root, model="quad", color=color.rgb32(110, 80, 60), position=(0, y), scale=(0.2, 0.05),
                      highlight_color=color.rgb32(140, 105, 80), pressed_color=color.rgb32(80, 58, 44))
        Text(parent=root, text="BACK  (Esc)", origin=(0, 0), position=(0, y), scale=0.85,
             color=color.rgb32(255, 236, 200), z=-0.02)
        return back

    # the main menu's choices: (key, label, what it does)
    MENU = (("single", "SINGLE PLAYER", "Survive the desert on your own"),
            ("host", "HOST GAME", "Open a lobby and give a friend the code"),
            ("join", "JOIN GAME", "Type in a friend's lobby code"),
            ("settings", "SETTINGS", "Mouse, view and screen"),
            ("sound", "SOUND SETTINGS", "Music, effects and the wind"),
            ("quit", "QUIT", ""))

    def _main_menu(self):
        """The first thing you see: nothing starts until you pick what to do."""
        root = Entity(parent=camera.ui, z=-1.2, enabled=False, position=(0.43, 0.0))
        book = journal_image(1000, 1120, "MAIN MENU")
        Entity(parent=root, model="quad", texture=ui_texture(book), scale=(0.82 * 1000 / 1120, 0.82), z=0.05)
        ink, faded = color.rgb32(70, 38, 18), color.rgb32(110, 72, 40)
        buttons = {}
        for k, (key, label, about) in enumerate(self.MENU):
            quit_row = key == "quit"
            y = 0.225 - k * 0.088 - (0.02 if quit_row else 0.0)
            button = Button(parent=root, model="quad", position=(0, y), scale=(0.24 if quit_row else 0.52, 0.072),
                            color=color.rgb32(110, 80, 60) if quit_row else self.LOADOUT_OFF,
                            highlight_color=color.rgb32(245, 214, 150), pressed_color=color.rgb32(200, 150, 80))
            if quit_row:
                Text(parent=root, text=label, origin=(0, 0), position=(0, y), scale=1.1,
                     color=color.rgb32(255, 236, 200), z=-0.02)
            else:
                Text(parent=root, text=label, origin=(0, 0), position=(0, y + 0.013), scale=1.35, color=ink, z=-0.02)
                Text(parent=root, text=about, origin=(0, 0), position=(0, y - 0.019), scale=0.7, color=faded,
                     z=-0.02)
            buttons[key] = button
        return root, buttons

    # the Esc menu in the game: (key, label)
    PAUSE = (("resume", "RESUME"), ("settings", "SETTINGS"), ("sound", "SOUND SETTINGS"), ("die", "DIE"),
             ("quit", "QUIT GAME"))

    def _pause_menu(self, aspect):
        """Esc in the game: the world stops behind a dark veil, and a journal card offers what to do.
        Returns (the veil (holds every pause card), the card, {key: button})."""
        veil = Entity(parent=camera.ui, z=-0.8, enabled=False)
        Entity(parent=veil, model="quad", color=color.rgba(0.04, 0.02, 0.01, 0.62), scale=(aspect, 1), z=0.5)
        card = Entity(parent=camera.ui, z=-1.2, enabled=False)
        book = journal_image(1000, 1120, "PAUSED")
        Entity(parent=card, model="quad", texture=ui_texture(book), scale=(0.82 * 1000 / 1120, 0.82), z=0.05)
        Text(parent=card, text="The desert waits for no one...", origin=(0, 0), position=(0, 0.25), scale=0.95,
             color=color.rgb32(110, 72, 40), z=-0.02)
        buttons = {}
        for k, (key, label) in enumerate(self.PAUSE):
            y = 0.165 - k * 0.088
            dark = key in ("die", "quit")
            button = Button(parent=card, model="quad", position=(0, y), scale=(0.46, 0.07),
                            color=color.rgb32(130, 42, 26) if key == "die" else
                            color.rgb32(110, 80, 60) if dark else self.LOADOUT_OFF,
                            highlight_color=color.rgb32(170, 64, 36) if key == "die" else color.rgb32(245, 214, 150),
                            pressed_color=color.rgb32(200, 150, 80))
            Text(parent=card, text=label, origin=(0, 0), position=(0, y), scale=1.3,
                 color=color.rgb32(255, 236, 200) if dark else color.rgb32(70, 38, 18), z=-0.02)
            buttons[key] = button
        Text(parent=card, text="Esc to resume", origin=(0, 0), position=(0, -0.3), scale=0.7,
             color=color.rgb32(110, 72, 40), z=-0.02)
        return veil, card, buttons

    def _settings_page(self, page, title):
        """A settings page: a row per setting with - and + to change it. Returns (root, {(key, step): button},
        {key: value text}, back button)."""
        root = Entity(parent=camera.ui, z=-1.2, enabled=False, position=(0.43, 0.0))
        book = journal_image(1000, 1120, title)
        Entity(parent=root, model="quad", texture=ui_texture(book), scale=(0.82 * 1000 / 1120, 0.82), z=0.05)
        ink, faded = color.rgb32(70, 38, 18), color.rgb32(110, 72, 40)
        buttons, values = {}, {}
        rows = SETTING_ROWS[page]
        gap = 0.072 if len(rows) > 5 else 0.09
        for k, row in enumerate(rows):
            y = 0.225 - k * gap
            Text(parent=root, text=row[1], origin=(-0.5, 0), position=(-0.3, y), scale=0.95, color=ink, z=-0.02)
            for step, x, arrow in ((-1, 0.09, "-"), (1, 0.27, "+")):       # (ursina reads < > as colour tags)
                button = Button(parent=root, model="quad", color=self.LOADOUT_OFF, position=(x, y),
                                scale=(0.048, 0.05), highlight_color=color.rgb32(245, 214, 150),
                                pressed_color=color.rgb32(200, 150, 80))
                Text(parent=root, text=arrow, origin=(0, 0), position=(x, y), scale=1.2, color=ink, z=-0.02)
                buttons[(row[0], step)] = button
            values[row[0]] = Text(parent=root, text="", origin=(0, 0), position=(0.18, y), scale=1.05,
                                  color=color.rgb32(150, 34, 22), z=-0.02)
            Entity(parent=root, model="quad", color=color.rgba(0.43, 0.28, 0.16, 0.35), position=(0, y - gap / 2),
                   scale=(0.6, 0.002), z=-0.01)                                      # a faint ruled line
        Text(parent=root, text="Saved as you change them", origin=(0, 0), position=(0, -0.27), scale=0.7,
             color=faded, z=-0.02)
        return root, buttons, values, self._back_button(root, -0.32)

    def show_page(self, page):
        """Which card the title screen shows: the main menu, the gear journal, or a settings page."""
        self.page = page
        on = self.title_ui.enabled
        self.main_menu.enabled = on and page == "main"
        self.loadout.enabled = on and page == "gear" and not self.lobby.enabled
        self.pause_menu.enabled = self.paused
        self.pause_card.enabled = self.paused and page == "pause"
        for name, card in self.setting_pages.items():
            card.enabled = (on or self.paused) and page == name
            card.x = 0.43 if on else 0.0         # (in the game's Esc menu they sit in the middle)

    def refresh_settings(self):
        for rows in SETTING_ROWS.values():
            for row in rows:
                set_text(self.setting_values[row[0]], setting_text(row))

    def _lobby(self):
        """The co-op lobby card: lobby codes to give out, or a box to type one in."""
        root = Entity(parent=camera.ui, z=-1.6, enabled=False)
        page = journal_image(1200, 820, "CO-OP LOBBY")
        Entity(parent=root, model="quad", texture=ui_texture(page), scale=(0.8 * 1200 / 820, 0.8), z=0.05)
        ink = color.rgb32(70, 38, 18)
        self.lobby_info = Text(parent=root, text="", origin=(0, 0), y=0.2, scale=1.15, color=ink, z=-0.02)
        self.lobby_codes = Text(parent=root, text="", origin=(0, 0), y=0.06, scale=1.45, color=color.rgb32(150, 34, 22),
                                z=-0.02)
        self.lobby_status = Text(parent=root, text="", origin=(0, 0), y=-0.1, scale=0.9,
                                 color=color.rgb32(110, 72, 40), z=-0.02)
        self.lobby_field = InputField(parent=root, y=0.07, character_limit=11, z=-0.03)
        self.lobby_field.scale = (0.4, 0.06)
        self.lobby_join = Button(parent=root, model="quad", color=color.rgb32(150, 60, 20), position=(0.12, -0.24),
                                 scale=(0.2, 0.06), highlight_color=color.rgb32(205, 95, 35), z=-0.02)
        Text(parent=self.lobby_join, text="JOIN", origin=(0, 0), scale=(5, 16.7), color=color.rgb32(255, 236, 200),
             z=-0.01)
        self.lobby_cancel = Button(parent=root, model="quad", color=color.rgb32(110, 80, 60), position=(-0.12, -0.24),
                                   scale=(0.2, 0.06), highlight_color=color.rgb32(140, 105, 80), z=-0.02)
        Text(parent=self.lobby_cancel, text="CANCEL", origin=(0, 0), scale=(5, 16.7),
             color=color.rgb32(255, 236, 200), z=-0.01)
        return root

    def show_lobby(self, on, typing=False):
        self.lobby.enabled = on
        self.show_page(self.page)                # the gear journal steps aside meanwhile
        self.lobby_field.enabled = on and typing
        self.lobby_join.enabled = on and typing
        if on and typing:
            self.lobby_field.active = True

    def mark_loadout(self, picks):
        for (slot, kind), button in self.loadout_buttons.items():
            button.color = self.LOADOUT_ON if picks[slot] == kind else self.LOADOUT_OFF

    def select(self, index):
        if index == self.selected:
            return
        self.selected = index
        for i, frame in enumerate(self.frames):
            frame.texture = self.textures.slot_selected if i == index else self.textures.slot
            frame.scale = 0.1 if i == index else 0.09
        set_text(self.hint, SLOT_HINTS[SLOTS[index]])

    def show(self, name):
        self.paused = name == "pause"
        self.title_ui.enabled = name == "title"
        self.dead_ui.enabled = name == "dead"
        self.won_ui.enabled = name == "won"
        if name != "title":
            self.show_lobby(False)
        self.show_page("pause" if self.paused else "main")    # (back at the title: the main menu again)
        for mote in self.motes:
            mote[0].enabled = name in ("title", "dead", "won")
        self.root.enabled = name is None or name == "pause"
        self.msg.enabled = name is None
        if name in ("dead", "title"):
            self.hurt.color = color.rgba(1, 1, 1, 0)
            self.heat.color = color.rgba(1, 1, 1, 0)
            self.scope.enabled = False

    def say(self, text, duration=3.5):
        self.msg.text = text
        self.msg_time = duration


# --------------------------------------------------------------------------
#  The game
# --------------------------------------------------------------------------
class Game(Entity):
    def __init__(self, app):
        Entity.default_shader = unlit_shader     # UI needs no per-frame fog updates
        super().__init__()
        self.app = app
        self.state = "title"
        self.perf_clock, self.perf_frames = 0.0, 0     # the FPS and RAM read-out (settings), updated twice a second
        self.world_shown = True                 # is the 3D world being drawn (not while in the menus)
        self.sfx = Sfx()
        self.music = Music(app)
        self.textures = Textures()
        self.static_root = Entity(shader=desert_shader)
        self.fx_root = Entity(shader=desert_shader)
        self.unlit_root = Entity(shader=unlit_shader)
        self.world = World(self.textures, self.static_root, self.fx_root)
        self.blocks = Blocks(Entity(shader=desert_shader), self.textures)
        self.home_blocks = self.blocks           # the desert's blocks (the badlands get their own - see travel)
        self.world.blocks = self.blocks
        self.desert = self.world                 # the desert, kept while you're away in the badlands
        self.place_camels(self.world)
        self.badlands = None                     # made the first time you cross the edge of the desert
        self.badlands_door = (0, 0)              # the side of the badlands that leads back to the desert
        self.particles = Particles(self.fx_root, self.unlit_root, self.textures)
        self.sky = sky_dome()
        self.sun = alpha_blend(Entity(model="quad", texture=Texture(self.textures.sun), billboard=True, scale=230,
                                      shader=unlit_shader, color=color.rgba(1, 0.97, 0.9, 1)))
        self.sun.setBin("background", 1)
        self.sun.setDepthWrite(False)
        self.sun_halo = additive(Entity(model="quad", texture=Texture(self.textures.glow), billboard=True, scale=900,
                                        shader=unlit_shader, color=color.rgba(1, 0.8, 0.5, 0.4)))
        self.sun_halo.setBin("background", 1)
        self.moon = alpha_blend(Entity(model="quad", texture=Texture(self.textures.moon), billboard=True, scale=150,
                                       shader=unlit_shader, color=color.rgba(1, 1, 1, 0)))
        self.moon.setBin("background", 1)
        self.moon.setDepthWrite(False)
        self.stars = star_dome()
        self.storm = Sandstorm(self.unlit_root, self.textures)
        self.horde = Horde(self.textures)
        self.people = [CampPerson(Humanoid("native", self.textures, k)) for k in range(12)]
        self.crowds = {}                         # camp index -> the people out and about at that camp
        self.trader_pool = {}                    # role -> traders of that trade (made the first time one is needed)
        self.shop_trader = None                  # the trader whose shop is open
        self.shade_time = 0.0                    # a shade cloak keeps the sun off for this long
        self.main_bike = None                    # the motorcycle you claimed (B): yours to keep and upgrade
        self.mods = set()                        # gun attachments you bought (they fit both your guns)
        self.traders = {}                        # bar index -> the trader standing behind its counter
        self.patron_pool = [Humanoid("patron", self.textures, k) for k in range(16)]
        self.patrons = {}                        # bar index -> the drinkers inside it
        self.patron_talk = 0.0
        self.strolls = {}                        # market shopper -> [goal x, goal z, heading, linger, walking]
        self.speakers = set()                    # people with a speech bubble over their head right now
        self.bubbles = [[Text(parent=scene, text="", billboard=True, origin=(0, 0), scale=13,
                              color=color.rgb32(255, 236, 190), enabled=False), None, 0.0] for _ in range(3)]
        self.chatter_clock = 1.0
        self.coin_clock = 4.0
        self.market_fx_clock = 0.0
        self.quiet_clock = 0.0                   # time until entities without update/input are flagged again
        # two-player co-op (see the "co-op" section): the connection and what we know of your partner
        self.net = None                          # a Net while connected (or waiting in the lobby)
        self.net_role = None                     # "host" (runs the creatures) or "guest" (sees the host's)
        self.lan = self.relay = None             # (host, in the lobby) waiting on this network and online
        self.lan_codes = ""
        self.shown_code = None
        self.lobby_mode = None                   # "host" / "join" while the lobby card is open
        self.net_clock = 0.0
        self.partner = None                      # your partner's latest state: x, y, z, yaw, ride, land, safe
        self.partner_invul = 0.0                 # a moment of grace after your partner is hit (host side)
        self.proxy = False                       # (host) a creature is acting against your partner right now
        self.mirror = {}                         # (guest) the host's creatures shown here: key -> enemy
        self.storm_phase = "calm"
        self.partner_walker = Humanoid("patron", self.textures, 1)
        self.partner_rider = Humanoid("buddy", self.textures)
        self.partner_look = None                 # the outfit your partner picked (their bodies are dressed in it)
        self.partner_items = held_items(self.partner_walker)   # what they can hold (one shown at a time)
        self.error_shown = 0.0                   # when the "something went wrong" note was last shown
        self.drop_count = 0                      # numbers the things you drop (co-op: shared by name)
        self.downed = False                      # co-op: knocked down, waiting for your partner to revive you
        self.down_clock = 0.0
        self.down_note = 0.0
        self.waypoint_count = 0                  # numbers your waypoints (co-op: your partner sees them too)
        self.pending_builds = []                 # (co-op) your partner's building in a land not made here yet
        self.partner_tag = Text(parent=scene, text="PARTNER", billboard=True, origin=(0, 0), scale=1.2,
                                color=color.rgb32(140, 230, 255), enabled=False)
        self.buddy = Humanoid("buddy", self.textures)    # the biker you can hire at a bar
        self.buddy.set_bike("racer")
        self.buddy_time = 0.0                    # seconds he still rides with you
        self.buddy_cool = 0.0
        self.shop_open = False
        self.trade_hint = 0.0
        self.player = Entity()
        self.head = Entity(parent=self.player, y=1.75)
        camera.parent = self.head
        camera.position = (0, 0, 0)
        camera.rotation = (0, 0, 0)
        camera.clip_plane_far = 3000
        camera.fov = 78
        self.view = ViewModel(self.textures)
        self.shadow_nodes = {}                   # enemy -> the soft shadow under it
        self.player_shadow = self.make_shadow()
        self.body = PlayerBody(self.fx_root)     # your legs and boots, seen when you look down
        self.body.build(OUTFITS["nomad"])
        self.body.show(False)
        beam = MeshBuilder()                     # the flashlight's faint beam through the night air
        beam.tube((0, 0, 0), (0, 0, TORCH_REACH), 0.05, 2.4, (1.0, 0.93, 0.75), 14)
        for index, vertex in enumerate(beam.vertices):      # a faint haze that fades in, then into the dark
            near = smooth_step(vertex[2] / 3.0)              # invisible right at the gun, so it never fills the view
            beam.cols[index] = color.rgba(1.0, 0.9, 0.72, 0.035 * near * max(0.0, 1 - vertex[2] / TORCH_REACH) ** 2)
        self.beam = additive(glowing(beam.node(self.fx_root), fog=True))
        self.beam.setTwoSided(True)
        set_visible(self.beam, False)
        self.torch_enabled = True                # L switches the weapon flashlight off (and back on)
        self.torch_level = 0.0                   # 0 off ... 1 fully on (it fades in and out)
        self.torch_shown = False
        scene.setShaderInput("flash_pos", Vec3(0, 0, 0))
        scene.setShaderInput("flash_dir", Vec3(0, 0, 1))
        scene.setShaderInput("flash_power", 0.0)
        scene.setShaderInput("glow_dir", Vec3(0, 1, 0))
        scene.setShaderInput("glow_color", Vec4(0, 0, 0, 0))
        scene.setShaderInput("shine", 0.0)       # matte unless something says otherwise (metal, shells)
        for model in self.view.gun_models.values():               # polished gun metal glints in the sun
            for node in model.values():
                node.setShaderInput("shine", 0.55)
        for node in self.view.blades.values():
            node.setShaderInput("shine", 0.8)
        for kind, pool in self.horde.pools.items():               # shells and carapaces glint too
            for enemy in pool:
                enemy.setShaderInput("shine", ENEMY_SHINE.get(kind, 0.0))
        self.hud = Hud(self.textures)
        ghost = MeshBuilder()
        ghost.box((0, 0, 0), (BLOCK * 1.02, BLOCK * 1.02, BLOCK * 1.02), (1, 1, 1))
        self.ghost = alpha_blend(glowing(ghost.node(self.fx_root), fog=True))
        self.ghost.setDepthWrite(False)
        set_visible(self.ghost, False)
        self.drops = []
        self.darts = []
        self.waypoints = []                 # your compass markers - kept until you die (a new map clears them)
        self.bikes = []                     # motorcycles left by dead bandits (one may be under you)
        self.gangs = []                     # motorcycle gangs: {"riders", "bikes", "clock"} - they leave after a minute
        self.outlaw_day = 0                 # the last day a band of mounted outlaws rode in (badlands, one a day)
        self.outlaw_hour = 0.5              # the time of day the next band comes (picked in reset_run)
        self.fabrics = 0                    # the currency the traders take (not in the hotbar)
        self.gang_day = 0                   # the last day a gang rode in (one a day)
        self.gang_hour = 0.5                # the time of day the next gang comes (picked in reset_run)
        self.riding = None                  # the motorcycle you are riding
        self.bike_hint = 0.0
        self.engine_clock = 0.0
        self.stuck = []                     # arrows stuck in the sand and walls: [node, seconds left]
        self.land_dip = 0.0                 # how far the view dips after a hard landing
        self.step_count = 0                 # footsteps taken (one sound per step)
        self.alert_cool = 0.0               # keeps a whole gang from shouting at once
        self.heart_clock = 0.0
        self.fire_clock = 0.0
        self.boss_heard = None              # the boss whose horn already sounded
        self.mouse_locked = False
        self.mouse_skip = 0
        self.last_pointer = (0, 0)
        self.env_clock = 0.0
        self.stream_clock = 0.0
        self.fov = 78.0
        # time of day: 0 = midnight, 0.25 = sunrise, 0.5 = noon, 0.75 = sunset
        self.day_time = 0.3
        self.day = 1
        self.sun_pos = Vec3(0, 1, 0)
        self.daylight = 1.0
        self.indoor_dark = 0.0
        # the run
        self.water = 100.0
        self.health = 100.0
        self.sunburn = 0.0
        self.burn_warned = False
        self.death_cause = "Lost in the desert"
        self.caves_seen = set()
        self.twisters = [Twister(self.fx_root, False), Twister(self.fx_root, True)]
        self.twister_clock = 60.0
        self.worm_clock = WORM_FIRST
        self.burning = 0.0
        self.push = Vec3(0, 0, 0)           # sideways shove (tornado winds), fades away
        self.carrier = None                 # the giant vulture while it holds you
        self.fall_cause = None
        self.roc_night = -1
        self.bed_count = 0
        self.sleep_fade = 0.0
        self.cactus_cool = 0.0
        self.regen = 0.0
        self.elapsed = 0.0
        self.kills = 0
        self.vy = 0.0
        self.grounded = True
        self.sprinting = False
        self.crouch = 0.0                   # 0 standing .. 1 crouched (hold Ctrl): slower, quieter, harder to spot
        self.mirage = mirage_model(self.fx_root)     # a false oasis shimmering far off when you're parched or burnt
        self.mirage_on = False
        self.mirage_alpha = 0.0
        self.mirage_clock = 20.0
        self.giving_up = 0.0                # seconds left of sinking into the sand (DIE on the Esc menu)
        self.has_flare = False              # the rescue flare you find on day FLARE_DAY (G fires it)
        self.flare_given = False
        self.rescue = None                  # the rescue under way: flare, helicopter and where it's at
        self.pets = []                      # the animals you've fed: they follow you (wild ones live in World.pets)
        self.pet_clock = 2.0
        self.partner_pets = []              # co-op: your partner's tamed animals, drawn where they really are
        self.sheltered = False
        self.roofed = False
        self.indoors = False
        self.at_home = False                # safe from storms, tornadoes, fire and sandworms (see home_check)
        self.safe = False                   # in your built home, a bar or the market: no bullet or blow hurts
        self.home_clock = 0.0
        self.hurt_flash = 0.0
        self.hit_time = 0.0
        self.invulnerable = 0.0
        self.drink_cool = 0.0
        self.refill_clock = 0.0
        # inventory
        self.slot = 2
        self.block_stock = dict(START_BLOCKS)     # building blocks of each type
        self.block_kind = "sandstone"             # the type you are building with
        self.build = "block"                      # what the blocks slot places: "block", "door" or "bed"
        self.inventory_open = False
        self.flask = 0
        self.bottles = 0
        self.door_count = 0
        self.blade = "knife"                      # chosen on the title screen
        self.ammo = {"pistol": [0, 0], "rifle": [0, 0]}
        self.cooldown = 0.0
        self.reloading = 0.0
        self.reload_weapon = None
        self.aiming = False
        self.zoom = 0.0
        self.boost = 0.0                          # seconds of adrenaline left
        self.rock_hold = 0.0                      # rock music keeps going this long after the action stops
        self.reset_run()
        self.picks = {"pistol": "revolver", "rifle": "rifle", "blade": "knife", "outfit": "nomad"}   # start menu
        for (slot, kind), button in self.hud.loadout_buttons.items():
            button.on_click = (lambda s=slot, k=kind: self.pick(s, k))
        self.hud.begin_button.on_click = self.set_out
        self.hud.rise_button.on_click = self.new_map
        self.hud.again_button.on_click = self.new_map
        self.menu_mode = "single"                # what SET OUT does on the gear page: single, host or join
        for key, button in self.hud.menu_buttons.items():
            button.on_click = (lambda k=key: self.menu_pick(k))
        for (key, step), button in self.hud.setting_buttons.items():
            button.on_click = (lambda k=key, s=step: self.change_setting(k, s))
        for button in [self.hud.gear_back] + list(self.hud.setting_backs.values()):
            button.on_click = self.menu_back
        for key, button in self.hud.pause_buttons.items():
            button.on_click = (lambda k=key: self.pause_pick(k))
        load_settings()
        self.apply_settings(start=True)
        self.hud.lobby_join.on_click = self.try_join
        self.hud.lobby_cancel.on_click = self.cancel_lobby
        self.hud.mark_loadout(self.picks)
        self.hud.show("title")
        self.title_scene()

    def title_scene(self):
        """Behind the start menu: the desert at golden hour, seen from a little way up, slowly turning."""
        self.day_time = 0.715
        self.apply_environment(0.0)
        set_visible(self.view, False)
        self.body.show(False)
        self.head.y, self.head.rotation_x = 5.5, 6.0

    # ---- day, night and weather ------------------------------------------------------
    def sky_state(self):
        """Sun direction, daylight (0 night - 1 day) and dusk glow from the time of day."""
        theta = 2 * math.pi * (self.day_time - 0.25)
        sun = Vec3(math.cos(theta) * 0.94, math.sin(theta), -0.35).normalized()     # rises in the east
        daylight = smooth_step((sun.y + 0.2) / 0.38)
        dusk = clamp(1 - abs(sun.y - 0.03) / 0.28, 0.0, 1.0)
        return sun, daylight, dusk

    def apply_environment(self, storm):
        """Light, fog and sky for the current time of day and sandstorm."""
        sun, daylight, dusk = self.sky_state()
        night = 1 - daylight
        self.sun_pos, self.daylight = sun, daylight
        sun_strength = smooth_step((sun.y + 0.04) / 0.14)
        moon_strength = smooth_step((-sun.y - 0.04) / 0.14)
        if sun.y >= 0:
            light_dir = -sun
            light = tuple(v * sun_strength for v in mix((1.05, 0.93, 0.78), (1.0, 0.55, 0.32), dusk))
        else:
            light_dir = sun                         # moonlight comes from the opposite side
            light = tuple(v * moon_strength for v in (0.27, 0.32, 0.48))
        light = tuple(v * (1 - 0.5 * storm) for v in light)
        ambient = mix(mix((0.60, 0.55, 0.52), (0.58, 0.45, 0.42), dusk), (0.25, 0.27, 0.40), night)
        ambient = mix(ambient, tuple(v * (0.35 + 0.65 * daylight) for v in (0.62, 0.50, 0.42)), storm)
        haze = BADLANDS_HAZE if self.world.biome == "badlands" else HAZE        # red dust in the badlands
        fog = mix(mix(haze, (0.98, 0.62, 0.42), dusk), (0.09, 0.11, 0.20), night)
        fog = mix(fog, mix(STORM_HAZE, (0.13, 0.10, 0.08), night), storm)
        fog_end = FOG_END + (150.0 - FOG_END) * night
        scene.setShaderInput("sun_dir", light_dir)
        scene.setShaderInput("sun_color", Vec4(*light, 1))
        scene.setShaderInput("ambient", Vec4(*ambient, 1))
        scene.setShaderInput("fog_color", Vec4(*fog, 1))
        scene.setShaderInput("fog_start", 30.0 * (1 - storm) + 4.0 * storm)
        scene.setShaderInput("fog_end", fog_end * (1 - storm) + 46.0 * storm)
        scene.setShaderInput("lit", 1.0)
        scene.setShaderInput("no_fog", 0.0)
        window.color = rgb(fog)
        # the sky: deep blue overhead, the fog colour on the horizon, and at sunrise / sunset a golden-orange
        # glow around the sun with a rosy band on the opposite side
        storm_sky = tuple(v * (0.3 + 0.7 * daylight) for v in (0.74, 0.56, 0.40))
        zenith = mix(mix(ZENITH, (0.24, 0.30, 0.58), dusk), (0.02, 0.04, 0.11), night)
        glow = mix((1.0, 0.93, 0.78), (1.0, 0.48, 0.18), dusk)
        glow = tuple(v * (1 - 0.85 * night * (1 - dusk)) for v in glow)
        sky = self.sky
        sky.setShaderInput("sky_sun", sun)
        sky.setShaderInput("sky_zenith", Vec3(*mix(zenith, storm_sky, storm)))
        sky.setShaderInput("sky_horizon", Vec3(*fog))
        sky.setShaderInput("sky_glow", Vec3(*mix(glow, storm_sky, storm)))
        sky.setShaderInput("sky_belt", Vec3(*mix((0.93, 0.58, 0.64), storm_sky, storm)))
        sky.setShaderInput("sky_ground", Vec3(*(v * 0.85 for v in fog)))
        sky.setShaderInput("sky_dusk", dusk * (1 - storm))
        sky.setShaderInput("sky_sun_up", max(0.0, sun.y))
        scene.setShaderInput("glow_dir", sun)          # distant sand fades into that glow too
        scene.setShaderInput("glow_color", Vec4(*glow, 0.85 * dusk * (1 - storm)))
        self.sun.color = color.rgba(1, 0.95 - 0.42 * dusk, 0.88 - 0.62 * dusk, sun_strength * (1 - 0.85 * storm))
        self.sun_halo.color = color.rgba(1, 0.72 - 0.25 * dusk, 0.42 - 0.12 * dusk,
                                         0.4 * sun_strength * (1 - storm) * (0.45 + 1.1 * dusk))
        self.moon.color = color.rgba(1, 1, 1, moon_strength * (1 - 0.8 * storm))
        self.stars.color = color.rgba(1, 1, 1, night * (1 - storm))
        self.hud.storm_tint.color = color.rgba(0.75, 0.5, 0.3, 0.28 * storm * (0.3 + 0.7 * daylight))

    def clock_of_day(self):
        minutes = int(self.day_time * 24 * 60)
        return "%02d:%02d" % (minutes // 60, minutes % 60)

    # ---- collision with everything solid ----------------------------------------------
    def blocked(self, x, z, feet, radius, height):
        """Would a body here overlap a ruin step, a built block or a structure wall?"""
        return (self.world.blocked_by_platform(x, z, feet) or self.blocks.body_blocked(x, z, feet, radius, height)
                or self.world.solid_blocks_body(x, z, feet, radius, height))

    def floor_at(self, x, z, feet, radius):
        return max(self.world.ground(x, z, feet), self.blocks.ground_under(x, z, feet, radius),
                   self.world.solid_ground(x, z, feet, radius))

    def solid_point(self, x, y, z):
        return self.blocks.solid(x, y, z) or self.world.solid_at(x, y, z)

    # ---- run state ------------------------------------------------------------
    def reset_run(self):
        self.water, self.health, self.regen = 100.0, 100.0, 0.0
        self.sunburn, self.burn_warned, self.indoor_dark = 0.0, False, 0.0
        self.crouch, self.mirage_on, self.mirage_alpha, self.mirage_clock = 0.0, False, 0.0, 20.0
        self.giving_up = 0.0
        self.has_flare = self.flare_given = False
        self.end_rescue()
        set_visible(self.mirage, False)
        camera.rotation_z = 0
        self.day_time, self.day = 0.3, 1
        for dart in self.darts:
            dart[0].removeNode()
        self.darts = []
        for bike in self.bikes:
            bike.remove()
        self.bikes, self.riding, self.bike_hint = [], None, 0.0
        self.gangs = []
        self.outlaw_day, self.outlaw_hour, self.fabrics = 0, random.uniform(*GANG_HOURS), 0
        self.buddy_time, self.buddy.enabled, self.shade_time = 0.0, False, 0.0
        self.main_bike = None
        self.mods = set()
        self.view.fit_mods(self.mods)
        self.gang_day, self.gang_hour = 0, random.uniform(*GANG_HOURS)     # today's gang hasn't come yet
        for node, _ in self.stuck:
            node.removeNode()
        self.stuck, self.boss_heard = [], None
        for anim in list(self.head.animations):            # undo the death fall
            anim.kill()
        self.head.animations.clear()
        self.head.rotation_z, self.head.y = 0, 1.75
        for trap in self.world.traps:
            trap.fired, trap.volleys = False, 0
            trap.plate.setY(0)
        for camp in self.world.camps:
            camp.spawned = False
            camp.boss_enemy, camp.boss_dead = None, False
        self.caves_seen = set()
        for twister in self.twisters:
            twister.stop()
        self.twister_clock, self.burning, self.push = 60.0, 0.0, Vec3(0, 0, 0)
        self.worm_clock = WORM_FIRST
        self.at_home, self.home_clock = False, 0.0
        self.carrier, self.fall_cause, self.roc_night = None, None, -1
        self.bed_count, self.sleep_fade = 0, 0.0
        self.elapsed, self.kills = 0.0, 0
        self.vy, self.grounded = 0.0, True
        self.hurt_flash = self.hit_time = self.invulnerable = 0.0
        self.drink_cool = self.refill_clock = 0.0
        self.block_stock, self.block_kind, self.build = dict(START_BLOCKS), "sandstone", "block"
        self.flask, self.bottles, self.door_count = FLASK_MAX, 2, 2
        self.close_inventory()
        self.ammo = {"pistol": [WEAPONS["pistol"]["mag"], 24], "rifle": [WEAPONS["rifle"]["mag"], 10]}
        self.cooldown = self.reloading = 0.0
        self.reload_weapon = None
        self.aiming, self.zoom = False, 0.0
        if self.boost > 0:
            self.end_boost()
        self.set_fov(78.0)
        self.storm.reset()
        self.horde.reset()
        self.blocks.clear()
        self.particles.clear()
        for drop in self.drops:
            drop.node.removeNode()
        self.drops = []
        for chest in self.world.chests:
            chest.opened = False
            chest.lid.setP(0)
            set_visible(chest.halo, True)
        for balloon in self.world.balloon_list:
            balloon.reset(self.world.terrain_height(*balloon.anchor))
        self.world.looted = set()
        for chunk in self.world.chunks.values():
            for pickup in chunk.pickups:
                pickup.taken = False
                set_visible(pickup.node, True)
        x, z = -6.0, -12.0
        self.world.stream(x, z, 24)          # the nearest ground now; the rest streams in over the next seconds
        self.player.position = (x, self.world.ground(x, z), z)
        self.player.rotation_y = 20
        self.head.rotation_x = -4
        self.select_slot(2)
        self.apply_environment(0.0)
        self.hud.say("Survive. Find shade, water and shelter - the nights are dangerous.", 6)

    def new_map(self, seed=None):
        """After a death: throw the old desert (and badlands) away, raise a brand new desert and go back to
        the start menu. (A co-op guest raises the host's desert: the same seed builds the same land.)"""
        for land in (self.desert, self.badlands):
            if land is None:
                continue
            for chunk in land.chunks.values():
                chunk.static.removeNode()
                chunk.fx.removeNode()
            if land is not self.world:          # the waypoints of the land you're not in
                for wp in land.waypoints:
                    wp.remove()
            for animal in land.mounts + land.pets:
                animal.remove()
        for pet in self.pets:
            pet.remove()
        self.pets = []
        for wp in self.waypoints:              # they pointed at places in the old desert
            wp.remove()
        self.waypoints = []
        if self.blocks is not self.home_blocks:              # died in the badlands: drop its buildings
            self.blocks.root.removeNode()
            self.blocks = self.home_blocks
            set_visible(self.blocks.root, True)
        self.badlands = None
        self.horde.reset()                     # nobody may keep a reference into the old world's camps
        for crowd in self.crowds.values():
            self.send_home(crowd)
        self.crowds = {}
        self.close_shop()
        for trader in self.traders.values():
            trader.enabled = False
        self.traders = {}
        self.send_patrons_home()
        self.world = self.desert = World(self.textures, self.static_root, self.fx_root, seed)
        self.music.set_land("desert")
        self.pending_builds = []
        self.world.blocks = self.blocks
        self.place_camels(self.world)
        self.apply_environment(0.0)
        self.reset_run()
        self.state = "title"
        self.hud.mark_loadout(self.picks)
        self.hud.show("title")
        self.title_scene()

    def place_camels(self, land):
        """Camels roam the desert from random spots (one starts near the wreck) - they live there and stay there."""
        spots = [(-16.0, -2.0)]                  # in the open clearing, clear of the wreck
        span = LIMIT - 60
        for _ in range(400):
            if len(spots) > CAMELS:
                break
            x, z = random.uniform(-span, span), random.uniform(-span, span)
            if land.free(x, z, 45) and all(math.hypot(x - ox, z - oz) > 24 for ox, oz in land.oases):
                spots.append((x, z))
        for x, z in spots:
            camel = AnimalMount(self.fx_root, x, land.low_ground(x, z, 1.0), z, random.uniform(0, 360), "camel")
            land.mounts.append(camel)

    def place_camp_horses(self, land):
        """Two saddled horses wait at every camp's hitching rail - walk up and press F to ride one."""
        for ex, ez, turns in land.encampments:
            s = Placer(land, None, ex, ez, land.terrain_height(ex, ez), turns)
            for k in range(2):
                x, _, z = s.point(15.0 + k * 3.0, 0, 6.6)
                fx, _, fz = s.point(15.0 + k * 3.0, 0, 5.6)          # heads towards the rail
                heading = math.degrees(math.atan2(fx - x, fz - z))
                land.mounts.append(AnimalMount(self.fx_root, x, land.low_ground(x, z, 1.0), z, heading, "horse"))

    def camel_life(self, dt):
        """Camels nearby amble about: they stand a while, then plod off somewhere, until you climb on."""
        if self.world is not self.desert:
            return
        p = self.player
        for camel in self.world.mounts:
            if camel is self.riding or camel.kind != "camel" or math.hypot(camel.x - p.x, camel.z - p.z) > 160:
                continue
            camel.wander_clock -= dt
            if camel.wander_clock <= 0:
                camel.walking = random.random() < 0.55
                camel.wander_clock = random.uniform(4, 10) if camel.walking else random.uniform(3, 8)
                if camel.walking:
                    camel.heading += random.uniform(-70, 70)
            if not camel.walking:
                camel.speed = max(0.0, camel.speed - dt * 2)
                if camel.speed <= 0:
                    camel.animate(dt)
                    continue
            else:
                camel.speed = min(1.4, camel.speed + dt)
            ahead = math.radians(camel.heading)
            nx = camel.x + math.sin(ahead) * camel.speed * dt
            nz = camel.z + math.cos(ahead) * camel.speed * dt
            here, ny = self.world.ground(camel.x, camel.z), self.world.ground(nx, nz)
            if (abs(nx) > LIMIT - 20 or abs(nz) > LIMIT - 20 or abs(ny - here) > 0.5
                    or self.blocked(nx, nz, here, 0.8, 2.2)
                    or any(math.hypot(nx - ox, nz - oz) < 20 for ox, oz in self.world.oases)):
                camel.heading += random.choice((-1, 1)) * random.uniform(90, 160)    # turn away and try again
                camel.speed = 0.0
                continue
            camel.x, camel.y, camel.z = nx, ny, nz
            camel.animate(dt)
            camel.place()

    # ---- friendly animals ----------------------------------------------------------
    def pet_life(self, dt):
        """Wild rabbits and snakes in the desert, roadrunners, coyotes and bison in the badlands: a few turn up
        around you and wander about. The ones you've fed follow you everywhere, even into the other land."""
        land, p = self.world, self.player
        self.pet_clock -= dt
        if self.pet_clock <= 0:
            self.pet_clock = 2.5
            for pet in list(land.pets):                # wild ones left far behind wander off for good
                if math.hypot(pet.x - p.x, pet.z - p.z) > 220:
                    pet.remove()
                    land.pets.remove(pet)
            kinds = [k for k, info in PETS.items() if info["land"] == land.biome]
            if kinds and len(land.pets) < PET_WILD and random.random() < 0.6:
                a, d = random.uniform(0, 2 * math.pi), random.uniform(40, 85)
                x = clamp(p.x + math.sin(a) * d, -LIMIT + 25, LIMIT - 25)
                z = clamp(p.z + math.cos(a) * d, -LIMIT + 25, LIMIT - 25)
                y = land.ground(x, z)
                if not self.blocked(x, z, y, 0.6, 1.5) and not self.in_pool(x, z):
                    land.pets.append(Pet(self.fx_root, random.choice(kinds), x, y, z))
        for pet in land.pets:
            if math.hypot(pet.x - p.x, pet.z - p.z) < 170:
                self.wander_pet(pet, dt)
        for pet in self.pets:
            self.follow_pet(pet, dt)

    def wander_pet(self, pet, dt):
        """A wild animal ambles about: a while standing, a while trotting off somewhere."""
        pet.wander_clock -= dt
        if pet.wander_clock <= 0:
            pet.walking = random.random() < 0.6
            pet.wander_clock = random.uniform(2, 6) if pet.walking else random.uniform(2, 5)
            if pet.walking:
                pet.heading += random.uniform(-90, 90)
        want = pet.speed * 0.45 if pet.walking else 0.0
        pet.pace += clamp(want - pet.pace, -dt * 6, dt * 4)
        if pet.pace > 0.05 and not self.step_pet(pet, dt):
            pet.heading += random.choice((-1, 1)) * random.uniform(90, 160)     # turn away and try again
            pet.pace = 0.0
        pet.animate(dt)
        pet.place()

    def follow_pet(self, pet, dt):
        """A tamed animal keeps close at your heels; left far behind (or in the other land) it catches up."""
        p = self.player
        dist = math.hypot(pet.x - p.x, pet.z - p.z)
        if dist > 60:                                  # it finds you again, a little way behind you
            back = math.radians(p.rotation_y + 180 + random.uniform(-40, 40))
            pet.x = clamp(p.x + math.sin(back) * 6, -LIMIT, LIMIT)
            pet.z = clamp(p.z + math.cos(back) * 6, -LIMIT, LIMIT)
            pet.y = self.world.ground(pet.x, pet.z, p.y + 1)
            dist = 6.0
        if dist > pet.gap:
            pet.heading = math.degrees(math.atan2(p.x - pet.x, p.z - pet.z))
            top = pet.speed if dist < 8 else max(pet.speed, 12.5)       # it runs to keep up when you get ahead
            want = min(top, (dist - pet.gap) * 4)                      # ...and slows as it reaches you
        else:
            want = 0.0
        pet.pace += clamp(want - pet.pace, -dt * 40, dt * 8)
        if pet.pace > 0.05 and not self.step_pet(pet, dt):
            for turn in (50, -50, 100, -100):          # round the wall or rock
                pet.heading += turn
                if self.step_pet(pet, dt):
                    break
                pet.heading -= turn
        pet.animate(dt)
        pet.place()

    def step_pet(self, pet, dt):
        """Move one step along its heading. False (and no move) when a wall, a cliff or the edge is in the way."""
        ahead = math.radians(pet.heading)
        nx, nz = pet.x + math.sin(ahead) * pet.pace * dt, pet.z + math.cos(ahead) * pet.pace * dt
        ny = self.world.ground(nx, nz, pet.y + 1)
        if (abs(nx) > LIMIT - 5 or abs(nz) > LIMIT - 5 or ny - pet.y > 1.0
                or (not pet.tame and (pet.y - ny > 1.5 or self.in_pool(nx, nz)))
                or self.blocked(nx, nz, pet.y, 0.3, 1.0)):
            return False
        pet.x, pet.z = nx, nz
        pet.y += (ny - pet.y) * min(1.0, dt * 12)
        return True

    def in_pool(self, x, z):
        return any(math.hypot(x - ox, z - oz) < 12.5 for ox, oz in self.world.oases)

    def feed_pet(self):
        """Right click with a healing bottle: feed it to the nearest friendly animal - and it's yours."""
        p = self.player
        wild = [pet for pet in self.world.pets if math.hypot(pet.x - p.x, pet.z - p.z) < PET_FEED_REACH + pet.gap]
        tame = [pet for pet in self.pets if math.hypot(pet.x - p.x, pet.z - p.z) < PET_FEED_REACH + pet.gap]
        if not wild:
            if tame:
                pet = tame[0]
                pet.happy = 2.0
                self.hud.say("Your %s nuzzles you happily." % pet.name, 1.8)
            else:
                self.hud.say("Right click feeds a healing bottle to a friendly animal close by - it'll follow you.",
                             2.5)
            return
        if self.bottles <= 0:
            self.hud.say("You have no healing bottle to feed it.", 2)
            return
        if len(self.pets) >= PET_MAX:
            self.hud.say("You already have %d animals following you." % PET_MAX, 2)
            return
        pet = min(wild, key=lambda a: math.hypot(a.x - p.x, a.z - p.z))
        self.bottles -= 1
        self.world.pets.remove(pet)
        pet.tame, pet.happy, pet.walking = True, 3.0, False
        self.pets.append(pet)
        self.sfx.play("gulp", 0.6)
        self.particles.smoke(Vec3(pet.x, pet.y + 0.8 + pet.gap * 0.2, pet.z), 10, (1.0, 0.55, 0.7), 0.3, 1.3, 1.3)
        self.hud.say("The %s drinks it up - it's your friend now and will follow you!" % pet.name, 3)

    def bar_life(self, dt):
        """Near a bar: motorcycles parked out front (yours to take) and a trader behind the counter."""
        p = self.player
        self.trade_hint = max(0.0, self.trade_hint - dt)
        for index, (bx, bz, turns) in enumerate(self.world.bars):
            d = math.hypot(p.x - bx, p.z - bz)
            place = Placer(self.world, None, bx, bz, self.world.terrain_height(bx, bz), turns)
            if d < 120 and index not in self.world.bar_bikes:
                self.world.bar_bikes.add(index)
                front = place.point(0, 0, -20)
                heading = math.degrees(math.atan2(front[0] - bx, front[2] - bz)) + 90
                for lx, lz in World.BAR_PARKING:
                    x, _, z = place.point(lx, 0, lz)
                    kind = "bike" if random.random() < 0.7 else random.choice(FAST_BIKES)
                    self.bikes.append(Motorcycle(self.fx_root, x, self.world.ground(x, z), z,
                                                 heading + random.uniform(-15, 15), kind))
            bx_, base, bz_ = place.point(World.BAR_TRADER[0], 0, World.BAR_TRADER[1])
            front = place.point(0, 0, -20)
            role = random.Random(self.world.seed * 31 + index).choice(ROLE_NAMES)   # a random trade
            self.tend_trader(index, role, bx_, base, bz_, math.degrees(math.atan2(front[0] - bx_, front[2] - bz_)),
                             d, dt)
            spots = []
            for lx, lz, facing in self.PATRON_SPOTS:
                x, y, z = place.point(lx, 0, lz)
                fx, _, fz = place.point(lx, 0, lz + facing)
                spots.append((x, y, z, math.degrees(math.atan2(fx - x, fz - z))))
            self.crowd_life(index, spots, (2, 4), d, dt, BAR_LINES)

    def market_life(self, dt):
        """The underground market: traders at every other stall and shoppers browsing the rest."""
        w = self.world
        if w.market is None or not w.market_traders:
            self.sfx.loop("murmur", 0)
            return
        p = self.player
        mx, mz, _ = w.market
        d = math.hypot(p.x - mx, p.z - mz)
        floor = w.raw_height(mx, mz) - MARKET_DEPTH
        for k, (x, z, heading) in enumerate(w.market_traders):
            self.tend_trader(("market", k), self.market_roles(w)[k], x, floor, z, heading, d, dt)
        spots = [(x, floor, z, heading) for x, z, heading in w.market_shoppers + w.market_rest]
        self.crowd_life("market", spots, (8, 11), d, dt, MARKET_LINES)
        inside = (abs(p.x - mx) < MARKET_HALF + 1 and abs(p.z - mz) < MARKET_HALF + 1
                  and p.y < floor + MARKET_DEPTH - 0.5)
        # the hum of the crowd: full down in the hall, faint up by the stairwell
        self.sfx.loop("murmur", 0.5 if inside else max(0.0, 0.22 * (1 - d / 45)))
        self.stroll(self.patrons.get("market") or [], dt, floor)
        if d < 50:
            self.market_fx_clock -= dt
            if self.market_fx_clock <= 0:
                self.market_fx_clock = 0.06
                fx, fy, fz = w.market_fountain           # water spilling from the top bowl into the pool
                a = random.uniform(0, 2 * math.pi)
                self.particles.smoke(Vec3(fx + math.cos(a) * 0.9, fy, fz + math.sin(a) * 0.9), 1,
                                     (0.70, 0.86, 1.0), 0.09, -2.6, 0.55)
                if w.market_smoke is not None and random.random() < 0.4:     # steam off the stew pot
                    sx, sy, sz = w.market_smoke
                    self.particles.smoke(Vec3(sx, sy, sz), 1, (0.80, 0.78, 0.76), 0.3, 0.7, 2.4)
        if inside:
            self.market_chatter(dt)
            self.coin_clock -= dt
            if self.coin_clock <= 0:                     # somewhere a sale is made
                self.coin_clock = random.uniform(5, 12)
                self.sfx.play("coins", random.uniform(0.12, 0.3))
        self.update_bubbles(dt)

    @staticmethod
    def market_roles(w):
        """A random trade for every market stall (the same each visit). The stall with the stew pot always has the
        cook, and an armorer and a bike tuner always have stalls somewhere."""
        stalls = len(w.market_traders)
        if stalls < 4:                                      # (the hall isn't built yet)
            return []
        rnd = random.Random(w.seed * 37 + 5)
        must = ("cook", "armorer", "bike_tuner")
        others = rnd.sample([r for r in ROLE_NAMES if r not in must], stalls - len(must))
        roles = [""] * stalls
        roles[3] = "cook"
        for role, spot in zip(must[1:], rnd.sample([k for k in range(stalls) if k != 3], 2)):
            roles[spot] = role
        for k in range(stalls):
            if not roles[k]:
                roles[k] = others.pop()
        return roles

    def stroll(self, crowd, dt, floor):
        """Market shoppers browse a stall for a while, then wander to another (or to the fountain to chat),
        stepping round the pillars, the fountain and the cooking fire."""
        w, p = self.world, self.player
        goals = w.market_shoppers + w.market_rest
        for patron in crowd:
            state = self.strolls.get(patron)
            if state is None:            # [goal x, goal z, heading there, seconds to linger, walking]
                state = self.strolls[patron] = [patron.x, patron.z, patron.rotation_y, random.uniform(1, 9), False]
            patron.t += dt
            if math.hypot(p.x - patron.x, p.z - patron.z) < 2.4:     # stops to talk to you
                patron.animate_body(0)
                continue
            if state[4]:
                dx, dz = state[0] - patron.x, state[1] - patron.z
                dist = math.hypot(dx, dz)
                if dist < 0.15:
                    state[3], state[4] = random.uniform(5, 15), False
                    patron.rotation_y = state[2]
                    patron.animate_body(0)
                    continue
                step = min(dist, 1.25 * dt)
                patron.x += dx / dist * step
                patron.z += dz / dist * step
                patron.y = self.floor_at(patron.x, patron.z, floor + 1.0, 0.3)
                patron.rotation_y = math.degrees(math.atan2(dx, dz))
                patron.animate_body(6)
                continue
            if patron not in self.speakers:
                patron.animate_body(0)
            state[3] -= dt
            if state[3] > 0:
                continue
            state[3] = random.uniform(2, 4)              # nowhere free to go: look again in a moment
            taken = [(s[0], s[1]) for s in self.strolls.values()]
            for gx, gz, heading in random.sample(goals, len(goals)):
                if any(math.hypot(gx - tx, gz - tz) < 1.0 for tx, tz in taken):
                    continue
                if self.path_clear(patron.x, patron.z, gx, gz, w.market_blocks):
                    state[:] = [gx, gz, heading, 0.0, True]
                    break

    @staticmethod
    def path_clear(x0, z0, x1, z1, blocks):
        sx, sz = x1 - x0, z1 - z0
        length = sx * sx + sz * sz or 1e-6
        for bx, bz, r in blocks:
            t = clamp(((bx - x0) * sx + (bz - z0) * sz) / length, 0.0, 1.0)
            if math.hypot(x0 + sx * t - bx, z0 + sz * t - bz) < r + 0.4:
                return False
        return True

    def market_chatter(self, dt):
        """Every few seconds someone nearby says something: traders cry their wares, shoppers gossip."""
        self.chatter_clock -= dt
        if self.chatter_clock > 0:
            return
        self.chatter_clock = random.uniform(1.6, 3.2)
        p = self.player
        traders = [t for key, t in self.traders.items() if isinstance(key, tuple) and key[0] == "market"]
        people = ([(t, TRADER_ROLES[t.role]["lines"] + HAWKER_LINES[:1]) for t in traders]
                  + [(c, SHOPPER_CHAT) for c in self.patrons.get("market", [])])
        people = [(who, lines) for who, lines in people
                  if who not in self.speakers and math.hypot(who.x - p.x, who.z - p.z) < 22]
        free = [b for b in self.bubbles if not b[0].enabled]
        if not people or not free:
            return
        who, lines = random.choice(people)
        bubble = free[0]
        set_text(bubble[0], random.choice(lines))
        bubble[0].enabled = True
        bubble[1], bubble[2] = who, 3.6
        self.speakers.add(who)

    def update_bubbles(self, dt):
        """Speech bubbles float over the speaker's head, then fade away."""
        for bubble in self.bubbles:
            text, who, life = bubble
            if not text.enabled:
                continue
            life -= dt
            bubble[2] = life
            if life <= 0 or not who.enabled:
                text.enabled = False
                self.speakers.discard(who)
                continue
            text.position = (who.x, who.y + 2.45 * who.size, who.z)
            text.alpha = min(1.0, life / 0.5)
            if who.kind == "trader":                    # a trader waves an arm as he calls out
                for shoulder, side in who.arms:
                    if side == 1:
                        shoulder.setHpr(-20, 125 + 25 * math.sin(who.t * 7), 0)

    def clear_bubbles(self):
        for bubble in self.bubbles:
            bubble[0].enabled = False
        self.speakers.clear()

    # ---- co-op: two players, one desert ------------------------------------------------
    # The host runs the game as usual - creatures, storms, time of day - and hunts whichever of you is closer.
    # The guest builds the same desert from the host's seed, shows the host's creatures where the host says they
    # are, and sends its hits to the host. Each of you keeps your own health, gear, chests and pickups.
    # ---- main menu and settings -------------------------------------------------------
    def menu_pick(self, key):
        """A main menu choice. Playing (alone, hosting or joining) first opens the gear journal."""
        self.sfx.play("click", 0.6)
        if key == "quit":
            save_settings()
            application.quit()
        elif key in ("settings", "sound"):
            self.hud.refresh_settings()
            self.hud.show_page(key)
        else:
            self.menu_mode = key
            set_text(self.hud.begin_label, {"single": "SET OUT", "host": "HOST GAME", "join": "JOIN GAME"}[key])
            self.hud.show_page("gear")

    def menu_back(self):
        self.sfx.play("click", 0.5)
        if self.state == "pause":                # a settings page opened from the Esc menu
            self.hud.show_page("pause")
            return
        self.cancel_lobby()
        self.hud.show_page("main")

    def set_out(self):
        """The gear journal's big button: set out alone, open a lobby, or type in a friend's code."""
        if self.state != "title" or self.hud.page != "gear":
            return
        if self.menu_mode == "host":
            self.host_lobby()
        elif self.menu_mode == "join":
            self.join_lobby()
        else:
            self.begin()

    def change_setting(self, key, step):
        row = next(r for rows in SETTING_ROWS.values() for r in rows if r[0] == key)
        if len(row) == 2:
            SETTINGS[key] = not SETTINGS[key]
        else:
            SETTINGS[key] = clamp(round(SETTINGS[key] + step * row[4], 2), row[2], row[3])
        self.sfx.play("click", 0.6)
        self.apply_settings()
        save_settings()
        self.hud.refresh_settings()

    def apply_settings(self, start=False):
        master = SETTINGS["master"] / 100
        self.sfx.effects = master * SETTINGS["effects"] / 100
        self.sfx.ambient = master * SETTINGS["ambience"] / 100
        self.music.volume = master * SETTINGS["music"] / 100
        camera.fov = self.fov * SETTINGS["fov"] / 78
        counter = getattr(window, "fps_counter", None)
        if counter is not None:                  # (our own read-out below shows the frame rate instead)
            counter.enabled = False
        self.hud.perf.enabled = SETTINGS["fps"]
        self.perf_clock = 0.5                    # (fill it in on the very next frame)
        if (not start or not SETTINGS["fullscreen"]) and bool(window.fullscreen) != SETTINGS["fullscreen"]:
            window.fullscreen = SETTINGS["fullscreen"]
            invoke(self._match_border, delay=0.15)

    def show_performance(self, real_dt):
        """The settings' read-out: frames per second, and how much of the computer's RAM the game is using."""
        self.perf_frames += 1
        self.perf_clock += real_dt                     # (the real time these frames took)
        if self.perf_clock < 0.5:
            return
        fps = self.perf_frames / self.perf_clock
        self.perf_clock, self.perf_frames = 0.0, 0
        text = "%d FPS" % round(fps)
        memory = memory_use()
        if memory is not None:
            used, total = memory
            text += "   |   RAM %.1f%%  (%d MB of %.1f GB)" % (100.0 * used / total, used / 2 ** 20, total / 2 ** 30)
        if text != self.hud.perf.text:
            set_text(self.hud.perf, text)
            self.hud.perf.create_background(padding=(0.03, 0.015), radius=0.005, color=color.rgba(0, 0, 0, 0.5))

    def host_lobby(self):
        """Wait for a partner two ways at once: through the online relay (from anywhere) and directly on this
        network (faster, if you share one). Whichever they come in by is used."""
        self.cancel_lobby()
        self.net_role, self.lobby_mode = "host", "host"
        self.lan, self.relay = Net(), Relay()
        self.relay.host()
        port = self.lan.host()
        self.lan_codes = "" if port is None else "\n".join(
            "same network:  %s   (%s)" % (lobby_code(ip, port), network_label(ip)) for ip in local_addresses()[:2])
        self.show_host_codes()

    def show_host_codes(self):
        relay = self.relay
        online = ("ONLINE CODE:  %s" % relay.code if relay.code else
                  "(no online code: %s)" % relay.error if relay.error else "getting an online code...")
        self.lobby_text("Give your partner this code - it works from anywhere:", online,
                        self.lan_codes + "\n\nWaiting for your partner to join...")
        self.shown_code = relay.code or relay.error

    def join_lobby(self):
        self.cancel_lobby()
        self.lobby_mode = "join"
        self.lobby_text("Type the lobby code your partner gave you:", "", "", typing=True)

    def try_join(self):
        try:
            how, where, which = read_code(self.hud.lobby_field.text)
        except ValueError as err:
            self.lobby_text("Type the lobby code your partner gave you:", "", "That code doesn't look right - %s."
                            % err, typing=True)
            return
        if self.net is not None:
            self.net.close()
        self.net, self.net_role = (Relay() if how == "online" else Net()), "guest"
        self.net.join(where, which)
        self.lobby_text("Connecting to your partner...", "", "", typing=True)

    def cancel_lobby(self):
        if self.state == "title":
            for link in (self.net, self.lan, self.relay):
                if link is not None:
                    link.close()
            self.net, self.net_role = None, None
        self.lan = self.relay = None
        self.lobby_mode = None
        self.hud.show_lobby(False)

    def lobby_text(self, top, codes, bottom="", typing=False):
        self.hud.show_lobby(True, typing)
        set_text(self.hud.lobby_info, top)
        set_text(self.hud.lobby_codes, codes)
        set_text(self.hud.lobby_status, bottom)

    def lobby_tick(self):
        """The lobby card is open: wait for the connection, then both of you set out."""
        if self.net_role == "host" and self.relay is not None:
            if (self.relay.code or self.relay.error) != self.shown_code:     # the online code just arrived
                self.show_host_codes()
            self.relay.poll()
            joined = self.relay if self.relay.alive else self.lan if self.lan.alive else None
            if joined is None:
                return
            for link in (self.lan, self.relay):                # whichever way they came in is the one we keep
                if link is not joined:
                    link.close()
            self.net, self.lan, self.relay = joined, None, None
        net = self.net
        if net is None:
            return
        if net.error and not net.alive:
            self.lobby_text("Couldn't connect: %s." % net.error, "",
                            "Check the code and that your partner is waiting in the lobby (HOST GAME).",
                            typing=True)
            net.error = None
            return
        if self.net_role == "host" and net.alive:
            net.send({"t": "welcome", "seed": self.desert.seed})
            self.hud.show_lobby(False)
            self.lobby_mode = None
            self.begin()
            self.hud.say("Your partner joined - survive together!", 4)
            return
        for message in net.poll():
            if message.get("t") == "welcome":
                self.hud.show_lobby(False)
                self.lobby_mode = None
                self.new_map(message["seed"])               # the host's desert, stone for stone
                p = self.player
                p.x += 3.0
                self.world.stream(p.x, p.z, 12)
                self.begin()
                self.hud.say("You joined your partner's desert - survive together!", 4)
                return

    def coop(self):
        return self.net is not None and self.net.alive and self.state == "play"

    def guest(self):
        return self.net_role == "guest" and self.coop()

    def net_send(self, message):
        if self.coop():
            self.net.send(message)

    def net_tick(self, dt):
        """Send our state a few times a second and act on everything your partner sent."""
        if self.net is None:
            return
        self.partner_invul = max(0.0, self.partner_invul - dt)
        self.net_clock -= dt
        if self.net_clock <= 0 and self.net.alive:
            self.net_clock = NET_RATE
            p = self.player
            me = {"t": "me", "x": round(p.x, 2), "y": round(p.y, 2), "z": round(p.z, 2),
                  "yaw": round(p.rotation_y, 1), "land": self.world.biome, "safe": self.safe,
                  "ride": self.riding.kind if self.riding is not None else "", "look": self.picks["outfit"],
                  "down": self.downed, "hold": self.held(), "crouch": round(self.crouch, 1),
                  "pets": [[pet.kind, round(pet.x, 2), round(pet.y, 2), round(pet.z, 2), round(pet.heading),
                            round(pet.pace, 1)] for pet in self.pets]}
            if self.net_role == "host":
                me["time"], me["day"] = round(self.day_time, 5), self.day
                me["storm"] = self.storm.phase
                q = self.partner                          # only the creatures your partner could see (smaller
                qx, qz = (q["x"], q["z"]) if q is not None else (p.x, p.z)     # messages, so they arrive faster)
                foes = []
                for e in self.horde.active:
                    ex, ez = e.x, e.z
                    if e.kind != "worm" and abs(ex - qx) < FOG_END and abs(ez - qz) < FOG_END:
                        foes.append([e.net_key, round(ex, 1), round(e.y, 1), round(ez, 1), round(e.rotation_y),
                                     int(e.dead), int(e.flash > 0), int(e.flash_time > 0),
                                     getattr(e, "bike_kind", "") or ""])
                me["foes"] = foes
            self.net.send(me)
        for message in self.net.poll():
            try:
                if self.handle_message(message):
                    return                               # (your partner left)
            except (KeyError, TypeError, ValueError, AttributeError, IndexError):
                self.report_error()                      # a garbled or out-of-date message: skip it, carry on

    def handle_message(self, message):
        """Act on one message from your partner. Returns True when they've left."""
        if isinstance(message, dict):
            kind = message.get("t")
            if kind == "me":
                if self.partner is None:                     # they just arrived: show them what's here already
                    self.share_everything()
                was_down = self.partner.get("down") if self.partner else False
                now, last = time.time(), self.partner
                if last is not None and now - last["at"] > 0.02:     # how fast they're moving (for smooth motion)
                    span = now - last["at"]
                    message["vx"] = clamp((message["x"] - last["x"]) / span, -60, 60)
                    message["vz"] = clamp((message["z"] - last["z"]) / span, -60, 60)
                message["at"] = now
                self.partner = message
                if was_down and not message.get("down"):
                    self.down_note = 0.0
                if self.net_role == "guest":
                    self.follow_host(message)
            elif kind == "hit" and self.net_role == "host":
                self.partner_hit(message)
            elif kind == "hello" and self.net_role == "host":     # they never got our welcome: send it again
                self.net.send({"t": "welcome", "seed": self.desert.seed})
            elif kind == "drop" and message["land"] == self.world.biome:     # something your partner dropped
                drop = self.place_drop(message["item"], message["block"], message["n"], message["x"], message["y"],
                                       message["z"], 0.3)
                drop.net_id = message["id"]
            elif kind == "take":                             # ...and something your partner picked up
                for drop in self.drops:
                    if drop.net_id == message["id"] and not drop.taken:
                        drop.taken = True
                        set_visible(drop.node, False)
            elif kind == "flare":                            # your partner called the helicopter: it's for you too
                self.fire_flare(from_partner=True)
            elif kind == "mount":                            # the bike your kill left behind
                x, z = message["x"], message["z"]
                self.bikes.append(make_mount(self.fx_root, x, self.world.ground(x, z), z, message["h"],
                                             message["kind"]))
                what = MOUNTS[message["kind"]]["name"].lower() if message["kind"] in MOUNTS else "motorcycle"
                self.hud.say("The rider is down - walk to the %s and press F to ride it!" % what, 3)
            elif kind == "killed":
                self.kills += 1
                if random.random() < 0.45:
                    gain = random.randint(1, 2)
                    self.fabrics += gain
                    self.hud.say("+%d fabric%s" % (gain, "s" if gain > 1 else ""), 1.2)
            elif kind == "hurt":
                self.damage(message["dmg"], message["cause"])
                if message.get("msg"):
                    self.hud.say(message["msg"], 1.4)
            elif kind in ("block", "door"):
                self.partner_build(message)
            elif kind == "wp":
                self.partner_waypoint(message)
            elif kind == "builds":                           # (guest, on joining) everything the host built
                for build in message["list"]:
                    self.partner_build(build)
            elif kind == "gift":                             # your partner found a healing bottle nearby
                self.bottles += message["n"]
                self.sfx.play("chime", 0.6)
                self.hud.say("Your partner found a healing bottle - and got one for you too!", 2.5)
            elif kind == "down":
                if self.partner is not None:
                    self.partner["down"] = True
                if self.downed:                              # both of you down: nobody left to help
                    self.die(lost=True)
                else:
                    self.down_note = 0.0
                    self.sfx.play("howl", 0.6)
            elif kind == "revive" and self.downed:
                self.get_up(50.0, "Your partner pulled you back to your feet! (50 health)")
            elif kind == "lost":
                self.net.close()
                self.net, self.net_role, self.partner = None, None, None
                self.die(lost=True)
                return True
            elif kind == "shot" and self.partner is not None:
                self.play_near(message["gun"], self.partner["x"], self.partner["z"], 0.8, 120)
            elif kind == "bye":
                self.partner_left()
                return True
        return False

    def share_everything(self):
        """Send a newly joined partner every block, door and waypoint you've made (in both lands)."""
        if self.net_role == "host":
            builds = self.all_builds()
            for start in range(0, len(builds), 200):         # in a few parts, so no message gets too big
                self.net_send({"t": "builds", "list": builds[start:start + 200]})
        theirs = "guest" if self.net_role == "host" else "host"
        for land in (self.desert, self.badlands):
            if land is None:
                continue
            marks = self.waypoints if land is self.world else land.waypoints
            for wp in marks:
                if wp.net_id is not None and not wp.net_id.startswith(theirs):     # (yours, not theirs)
                    self.net_send(self.waypoint_message(wp, land.biome))

    def land_named(self, name):
        return self.desert if name == "desert" else self.badlands

    def partner_build(self, message):
        """A block or door your partner placed or took away - in whichever land they built it."""
        land = self.land_named(message["land"])
        if land is None:                         # (that land isn't made here yet: build it there later)
            self.pending_builds.append(message)
            return
        blocks = land.blocks
        cell = tuple(message["c"])
        if message["t"] == "door":
            door = blocks.doors.get(cell)
            if message["op"] and door is None and not any(blocks.taken((cell[0], cell[1] + k, cell[2]))
                                                          for k in range(DOOR_HEIGHT)):
                blocks.add_door(cell, message["ax"])
            elif not message["op"] and door is not None:
                blocks.remove_door(door)
            return
        if message["op"] and not blocks.taken(cell):
            blocks.add(cell, message["k"])
        elif not message["op"]:
            blocks.remove(cell)
        blocks.rebuild()

    def all_builds(self):
        """(Host) every block and door in both lands, for a partner who just joined."""
        builds = []
        for land in (self.desert, self.badlands):
            if land is None:
                continue
            for cell, kind in land.blocks.kinds.items():
                if cell in land.blocks.cells and cell not in land.blocks.door_cells:
                    builds.append({"t": "block", "op": 1, "c": list(cell), "k": kind, "land": land.biome})
            for base, door in land.blocks.doors.items():
                builds.append({"t": "door", "op": 1, "c": list(base), "ax": door.along_x, "land": land.biome})
        return builds

    def partner_waypoint(self, message):
        """Your partner's waypoint: shown on your compass and in the world, just like yours."""
        land = self.land_named(message["land"])
        if land is None:                         # (that land isn't made here yet: place it there later)
            self.pending_builds.append(message)
            return
        here = land is self.world
        marks = self.waypoints if here else land.waypoints
        if not message["op"]:
            for wp in marks[:]:
                if wp.net_id == message["id"]:
                    wp.remove()
                    marks.remove(wp)
            return
        if len(marks) >= MAX_WAYPOINTS:
            marks.pop(0).remove()
        used = {wp.colour for wp in marks}
        colour = next((k for k in range(MAX_WAYPOINTS) if k not in used), 0)
        wp = Waypoint(message["x"], message["y"], message["z"], colour, self.fx_root, self.hud.root, self.textures)
        wp.net_id = message["id"]
        wp.show(here)
        marks.append(wp)
        if here:
            self.hud.say("Your partner placed a waypoint - it's on your compass.", 2)

    def partner_left(self):
        self.net.close()
        self.net, self.net_role, self.partner = None, None, None
        for enemy in self.mirror.values():                 # the host's creatures fade away with the link
            self.horde.release(enemy)
        self.mirror = {}
        self.show_partner()
        if self.state == "play":
            self.hud.say("Your partner left the game - you're on your own now.", 4)

    def follow_host(self, state):
        """(Guest) the host's clock, sandstorm and creatures."""
        self.day_time, self.day = state["time"], state["day"]
        if state["storm"] != self.storm_phase:
            if state["storm"] == "warning":
                self.hud.say("The wind is picking up - a SANDSTORM is coming! Find shelter!", 3.5)
            self.storm_phase = state["storm"]
        self.storm.phase, self.storm.clock = state["storm"], 1e9      # it follows the host's storm, not its own
        here = state["land"] == self.world.biome
        seen = set()
        for key, x, y, z, yaw, dead, flash, shooting, bike in state["foes"] if here else []:
            enemy = self.mirror.get(key)
            if enemy is None:
                enemy = self.horde.by_key.get(key)
                if enemy is None or enemy.enabled:
                    continue
                enemy.spawn(x, y, z)
                enemy.rotation_y = yaw
                self.horde.active.append(enemy)
                self.mirror[key] = enemy
                if bike and enemy.kind in RIDERS:
                    enemy.set_bike(bike)
            seen.add(key)
            now = time.time()
            if enemy.net_goal is not None and now - enemy.net_time > 0.02:     # how fast it's moving
                span = now - enemy.net_time
                enemy.net_vel = (clamp((x - enemy.net_goal[0]) / span, -40, 40),
                                 clamp((z - enemy.net_goal[2]) / span, -40, 40))
            enemy.net_goal, enemy.net_time = (x, y, z, yaw), now
            if dead and not enemy.dead:
                enemy.hurt(enemy.hp + 100)                  # falls over, just as it did at the host's
            if flash:
                enemy.flash = 0.1
            if shooting and enemy.flash_time <= 0 and enemy.muzzle_flash is not None:
                set_visible(enemy.muzzle_flash, True)
                enemy.flash_time = 0.08
                self.play_near("rifle" if enemy.kind == "gunman" else "pistol", x, z, 0.6, 90)
        for key in [k for k in self.mirror if k not in seen]:
            self.horde.release(self.mirror.pop(key))

    def mirror_creatures(self, dt):
        """(Guest) glide each of the host's creatures towards where the host last saw it."""
        now = time.time()
        px, pz = self.player.x, self.player.z
        for enemy in self.mirror.values():
            enemy.t += dt
            if enemy.flash > 0:
                enemy.flash -= dt
                if not enemy.dead:
                    enemy.color = color.rgba(3, 1.4, 1.4, 1) if enemy.flash > 0 else color.white
            if enemy.flash_time > 0:
                enemy.flash_time -= dt
                if enemy.flash_time <= 0 and enemy.muzzle_flash is not None:
                    set_visible(enemy.muzzle_flash, False)
            if enemy.dead or enemy.net_goal is None:
                continue
            x, y, z, yaw = enemy.net_goal
            ahead = min(now - enemy.net_time, 0.25)          # carry on where it was heading (smooth, not jerky)
            x, z = x + enemy.net_vel[0] * ahead, z + enemy.net_vel[1] * ahead
            ex, ez = enemy.x, enemy.z
            gap = math.hypot(ex - px, ez - pz)
            self.fog_hide(enemy, gap)
            if gap > 90:                                     # far off: just put it there, no animating
                enemy.position = (x, y, z)
                continue
            follow = min(1.0, dt * 12)
            moving = abs(enemy.net_vel[0]) + abs(enemy.net_vel[1]) > 0.3
            enemy.position = (ex + (x - ex) * follow, enemy.y + (y - enemy.y) * follow, ez + (z - ez) * follow)
            enemy.rotation_y += ((yaw - enemy.rotation_y + 180) % 360 - 180) * follow
            enemy.animate_body(14 if moving else 0)

    def partner_hit(self, message):
        """(Host) your partner hit one of the creatures."""
        enemy = self.horde.by_key.get(message["id"])
        if enemy is None or enemy not in self.horde.active or enemy.dead:
            return
        enemy.aware = True
        aim = Vec3(float(message["ax"]), 0.0, float(message["az"]))
        # noinspection PyTypeChecker
        self.particles.blood(enemy.centre(), aim, 10, 4)      # (PyCharm can't see ursina Vec3's x and z)
        if enemy.hurt(message["dmg"]):
            before = len(self.bikes)
            self.on_kill(enemy, aim)
            self.kills -= 1                              # (it's your partner's kill)
            self.net_send({"t": "killed", "kind": enemy.kind})
            if len(self.bikes) > before:                 # a rider fell: the bike (or horse) is your partner's
                mount = self.bikes.pop()
                for gang in self.gangs:
                    if mount in gang["bikes"]:
                        gang["bikes"].remove(mount)
                self.net_send({"t": "mount", "kind": mount.kind, "x": round(mount.x, 2), "y": round(mount.y, 2),
                               "z": round(mount.z, 2), "h": round(mount.heading, 1)})
                mount.remove()

    def hit_enemy(self, enemy, damage, aim):
        """Hurt a creature. A guest's hits go to the host, who runs the creatures. Returns True if it died."""
        if self.guest():
            enemy.flash = 0.12
            self.net_send({"t": "hit", "id": enemy.net_key, "dmg": round(damage, 3), "ax": round(aim.x, 3),
                           "az": round(aim.z, 3)})
            return False
        killed = enemy.hurt(damage)
        if killed:
            self.on_kill(enemy, aim)
        return killed

    def partner_spot(self):
        """(Host) where your partner is, if they're alive in this same land."""
        q = self.partner
        if not self.coop() or q is None or q["land"] != self.world.biome or q.get("down"):
            return None                          # (creatures leave a downed partner alone)
        return q["x"], q["y"], q["z"]

    def dress_partner(self, look):
        """Rebuild your partner's two bodies (walking and riding) in the outfit they picked."""
        variant = 100 + list(OUTFITS).index(look) if look in OUTFITS else 1
        for old in (self.partner_walker, self.partner_rider):
            destroy(old)
        self.partner_walker = Humanoid("patron", self.textures, variant)
        self.partner_rider = Humanoid("buddy", self.textures, variant)
        self.partner_look = look
        self.partner_items = held_items(self.partner_walker)

    def pose_partner(self, body, hold):
        """Your partner holds what they really have in hand: the gun aimed, the blade ready, an item carried."""
        for name, node in self.partner_items.items():
            set_visible(node, name == hold)
        for shoulder, side in body.arms:
            if hold == "rifle":                  # both hands on the rifle, raised to the shoulder
                shoulder.setHpr(*((18, 78, 0) if side == 1 else (-38, 88, 0)))
            elif side == 1 and hold == "pistol":
                shoulder.setHpr(6, 84, 0)        # revolver aimed straight out
            elif side == 1 and hold == "blade":
                shoulder.setHpr(10, 55, 0)       # blade held ready
            elif side == 1 and hold in ("blocks", "flask", "bottle", "door", "bed"):
                shoulder.setHpr(0, 40, 0)        # carried in front

    def show_partner(self, dt=0.0):
        """Your partner, drawn walking - or riding - where they really are, with a name tag over them."""
        q = self.partner
        if q is not None and q.get("look") != self.partner_look:
            self.dress_partner(q.get("look"))
        visible = q is not None and self.coop() and q["land"] == self.world.biome
        riding = visible and q["ride"] != ""
        walker, rider = self.partner_walker, self.partner_rider
        walker.enabled = visible and not riding
        rider.enabled = riding
        self.partner_tag.enabled = visible
        self.show_partner_pets(dt, q if visible else None)
        if not visible:
            return
        body = rider if riding else walker
        lift = 0.0
        if riding:
            if q["ride"] != rider.bike_kind:
                rider.set_bike(q["ride"])
            # the rider sits at a horse's saddle height: on a taller camel, raise him and sink the camel to match
            lift = MOUNTS[q["ride"]]["seat"] - MOUNTS["horse"]["seat"] if q["ride"] in MOUNTS else 0.0
            rider.bike_node.setY(-lift)
        follow = min(1.0, dt * 14)
        ahead = min(time.time() - q.get("at", 0.0), 0.25)       # carry on the way they were going: smooth, even
        tx = q["x"] + q.get("vx", 0.0) * ahead                  # when updates come in bunches over the internet
        tz = q["z"] + q.get("vz", 0.0) * ahead
        bx, by, bz = body.x, body.y, body.z
        if math.hypot(tx - bx, tz - bz) > 30:                   # (just appeared, or travelled): jump there
            body.position = (tx, q["y"] + lift, tz)
        else:
            body.position = (bx + (tx - bx) * follow, by + (q["y"] + lift - by) * follow, bz + (tz - bz) * follow)
        body.rotation_y = q["yaw"]
        body.t += dt
        moving = abs(q.get("vx", 0.0)) + abs(q.get("vz", 0.0)) > 0.3
        body.animate_body(12 if moving else 0)
        if not riding:
            self.pose_partner(body, q.get("hold"))
            body.scale_y += (1 - 0.32 * float(q.get("crouch", 0.0)) - body.scale_y) * follow    # hunkered down
        self.partner_tag.position = (body.x, body.y + (2.9 if riding else 2.3), body.z)

    def show_partner_pets(self, dt, q):
        """Co-op: the animals your partner has tamed, trotting along where they really are (in your land)."""
        want = []
        for entry in (q.get("pets") or []) if q is not None else []:
            if (isinstance(entry, list) and len(entry) == 6 and entry[0] in PETS
                    and all(isinstance(v, (int, float)) for v in entry[1:])):
                want.append(entry)
        if [pet.kind for pet in self.partner_pets] != [entry[0] for entry in want]:
            for pet in self.partner_pets:            # someone new joined (or left) the pack: rebuild it
                pet.remove()
            self.partner_pets = []
            for kind, x, y, z, heading, _ in want:
                pet = Pet(self.fx_root, kind, x, y, z)
                pet.tame, pet.heading = True, heading
                self.partner_pets.append(pet)
        if not want:
            return
        follow = min(1.0, dt * 12)
        ahead = min(time.time() - q.get("at", 0.0), 0.25)       # carry on the way it was going between updates
        for pet, (_, x, y, z, heading, pace) in zip(self.partner_pets, want):
            a = math.radians(heading)
            x, z = x + math.sin(a) * pace * ahead, z + math.cos(a) * pace * ahead
            if math.hypot(x - pet.x, z - pet.z) > 20:
                pet.x, pet.y, pet.z = x, y, z
            else:
                pet.x += (x - pet.x) * follow
                pet.y += (y - pet.y) * follow
                pet.z += (z - pet.z) * follow
            pet.heading, pet.pace = heading, pace
            pet.animate(dt)
            pet.place()

    def go_down(self):
        """Co-op: at 0 health you don't die - you go down. Your partner has BLEED_OUT seconds to reach you
        (within REVIVE_REACH metres) and press H. If you both go down, you're both lost to the sands."""
        if self.partner is not None and self.partner.get("down"):
            self.die(lost=True)
            return
        if self.riding is not None:
            self.dismount()
        self.downed, self.down_clock, self.down_note = True, BLEED_OUT, 0.0
        self.health, self.vy, self.aiming = 0.0, 0.0, False
        self.head.rotation_z, self.head.y = 70.0, 0.45          # you slump into the sand
        set_visible(self.view, False)
        self.sfx.play("hurt", 1.0)
        self.net_send({"t": "down"})

    def down_tick(self, dt):
        """Lying in the sand, waiting for your partner (or bleeding out)."""
        self.down_clock -= dt
        self.down_note -= dt
        if self.down_note <= 0:
            self.down_note = 1.0
            self.hud.say("You're DOWN! Your partner must get within %d m and press H to revive you.  (%d s)"
                         % (REVIVE_REACH, max(0, math.ceil(self.down_clock))), 1.2)
        if self.down_clock <= 0:                 # too long: you crawl back to your partner, weak and robbed
            self.get_up(25.0, "You crawled back to your partner - but you dropped half your fabrics.")
            self.fabrics //= 2
            q = self.partner
            if q is not None and q["land"] == self.world.biome:
                p = self.player
                p.x, p.z = q["x"] + 1.5, q["z"]
                p.y = self.floor_at(p.x, p.z, q["y"] + 1.0, 0.3)

    def get_up(self, health, message):
        self.downed = False
        self.health, self.water, self.sunburn = health, max(self.water, 40.0), 0.0
        self.invulnerable = 3.0
        self.head.rotation_z, self.head.y = 0.0, 1.75
        set_visible(self.view, True)
        self.sfx.play("gulp", 0.8)
        self.hud.say(message, 4)

    def revive_partner(self):
        """H: pull your downed partner back to their feet - if you're close enough."""
        q = self.partner
        if not self.coop() or q is None or not q.get("down"):
            return
        if q["land"] != self.world.biome:
            self.hud.say("Your partner is down in the %s - you have to get to them!" % q["land"], 2)
            return
        d = math.hypot(q["x"] - self.player.x, q["z"] - self.player.z)
        if d > REVIVE_REACH:
            self.hud.say("Too far - get within %d m of your partner (you're %d m away)." % (REVIVE_REACH, d), 2)
            return
        self.net_send({"t": "revive"})
        q["down"] = False
        self.sfx.play("chime", 0.8)
        self.hud.say("You pulled your partner back to their feet!", 3)

    def partner_down_hint(self, dt):
        """Keep telling you where your downed partner is until you reach them."""
        q = self.partner
        if q is None or not q.get("down") or self.downed:
            return
        self.down_note -= dt
        if self.down_note <= 0:
            self.down_note = 2.0
            if q["land"] != self.world.biome:
                self.hud.say("Your partner is DOWN in the %s - go help them!" % q["land"], 1.8)
            else:
                d = math.hypot(q["x"] - self.player.x, q["z"] - self.player.z)
                self.hud.say("Your partner is DOWN %d m away - get within %d m and press H to revive them!"
                             % (d, REVIVE_REACH) if d > REVIVE_REACH else
                             "Press H to revive your partner!", 1.8)

    def tend_trader(self, key, role, x, base, z, heading, d, dt):
        """Put a trader of this trade at his post when you come near (and take him away when you leave)."""
        p = self.player
        trader = self.traders.get(key)
        if trader is None and d < 90:
            pool = self.trader_pool.setdefault(role, [])
            free = [m for m in pool if not m.enabled]
            if not free:
                free = [Humanoid("trader", self.textures, ROLE_NAMES.index(role))]
                pool.append(free[0])
            trader = self.traders[key] = free[0]
            trader.spawn(x, self.floor_at(x, z, base + 1.0, 0.3), z)
            trader.rotation_y = heading
        elif trader is not None and d > 130:
            trader.enabled = False
            del self.traders[key]
            return
        if trader is None:
            return
        trader.t += dt
        dx, dz = p.x - trader.x, p.z - trader.z
        if math.hypot(dx, dz) < 9 and abs(p.y - trader.y) < 3:      # turns to watch you come in
            trader.rotation_y = math.degrees(math.atan2(dx, dz))
        trader.animate_body(0)
        if math.hypot(dx, dz) < 3.4 and self.trade_hint <= 0 and not self.shop_open and abs(p.y - trader.y) < 2:
            self.trade_hint = 12.0
            look = TRADER_ROLES[trader.role]
            self.hud.say("%s: \"%s\"  (press F to trade)" % (look["title"], look["lines"][0]), 3.5)

    # where drinkers stand inside a bar (local x, z, facing: 1 towards the counter, -1 away from it)
    PATRON_SPOTS = ((-3.5, 1.1, 1), (1.5, 1.1, 1), (-4.5, -0.6, -1), (4.5, -3.0, 1), (3.5, 1.1, 1))

    def crowd_life(self, key, spots, count, d, dt, lines):
        """A few people standing about (spots: x, floor, z, heading); walk up to one for a word."""
        p = self.player
        crowd = self.patrons.get(key)
        if crowd is None and d < 90:
            free = [m for m in self.patron_pool if not m.enabled]
            rnd = random.Random(hash((key, int(spots[0][0]))))
            chosen = rnd.sample(spots, min(len(free), len(spots), rnd.randint(*count)))
            crowd = self.patrons[key] = []
            for (x, base, z, heading), patron in zip(chosen, free):
                self.strolls.pop(patron, None)
                patron.spawn(x, self.floor_at(x, z, base + 1.0, 0.3), z)
                patron.rotation_y = heading
                patron.animate_body(0)
                crowd.append(patron)
        elif crowd is not None and d > 130:
            for patron in crowd:
                patron.enabled = False
            del self.patrons[key]
            return
        if not crowd:
            return
        self.patron_talk = max(0.0, self.patron_talk - dt)
        for patron in crowd:
            dx, dz = p.x - patron.x, p.z - patron.z
            if math.hypot(dx, dz) < 2.6 and abs(p.y - patron.y) < 2:
                patron.rotation_y = math.degrees(math.atan2(dx, dz))     # turns to talk to you
                if self.patron_talk <= 0 and not self.shop_open:
                    self.patron_talk = 9.0
                    self.hud.say(random.choice(lines), 4)

    def send_patrons_home(self):
        for crowd in self.patrons.values():
            for patron in crowd:
                patron.enabled = False
        self.patrons = {}
        self.strolls = {}
        self.clear_bubbles()

    def buddy_life(self, dt):
        """Your hired biker rides beside you and shoots anything that comes near you."""
        if self.buddy_time <= 0:
            return
        b, p = self.buddy, self.player
        self.buddy_time -= dt
        if self.buddy_time <= 0 or self.state != "play":
            b.enabled = False
            self.buddy_time = 0.0
            self.hud.say("Your biker buddy waves and rides off.", 2.5)
            return
        b.t += dt
        b.flash_time -= dt
        b.recoil = max(0.0, b.recoil - dt)
        if b.flash_time <= 0:
            set_visible(b.muzzle_flash, False)
        # ride to a spot behind you and to your left
        yaw = math.radians(p.rotation_y)
        tx = p.x - math.sin(yaw) * 5 - math.cos(yaw) * 4
        tz = p.z - math.cos(yaw) * 5 + math.sin(yaw) * 4
        gap = math.hypot(tx - b.x, tz - b.z)
        if gap > 70:                                   # fell far behind: catches up over the next dune
            b.x, b.z, gap = tx, tz, 0.0
        want = clamp(gap * 2.2, 0.0, 45.0)
        b.speed += clamp(want - b.speed, -30 * dt, 25 * dt)
        if gap > 0.3:
            step = min(gap, b.speed * dt)
            b.x += (tx - b.x) / gap * step
            b.z += (tz - b.z) / gap * step
            if b.speed > 2:
                b.rotation_y = math.degrees(math.atan2(tx - b.x, tz - b.z))
        b.y = self.world.ground(b.x, b.z)
        # shoot the nearest enemy close to you
        self.buddy_cool -= dt
        target, best = None, BUDDY_RANGE
        for e in self.horde.active:
            if e.dead or e.hidden:
                continue
            dist = math.hypot(e.x - b.x, e.z - b.z)
            if dist < best and math.hypot(e.x - p.x, e.z - p.z) < BUDDY_RANGE + 8:
                target, best = e, dist
        if target is not None:
            if b.speed < 6:
                b.rotation_y = math.degrees(math.atan2(target.x - b.x, target.z - b.z))
            if self.buddy_cool <= 0:
                self.buddy_cool = random.uniform(0.7, 1.1)
                set_visible(b.muzzle_flash, True)
                b.flash_time, b.recoil = 0.08, 0.2
                self.sfx.play("pistol", 0.45)
                target.aware = True
                if random.random() < 0.75:
                    aim = Vec3(target.x - b.x, 0, target.z - b.z).normalized()
                    self.particles.blood(target.centre(), aim * 0.3, 8, 3)
                    self.hit_enemy(target, 1.5, aim)
        b.animate_body(b.speed)

    def near_trader(self):
        """The trader you are standing at (or None)."""
        p = self.player
        return next((t for t in self.traders.values()
                     if math.hypot(p.x - t.x, p.z - t.z) < 3.4 and abs(p.y - t.y) < 2), None)

    def open_shop(self, trader):
        self.shop_open = True
        self.shop_trader = trader
        self.aiming = False
        self.hud.shop.enabled = True
        self.lock_mouse(False)
        self.sfx.play("chime", 0.5)
        for item, button in self.hud.stock_shop(trader.role).items():
            button.on_click = (lambda name=item: self.buy(name))
        set_text(self.hud.shop_purse, "%d fabrics" % self.fabrics)

    def delivery_spot(self):
        """Where a motorcycle you buy is left: out in front of the bar, or on the market's rock plaza."""
        w, t = self.world, self.shop_trader
        if w.market is not None:
            mx, mz, turns = w.market
            if math.hypot(t.x - mx, t.z - mz) < MARKET_HALF * 1.5:
                return Placer(w, None, mx, mz, w.raw_height(mx, mz), turns).point(-7.5, 0, -MARKET_HALF - 8)
        bx, bz, turns = min(w.bars, key=lambda b: math.hypot(b[0] - t.x, b[1] - t.z))
        return Placer(w, None, bx, bz, w.terrain_height(bx, bz), turns).point(0, 0, -12)

    def close_shop(self):
        if self.shop_open:
            self.shop_open = False
            self.hud.shop.enabled = False
            if self.state == "play":
                self.lock_mouse(True)

    def buy(self, item):
        """Pay the trader in fabrics."""
        name, price = WARES[item][:2]
        if item in GUN_MODS and item in self.mods:
            self.hud.say("Your guns already have %s." % name.lower(), 2)
            return
        if item in BIKE_TUNES:
            if self.main_bike is None:
                self.hud.say("You have no main bike - get on a motorcycle and press B to claim it first.", 3)
                return
            if self.main_bike.tune[item] >= TUNE_MAX:
                self.hud.say("Your bike's %s is already fully upgraded." % name.lower(), 2)
                return
        if self.fabrics < price:
            self.sfx.play("click", 0.6)
            self.hud.say("Not enough fabrics - %s costs %d and you have %d." % (name, price, self.fabrics), 2)
            return
        self.fabrics -= price
        p = self.player
        blocks = {"sandstone": ("sandstone", 10), "marble": ("marble", 6), "gold": ("gold", 4),
                  "planks": ("planks", 10)}
        if item in ("healing", "healing3"):
            self.bottles += 3 if item == "healing3" else 1
        elif item in ("adrenaline", "elixir"):
            self.start_boost()
            if item == "elixir":
                self.regen += 50
        elif item in ("water", "flask", "tea"):
            if item != "flask":
                self.water = min(100.0, self.water + (50 if item == "water" else 40))
            if item != "tea":
                self.flask = FLASK_MAX
            self.sfx.play("drink", 0.6)
        elif item == "stew":
            self.regen += 30
            self.water = min(100.0, self.water + 15)
            self.sfx.play("gulp", 0.6)
        elif item in ("buddy", "buddy_long"):
            if self.buddy_time <= 0:
                self.buddy.spawn(p.x - 3, p.y, p.z - 3)
                self.buddy.speed = 0.0
            self.buddy_time = BUDDY_TIME * (2 if item == "buddy_long" else 1)   # buying again keeps him longer
            self.hud.say("\"I'll ride with you, partner. Anything comes at you, I'll put it down.\"", 3)
        elif item in blocks:
            kind, count = blocks[item]
            self.block_stock[kind] += count
        elif item == "door":
            self.door_count += 1
        elif item == "bed":
            self.bed_count += 1
        elif item in ("bike", "racer"):
            x, y, z = self.delivery_spot()
            self.bikes.append(Motorcycle(self.fx_root, x, self.world.ground(x, z), z, random.uniform(0, 360), item))
            self.hud.say("Your %s is waiting outside!" % WARES[item][0], 3)
        elif item in GUN_MODS:
            self.fit_mod(item)
        elif item in BIKE_TUNES:
            bike = self.main_bike
            bike.tune[item] += 1
            bike.retune()
            bike_name = BIKES[bike.kind]["name"]
            self.hud.say("Your %s now has %s level %d of %d." % (bike_name, name.lower(), bike.tune[item], TUNE_MAX), 3)
        elif item == "salve":
            self.sunburn = 0.0
        elif item == "cloak":
            self.shade_time = SHADE_TIME
        else:
            self.ammo["pistol"][1] += 36 if item == "ammo_big" else 12
            self.ammo["rifle"][1] += 12 if item == "ammo_big" else 4
        self.sfx.play("chime", 0.7)
        self.sfx.play("coins", 0.6)
        self.hud.say("Bought: %s  (-%d fabrics, %d left)" % (name, price, self.fabrics), 2)
        set_text(self.hud.shop_purse, "%d fabrics" % self.fabrics)

    def check_edge(self):
        """Walk or ride over the dunes at the edge of the desert and you come out in the badlands - and the
        badlands' edge you came in by leads back to the same desert."""
        p = self.player
        if self.carrier is not None:
            return
        reach = LIMIT - 0.5
        side = ((1, 0) if p.x >= reach else (-1, 0) if p.x <= -reach else
                (0, 1) if p.z >= reach else (0, -1) if p.z <= -reach else None)
        if side is None:
            return
        if self.riding is not None and self.riding.kind == "camel":     # camels belong to the desert
            p.x, p.z = clamp(p.x, -LIMIT + 2.5, LIMIT - 2.5), clamp(p.z, -LIMIT + 2.5, LIMIT - 2.5)
            self.riding.speed = 0.0
            if self.bike_hint <= 0:
                self.bike_hint = 3.0
                self.hud.say("Your camel won't go a step further - camels belong in the desert. (F to get off)", 3)
            return
        back = (-side[0], -side[1])
        if self.world is self.desert:
            if self.badlands is None:
                self.badlands = Badlands(self.textures, self.static_root, self.fx_root, self.desert.seed + 7919)
                self.badlands.blocks = Blocks(Entity(shader=desert_shader), self.textures)
                self.place_camp_horses(self.badlands)
                waiting, self.pending_builds = self.pending_builds, []
                for build in waiting:                        # (co-op) what your partner already built and marked
                    if build["t"] == "wp":
                        self.partner_waypoint(build)
                    else:
                        self.partner_build(build)
            self.badlands_door = back
            self.travel(self.badlands, back)
            self.hud.say("You cross the last dunes into the BADLANDS - red rock, hoodoos and old mines.", 5)
        elif side == self.badlands_door:
            self.travel(self.desert, back)
            self.hud.say("You ride back over the red ridge into the desert.", 4)

    def travel(self, land, arrive_side):
        """Go to the other land, taking everything you carry (and the motorcycle under you). Its creatures,
        loose items and buildings stay where they are, for when you come back."""
        p = self.player
        bike = self.riding
        self.horde.reset()
        self.mirror = {}                         # (co-op guest: the host's creatures are shown afresh over there)
        for crowd in self.crowds.values():      # the camp people stay at home in the land you leave
            self.send_home(crowd)
        self.crowds = {}
        self.gangs = []
        own = self.main_bike if self.main_bike is not bike else None     # your main bike follows you over
        for parked in self.bikes:
            if parked is not bike and parked is not own:
                parked.remove()
        self.bikes = [b for b in (bike, own) if b is not None]
        for drop in self.drops:
            drop.node.removeNode()
        for dart in self.darts:
            dart[0].removeNode()
        for node, _ in self.stuck:
            node.removeNode()
        self.drops, self.darts, self.stuck = [], [], []
        for twister in self.twisters:
            twister.stop()
        self.close_shop()
        for trader in self.traders.values():     # traders stay behind their counters
            trader.enabled = False
        self.traders = {}
        self.send_patrons_home()
        self.world.bar_bikes.clear()             # (their parked bikes are put out again when you come back)
        for animal in self.world.mounts + self.world.pets:     # the desert's camels stay in the desert
            set_visible(animal.root, False)
        self.world.pause()                       # the land you leave goes to sleep, just as you left it
        set_visible(self.blocks.root, False)
        for wp in self.waypoints:
            wp.show(False)
        self.world.waypoints = self.waypoints
        self.world = land                        # ...and the other one wakes up
        for animal in land.mounts + land.pets:
            set_visible(animal.root, True)
        self.blocks = land.blocks
        set_visible(self.blocks.root, True)
        self.waypoints = land.waypoints
        for wp in self.waypoints:
            wp.show(True)
        for camp in land.camps:                  # its creatures are back home, waiting
            camp.spawned, camp.boss_enemy = False, None
        inward = LIMIT - 40                      # you come in just inside the edge, facing into the land
        x = arrive_side[0] * inward if arrive_side[0] else clamp(p.x, -inward, inward)
        z = arrive_side[1] * inward if arrive_side[1] else clamp(p.z, -inward, inward)
        land.stream(x, z, 16)
        p.x, p.z = x, z
        p.y = self.floor_at(x, z, land.ground(x, z) + 2.0, 0.3)
        p.rotation_y = math.degrees(math.atan2(-arrive_side[0], -arrive_side[1]))
        self.vy, self.push = 0.0, Vec3(0, 0, 0)
        if bike is not None and bike in self.desert.mounts + (self.badlands.mounts if self.badlands else []):
            for old in (self.desert, self.badlands):     # a camp horse you ride off on is yours now
                if old is not None and bike in old.mounts:
                    old.mounts.remove(bike)
            set_visible(bike.root, True)
        if self.buddy_time > 0:                  # your hired gun rides along
            self.buddy.position = (p.x - 5, p.y, p.z - 5)
        if bike is not None:                     # your motorcycle comes with you
            bike.x, bike.y, bike.z, bike.heading = p.x, p.y, p.z, p.rotation_y
            bike.place()
        if own is not None:                      # ...and your main bike is parked right beside you
            rad = math.radians(p.rotation_y + 90)
            own.x, own.z = p.x + math.sin(rad) * 2.5, p.z + math.cos(rad) * 2.5
            own.y, own.heading = land.ground(own.x, own.z), p.rotation_y
            own.place(tilt=12)
        self.sleep_fade = 1.6                    # the screen fades in from black
        self.music.set_land(land.biome)          # ...and the music changes to suit the land
        self.apply_environment(self.storm.strength)

    def lock_mouse(self, locked):
        props = WindowProperties()
        props.setCursorHidden(locked)
        props.setMouseMode(WindowProperties.M_confined if locked else WindowProperties.M_absolute)
        self.app.win.requestProperties(props)     # only touches the cursor - never the window size
        self.mouse_locked = locked
        self.mouse_skip = 2

    def start(self):
        self.state = "play"
        self.hud.show(None)
        set_visible(self.view, True)
        self.body.show(True)
        self.lock_mouse(True)

    def set_fov(self, fov):
        if abs(fov - self.fov) > 0.05:
            self.fov = fov
            camera.fov = fov * SETTINGS["fov"] / 78          # (the settings' field of view widens or narrows it)

    @staticmethod
    def view_shake(duration, magnitude):
        if SETTINGS["shake"]:
            camera.shake(duration=duration, magnitude=magnitude)

    # ---- input ---------------------------------------------------------------
    # noinspection PyBroadException
    def input(self, key):
        try:
            self.on_key(key)
        except Exception:                        # a bug must never close the game: log it and carry on
            self.report_error()

    # noinspection PyBroadException
    def update(self):
        try:
            self.frame()
        except Exception:
            self.report_error()

    def report_error(self):
        """Something went wrong: write it to crash_log.txt (next to the game) and keep playing."""
        text = traceback.format_exc()
        print(text)
        try:
            with open(Path(__file__).resolve().parent / "crash_log.txt", "a", encoding="utf-8") as log:
                log.write("---- %s  (state %s, co-op %s)\n%s\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), self.state,
                                                                   self.net_role, text))
        except OSError:
            pass
        now = time.time()
        if now - self.error_shown > 15:
            self.error_shown = now
            self.hud.say("Oops - something went wrong (saved in crash_log.txt). The game keeps going.", 4)

    def on_key(self, key):
        if key == "f11":
            invoke(self._match_border, delay=0.15)
            SETTINGS["fullscreen"] = not SETTINGS["fullscreen"]      # (ursina flips the window itself)
            save_settings()
            self.hud.refresh_settings()
            return
        if self.state == "title" and self.lobby_mode is not None:   # the co-op lobby card is open
            if key == "escape":
                self.cancel_lobby()
            elif key == "enter" and self.lobby_mode == "join":
                self.try_join()
            return
        if key in ("m", "n") and not self.inventory_open:     # music: M mute / unmute, N next song
            note = self.music.toggle() if key == "m" else self.music.skip()
            if note:
                self.hud.say(note, 2.5)
            return
        if self.state == "title":
            if key in ("enter", "space") and self.hud.page == "gear":     # the gear picked in the journal
                self.set_out()
            elif key == "escape" and self.hud.page != "main":
                self.menu_back()
        elif self.state == "pause":
            if key == "escape":
                if self.hud.page == "pause":
                    self.resume()
                else:
                    self.menu_back()             # from a settings page back to the Esc menu
        elif self.state in ("dead", "won"):
            if key == "r":
                self.new_map()
        elif self.state == "play":
            self.play_input(key)

    def resume(self):
        self.state = "play"
        self.hud.show(None)
        self.lock_mouse(True)

    def pause_pick(self, key):
        """A choice on the Esc menu."""
        if self.state != "pause":
            return
        self.sfx.play("click", 0.6)
        if key == "resume":
            self.resume()
        elif key in ("settings", "sound"):
            self.hud.refresh_settings()
            self.hud.show_page(key)
        elif key == "die":
            self.resume()
            self.give_up()
        elif key == "quit":
            save_settings()
            if self.net is not None:             # (tell your co-op partner you've gone)
                self.net.close()
            application.quit()

    def give_up(self):
        """DIE on the Esc menu: you drop your gun, sink to your knees in the sand and the world fades away."""
        if self.giving_up > 0 or self.downed:
            return
        self.giving_up = GIVE_UP_TIME
        if self.riding is not None:
            self.dismount()
        self.aiming = False
        set_visible(self.view, False)
        self.sfx.play("land", 0.7)
        self.head.animate("y", 1.1, duration=1.1, curve=curve.out_quad)               # down onto your knees
        self.head.animate("rotation_x", 24, duration=1.6, curve=curve.in_out_sine)    # head bowed to the sand
        self.head.animate("rotation_z", 9, duration=1.6, curve=curve.in_out_sine)
        self.hud.say("You sink to your knees and let the desert take you...", GIVE_UP_TIME)

    def give_up_tick(self, dt):
        self.giving_up -= dt                     # (the screen darkens meanwhile - see update_hud)
        if self.giving_up <= 0:
            self.giving_up = 0.0
            self.hud.fade.color = color.rgba(0, 0, 0, 0)
            self.health = 0.0
            self.death_cause = "Gave up and let the desert take you"
            self.die()                           # (in co-op you go down - your partner can still save you)

    # ---- the rescue (beating the game) ------------------------------------------------------
    def flare_check(self):
        """Live to day FLARE_DAY and you find a rescue flare."""
        if not self.flare_given and self.day >= FLARE_DAY:
            self.flare_given = self.has_flare = True
            self.sfx.play("chime", 0.9)
            self.hud.say("Day %d! You found a RESCUE FLARE - press G to fire it and call for a helicopter."
                         % self.day, 6)

    def fire_flare(self, from_partner=False):
        """G: the flare streaks up and bursts red over the desert. A helicopter sees it, comes in, drops a rope
        ladder, and flies you out - you've beaten the game. (In co-op it comes for both of you.)"""
        if self.state != "play" or self.rescue is not None:
            return
        if not from_partner:
            self.has_flare = False
            self.net_send({"t": "flare"})
        if self.riding is not None:
            self.dismount()
        self.close_inventory()
        self.close_shop()
        self.downed = self.aiming = False
        self.giving_up = 0.0
        self.state = "rescue"
        self.sfx.wind(0)
        self.sfx.loop("murmur", 0)
        set_visible(self.view, False)
        self.body.show(False)
        self.hud.show("rescue")
        self.hud.msg.enabled = True
        self.head.rotation_z = 0.0
        p = self.player
        a = math.radians(p.rotation_y + random.uniform(-50, 50))     # it comes in from roughly ahead of you
        heli = Helicopter(self.fx_root)
        heli.x, heli.z = p.x + math.sin(a) * 300, p.z + math.cos(a) * 300
        heli.y = self.world.ground(heli.x, heli.z) + 70
        heli.heading = math.degrees(math.atan2(p.x - heli.x, p.z - heli.z))
        set_visible(heli.root, False)
        flare = alpha_blend(glowing(quad_node(self.fx_root, self.textures.glow, 2.2, (1, 0.16, 0.08, 0.95))))
        flare.setDepthWrite(False)                       # (painted over the sky, so it reads as red even by day)
        flare.setBin("transparent", 11)
        core = additive(glowing(quad_node(flare, self.textures.glow, 0.35, (1, 0.8, 0.6, 1))))    # white-hot heart
        core.setBin("transparent", 12)
        side = math.radians(p.rotation_y + 90)
        self.rescue = {"t": 0.0, "phase": "flare", "since": 0.0, "heli": heli, "flare": flare, "burst": False,
                       "fpos": [p.x + math.sin(side) * 0.5, p.y + 1.6, p.z + math.cos(side) * 0.5]}
        self.sfx.play("flare", 1.0)
        self.hud.say("Your partner fired the rescue flare!" if from_partner else
                     "You fire the rescue flare into the sky!", 3)

    def end_rescue(self):
        """Clear away the flare and helicopter (after the rescue, or when a new run begins)."""
        rescue, self.rescue = self.rescue, None
        if rescue is not None:
            rescue["heli"].remove()
            rescue["flare"].removeNode()
            self.sfx.loop("rotor", 0)

    def rescue_tick(self, dt):
        """The rescue, played out: the flare climbs and bursts, the helicopter flies in and hovers, you climb the
        ladder, and it carries you off over the dunes as the screen fades."""
        r, p, heli = self.rescue, self.player, self.rescue["heli"]
        r["t"] += dt
        r["since"] += dt
        t, since = r["t"], r["since"]
        self.world.stream(p.x, p.z, 0, slice_time=0.004)
        self.particles.update(dt, self.particle_ground)
        fx, fy, fz = r["fpos"]                           # the flare
        if t < 2.0:
            r["fpos"][1] += (20 + 30 * t) * dt          # it streaks up, trailing smoke
            self.particles.smoke(Vec3(fx, fy, fz), 1, (0.9, 0.6, 0.55), 0.6, 0.3, 2.5)
        elif not r["burst"]:
            r["burst"] = True
            self.sfx.play("rumble", 0.5)
            self.hud.say("The flare bursts red high above the dunes...", 3)
        else:
            r["fpos"][1] -= 1.5 * dt                    # a parachute flare: it drifts down, burning
        size = 2.2 if not r["burst"] else (18 + 3 * math.sin(t * 9)) * clamp((26 - t) / 6, 0, 1)
        r["flare"].setScale(max(0.01, size))
        r["flare"].setPos(*r["fpos"])
        phase = r["phase"]
        hover = (p.x + math.sin(math.radians(heli.heading)) * 1.0, self.world.ground(p.x, p.z) + 10.5,
                 p.z + math.cos(math.radians(heli.heading)) * 1.0)
        if phase == "flare" and t > 4.0:
            r["phase"], r["since"] = "inbound", 0.0
            set_visible(heli.root, True)
            self.hud.say("A helicopter! They've seen your flare!", 3)
        elif phase == "inbound":
            dx, dy, dz = hover[0] - heli.x, hover[1] - heli.y, hover[2] - heli.z
            dist = math.sqrt(dx * dx + dy * dy + dz * dz)
            speed = min(50.0, max(3.0, dist * 0.7))
            if dist < 0.4:
                r["phase"], r["since"] = "ladder", 0.0
                set_visible(heli.ladder, True)
                self.sfx.play("rustle", 0.8)
                self.hud.say("They drop a rope ladder - you grab it and climb!", 3)
            else:
                heli.x += dx / dist * speed * dt
                heli.y += dy / dist * speed * dt
                heli.z += dz / dist * speed * dt
                if math.hypot(dx, dz) > 8:
                    heli.heading = math.degrees(math.atan2(dx, dz))
                heli.tilt = clamp(speed / 45, 0, 1) * 10            # nose down while it races in
        elif phase == "ladder":
            heli.tilt *= max(0.0, 1 - dt * 3)
            if since > 1.0:                              # up the ladder, hand over hand
                climb = smooth_step(min(1.0, (since - 1.0) / 3.5))
                bottom = heli.point(1.55, -8.0, 0.1)
                top = heli.door()
                p.x = bottom[0] + (top[0] - bottom[0]) * climb
                p.y = self.world.ground(p.x, p.z) * (1 - climb) + (top[1] - 1.6) * climb
                p.z = bottom[2] + (top[2] - bottom[2]) * climb
                if int(since * 2.2) != int((since - dt) * 2.2):
                    self.sfx.play("rustle", 0.4)
                if climb >= 1.0:
                    r["phase"], r["since"] = "away", 0.0
                    set_visible(heli.ladder, False)
                    self.hud.say("You're aboard! The desert falls away below you...", 4)
        elif phase == "away":                            # off over the dunes, home
            speed = min(32.0, 3 + since * 6)
            a = math.radians(heli.heading)
            heli.x += math.sin(a) * speed * dt
            heli.z += math.cos(a) * speed * dt
            heli.y += min(9.0, since * 3) * dt
            heli.tilt = clamp(speed / 45, 0, 1) * 10
            door = heli.door()
            p.x, p.y, p.z = door[0], door[1] - 1.6, door[2]
            self.hud.fade.color = color.rgba(1.0, 0.93, 0.8, clamp((since - 5.5) / 2.5, 0, 1))   # into the light
            if since > 8.2:
                self.win()
                return
        heli.place(dt)
        # the camera: you watch the flare, then the helicopter, then look out of the door at the desert below
        if phase in ("flare", "inbound") and t < 3.5:
            target = Vec3(*r["fpos"])
        elif phase == "away":
            a = math.radians(heli.heading + 75)
            target = Vec3(p.x + math.sin(a) * 40, p.y - 25, p.z + math.cos(a) * 40)
        else:
            target = Vec3(heli.x, heli.y + 2.0, heli.z)
        self.watch(target, dt)
        gap = math.hypot(heli.x - p.x, heli.z - p.z)
        self.sfx.loop("rotor", 0.0 if phase == "flare" else clamp(1.15 - gap / 380, 0.05, 0.9))

    def watch(self, target, dt):
        """Turn your view smoothly towards a point (the cinematic camera of the rescue)."""
        p = self.player
        eye = Vec3(p.x, p.y + self.head.y, p.z)
        dx, dy, dz = target.x - eye.x, target.y - eye.y, target.z - eye.z
        yaw = math.degrees(math.atan2(dx, dz))
        pitch = clamp(-math.degrees(math.atan2(dy, math.hypot(dx, dz) or 1e-3)), -80, 80)
        turn = (yaw - p.rotation_y + 180) % 360 - 180
        ease = min(1.0, dt * 2.5)
        p.rotation_y += turn * ease
        self.head.rotation_x += (pitch - self.head.rotation_x) * ease

    def win(self):
        """You made it out of the desert alive."""
        self.end_rescue()
        if self.net is not None:                 # (co-op: you both flew out)
            self.net.close()
            self.net, self.net_role, self.partner = None, None, None
            self.show_partner()
        self.state = "won"
        self.hud.fade.color = color.rgba(0, 0, 0, 0)
        self.lock_mouse(False)
        self.music.rock(False)
        self.sfx.play("chime", 0.9)
        record = ("Days survived:  %d        Time:  %s\n"
                  "Enemies defeated:  %d        Blocks built:  %d        Fabrics:  %d"
                  % (self.day, self.clock_text(), self.kills, len(self.blocks.cells), self.fabrics))
        set_text(self.hud.won_record, record)
        self.hud.show("won")

    def play_input(self, key):
        if (self.downed or self.giving_up > 0) and key != "escape":     # (co-op: down, waiting for help)
            return
        if key == "h":                           # co-op: revive your downed partner
            self.revive_partner()
            return
        if self.shop_open:                       # at the trader's counter: click to buy, F / Esc to leave
            if key in ("f", "escape", "e", "tab"):
                self.close_shop()
            return
        if self.inventory_open:
            if key in ("e", "escape", "tab"):
                self.close_inventory()
            elif key == "q":
                hovered = next((entry for entry, button, _ in self.hud.inv_entries if button.hovered), None)
                if hovered is None:
                    self.drop_item("blocks")
                elif hovered[0] == "block":
                    self.drop_item("blocks", hovered[1])
                else:
                    self.drop_item(hovered[1])
            elif key in SLOT_KEYS:
                self.press_slot(int(key) - 1)
            return
        if key == "escape":
            self.state = "pause"
            self.aiming = False
            self.hud.show("pause")
            self.lock_mouse(False)
            self.sfx.wind(0)
        elif key in SLOT_KEYS:
            self.press_slot(int(key) - 1)
        elif key == "f":
            if self.riding is not None:
                self.dismount()
            elif self.near_trader() is not None:
                self.open_shop(self.near_trader())
            elif self.nearest_bike() is not None:
                self.mount(self.nearest_bike())
            else:
                self.toggle_door()
        elif key == "e":
            self.open_inventory()
        elif key == "q":
            self.drop_item(self.held())
        elif key == "scroll down":
            self.select_slot((self.slot + 1) % len(SLOTS))
        elif key == "scroll up":
            self.select_slot((self.slot - 1) % len(SLOTS))
        elif key == "left mouse down":
            self.use_item()
        elif key == "right mouse down":
            if self.held() == "blocks":
                self.remove_block()
            elif self.held() == "door":
                self.pick_up_door()
            elif self.held() == "rifle":
                self.aiming = True
            elif self.held() == "bottle":
                self.feed_pet()
        elif key == "right mouse up":
            self.aiming = False
        elif key == "middle mouse down":
            self.toggle_waypoint()
        elif key == "l":
            self.torch_enabled = not self.torch_enabled
            self.sfx.play("click", 0.7)
            self.hud.say("Weapon flashlight %s" % ("on (it lights up at night)" if self.torch_enabled else "off"),
                         1.5)
        elif key == "r":
            self.reload()
        elif key == "space" and self.grounded:
            if self.riding is None:
                self.vy = 8.0
            else:                                  # horses and motorcycles leap high; a camel barely hops
                self.vy = 6.0 if self.riding.kind == "camel" else 11.5
                if self.riding.kind in BIKES:      # tuned springs launch a bike higher still
                    self.vy *= math.sqrt(1.0 + 0.3 * self.riding.tune["springs"])   # +30% height per level
        elif key == "g":
            if self.has_flare:
                self.fire_flare()
            else:
                self.hud.say("No rescue flare yet - survive until day %d and you'll find one." % FLARE_DAY, 2.5)
        elif key == "b":
            self.claim_bike()
            self.grounded = False
            self.sfx.play("jump", 0.5)

    # ---- compass waypoints ------------------------------------------------------------
    def aim_point(self, reach=400.0):
        """Where the crosshair meets the sand, a wall or a block (or your own feet if you're looking at the sky)."""
        origin = camera.world_position
        aim = camera.forward.normalized()
        t = 1.0
        while t < reach:
            q = origin + aim * t
            if self.world.terrain_height(q.x, q.z) > q.y or self.solid_point(q.x, q.y, q.z):
                q = origin + aim * max(0.0, t - 0.5)
                if abs(q.x) > LIMIT or abs(q.z) > LIMIT:
                    break
                return q.x, self.floor_at(q.x, q.z, q.y + 0.5, 0.2), q.z
            t += 1.0 if t < 60 else 2.5
        p = self.player                          # looking at the sky: mark the sand 120 m ahead instead
        flat = Vec3(aim.x, 0, aim.z).normalized() if Vec3(aim.x, 0, aim.z).length() > 1e-3 else Vec3(0, 0, 1)
        x, z = clamp(p.x + flat.x * 120, -LIMIT, LIMIT), clamp(p.z + flat.z * 120, -LIMIT, LIMIT)
        return x, self.world.ground(x, z), z

    def toggle_waypoint(self):
        """Middle mouse: drop a waypoint where you are looking.  Middle-click while looking straight at one
        (or standing on it) to remove it."""
        p = self.player
        for wp in self.waypoints:
            d = math.hypot(wp.x - p.x, wp.z - p.z)
            bearing = math.degrees(math.atan2(wp.x - p.x, wp.z - p.z))
            off = abs((bearing - p.rotation_y + 180) % 360 - 180)
            if d < 4.0 or (d > 4.0 and off < max(1.5, math.degrees(math.atan2(2.0, d)))):
                self.drop_waypoint(wp)
                self.sfx.play("swap", 0.6)
                self.hud.say("Waypoint removed.", 1.5)
                return
        if len(self.waypoints) >= MAX_WAYPOINTS:                  # make room: the oldest one goes
            self.drop_waypoint(self.waypoints[0])
        used = {wp.colour for wp in self.waypoints}
        colour = next(k for k in range(MAX_WAYPOINTS) if k not in used)
        x, y, z = self.aim_point()
        wp = Waypoint(x, y, z, colour, self.fx_root, self.hud.root, self.textures)
        self.waypoint_count += 1
        wp.net_id = "%s-wp%d" % (self.net_role or "solo", self.waypoint_count)
        self.waypoints.append(wp)
        self.net_send(self.waypoint_message(wp, self.world.biome))      # your partner sees it too
        self.sfx.play("chime", 0.5)
        self.hud.say("Waypoint placed %d m away - it stays on your compass. Middle-click it again to remove."
                     % round(math.hypot(x - p.x, z - p.z)), 2.5)

    def drop_waypoint(self, wp):
        wp.remove()
        self.waypoints.remove(wp)
        self.net_send({"t": "wp", "op": 0, "id": wp.net_id, "land": self.world.biome})

    @staticmethod
    def waypoint_message(wp, land):
        return {"t": "wp", "op": 1, "id": wp.net_id, "x": round(wp.x, 2), "y": round(wp.y, 2), "z": round(wp.z, 2),
                "land": land}

    def play_near(self, name, x, z, volume=0.8, reach=60.0):
        """Play a sound that happens somewhere in the world: quieter the further away it is."""
        d = math.hypot(x - self.player.x, z - self.player.z)
        if d < reach:
            self.sfx.play(name, volume * (1 - d / reach) ** 1.5 + 0.05)

    # ---- stolen motorcycles ----------------------------------------------------------
    def nearest_bike(self, reach=2.6):
        p = self.player
        best, best_d = None, reach
        for bike in self.bikes + self.world.mounts:          # motorcycles, horses - and the desert's camels
            d = math.hypot(bike.x - p.x, bike.z - p.z)
            if bike is not self.riding and d < best_d and abs(bike.y - p.y) < 1.5:
                best, best_d = bike, d
        return best

    def mount(self, bike):
        if self.carrier is not None:
            return
        p = self.player
        self.riding = bike
        bike.speed, bike.lean = 0.0, 0.0
        p.x, p.z = bike.x, bike.z
        p.rotation_y = bike.heading
        self.aiming = False
        if bike.kind in MOUNTS:
            self.sfx.play("rustle", 0.8)
            self.hud.say("You climb onto the %s (top speed %d m/s)     W: go   S: stop / back   A / D: steer   "
                         "Space: jump   F: get off" % (MOUNTS[bike.kind]["name"].lower(), bike.top), 4)
            return
        self.sfx.play("engine", 0.9)
        claim = "(your main bike)" if bike is self.main_bike else "B: make it your main bike"
        self.hud.say("%s (top speed %d m/s)     W: throttle   S: brake / reverse   A / D: steer   Space: hop   "
                     "F: get off   %s" % (BIKES[bike.kind]["name"], bike.top, claim), 4)

    def claim_bike(self):
        """B on (or next to) a motorcycle: it becomes your main bike - it never rides off with a gang, follows you
        between lands, and bike tuners can upgrade it."""
        bike = self.riding if self.riding is not None else self.nearest_bike(3.5)
        if bike is None or bike.kind not in BIKES:
            self.hud.say("Get on a motorcycle (or stand next to one) and press B to make it your main bike.", 2.5)
            return
        if bike is self.main_bike:
            self.hud.say("This is already your main bike.", 1.5)
            return
        if self.main_bike is not None:
            self.main_bike.mark(False)
            bike.tune = dict(self.main_bike.tune)          # the upgrades move over to the new bike
            bike.retune()
        self.main_bike = bike
        bike.mark(True)
        for gang in self.gangs:                            # it no longer belongs to the gang that left it
            if bike in gang["bikes"]:
                gang["bikes"].remove(bike)
        self.sfx.play("chime", 0.6)
        self.hud.say("The %s is your main bike now - it's yours to keep, and bike tuners can upgrade it."
                     % BIKES[bike.kind]["name"], 3)

    def dismount(self):
        bike = self.riding
        if bike is None:
            return
        self.riding = None
        p = self.player
        bike.speed, bike.lean = 0.0, 0.0
        bike.x, bike.y, bike.z = p.x, p.y, p.z
        bike.place(tilt=12)                      # parked, leaning on its kickstand (animals just stand)
        self.sfx.play("rustle" if bike.kind in MOUNTS else "kickstand", 0.7)
        rad = math.radians(bike.heading - 90)    # step off to the left side
        for d in (1.1, 0.0):
            x, z = p.x + math.sin(rad) * d, p.z + math.cos(rad) * d
            if not self.blocked(x, z, p.y, 0.32, 1.85):
                p.x, p.z = x, z
                break
        self.head.y = 1.75

    def ride(self, dt):
        """Throttle, brakes and steering for a stolen motorcycle. Returns this frame's ground step."""
        bike = self.riding
        throttle = held_keys["w"] - held_keys["s"]
        steer = held_keys["d"] - held_keys["a"]
        if throttle > 0:
            bike.speed = min(bike.top, bike.speed + (bike.accel if bike.speed >= 0 else 30.0) * dt)
        elif throttle < 0:
            bike.speed = max(-BIKE_REVERSE, bike.speed - (26.0 if bike.speed > 0 else 8.0) * dt)
        else:
            bike.speed -= math.copysign(min(abs(bike.speed), 6.0 * dt), bike.speed)     # rolls to a stop
        if not self.grounded:
            steer *= 0.3                         # little control in the air
        grip = clamp(abs(bike.speed) / 6.0, 0.0, 1.0) * (1.0 - 0.45 * abs(bike.speed) / bike.top)
        turn = steer * 95.0 * grip * dt * (1 if bike.speed >= 0 else -1)
        bike.heading += turn
        self.player.rotation_y += turn           # the view turns with the handlebars
        bike.lean += ((-steer * 22.0 * clamp(abs(bike.speed) / 12.0, 0, 1)) - bike.lean) * min(1.0, dt * 6)
        rad = math.radians(bike.heading)
        return Vec3(math.sin(rad), 0, math.cos(rad)) * (bike.speed * dt)

    def run_over(self, bike):
        """Riding into creatures at speed hurts them (and knocks them aside)."""
        if abs(bike.speed) < 9:
            return
        p = self.player
        for enemy in self.horde.active:
            if (enemy.dead or enemy.flying or enemy.hidden or enemy.kind == "worm"
                    or self.elapsed - enemy.bumped < 0.8):
                continue
            dx, dz = enemy.x - p.x, enemy.z - p.z
            reach = enemy.body + 0.8
            if dx * dx + dz * dz < reach * reach and abs(enemy.y - p.y) < 1.8:
                enemy.aware, enemy.bumped = True, self.elapsed
                hit = abs(bike.speed) / BIKE_MAX_SPEED * (2.0 if enemy.boss else 4.0)     # faster bikes hit harder
                d = math.hypot(dx, dz) or 1.0
                self.nudge(enemy, dx / d * 2.0, dz / d * 2.0)
                spray = Vec3(dx / d, 0.3, dz / d).normalized()
                self.particles.blood(enemy.centre(), spray, 14, 5)
                self.sfx.play("hit", 0.9)
                self.view_shake(0.15, 0.5)
                bike.speed *= 0.6 if enemy.boss or enemy.kind in ("beetle", "giant") else 0.85
                self.hit_enemy(enemy, hit, Vec3(dx / d, 0, dz / d))

    # ---- inventory and dropping things -------------------------------------------
    def open_inventory(self):
        self.sfx.play("rustle", 0.6)
        self.inventory_open = True
        self.aiming = False
        self.hud.inventory.enabled = True
        self.lock_mouse(False)
        for key, button, _ in self.hud.inv_entries:
            button.on_click = (lambda k=key: self.inventory_click(k))

    def close_inventory(self):
        if self.inventory_open:
            self.sfx.play("rustle", 0.4)
        self.inventory_open = False
        self.hud.inventory.enabled = False
        if self.state == "play":
            self.lock_mouse(True)

    def inventory_click(self, key):
        group, name = key
        if group == "block":
            self.block_kind = name
            self.set_build("block")
        elif name in ("door", "bed"):
            self.set_build(name)
        else:
            self.select_slot(SLOTS.index(name))
            self.sfx.play("click", 0.6)

    def add_blocks(self, amount):
        """Loot: about half sandstone, the rest a random mix of the other types."""
        kinds = list(BLOCK_TYPES)
        for k in range(amount):
            self.block_stock["sandstone" if k % 2 == 0 else random.choice(kinds)] += 1

    def drop_node(self, item, kind):
        holder = self.fx_root.attachNewNode("dropped")
        if item == "blocks":
            _, texture, tint = BLOCK_TYPES[kind]
            mb = MeshBuilder()
            mb.box((0, 0.3, 0), (0.55, 0.55, 0.55), tint, tile=0.55)
            mb.node(holder, self.blocks.textures[texture])
        elif item in ("door", "bed"):
            mb = MeshBuilder()
            if item == "door":
                mb.box((0, 0.5, 0), (0.6, 1.0, 0.1), (1, 1, 1), tile=0.6)
            else:
                mb.box((0, 0.15, 0), (1.0, 0.3, 0.5), (0.75, 0.18, 0.15))
                mb.box((-0.35, 0.33, 0), (0.25, 0.1, 0.4), (0.95, 0.92, 0.85))
            mb.node(holder, self.textures.planks if item == "door" else None)
        else:
            node = pickup_node({"flask": "water", "pistol": "ammo", "rifle": "ammo"}.get(item, "bottle"),
                               holder, self.textures)
            node.setScale(0.7)
        return holder

    def drop_item(self, item, kind=None):
        """Q: drop one of what you are holding (blocks, a sip, some ammo, a bottle, a door or a bed)."""
        kind = kind or self.block_kind
        amount = 0
        if item == "blade":
            self.hud.say("You keep your %s - it's your last line of defence." % BLADES[self.blade]["name"].lower(), 2)
            return
        if item == "blocks" and self.block_stock[kind] > 0:
            self.block_stock[kind] -= 1
            amount = 1
        elif item == "flask" and self.flask > 0:
            self.flask -= 1
            amount = 1
        elif item in WEAPONS:
            amount = min(self.ammo[item][1], 6 if item == "pistol" else 2)
            self.ammo[item][1] -= amount
        elif item == "bottle" and self.bottles > 0:
            self.bottles -= 1
            amount = 1
        elif item == "door" and self.door_count > 0:
            self.door_count -= 1
            amount = 1
        elif item == "bed" and self.bed_count > 0:
            self.bed_count -= 1
            amount = 1
        if amount <= 0:
            self.hud.say("Nothing to drop.", 1)
            return
        p = self.player
        ahead = Vec3(p.forward.x, 0, p.forward.z).normalized()
        x, z = p.x + ahead.x * 2.2, p.z + ahead.z * 2.2
        y = self.floor_at(x, z, p.y + 0.6, 0.2)
        drop = self.place_drop(item, kind, amount, x, y, z, 1.5)
        self.drop_count += 1
        drop.net_id = "%s%d" % (self.net_role or "solo", self.drop_count)
        self.net_send({"t": "drop", "id": drop.net_id, "item": item, "block": kind, "n": amount, "x": round(x, 2),
                       "y": round(y, 2), "z": round(z, 2), "land": self.world.biome})    # your partner sees it too
        self.sfx.play("place", 0.5)

    def place_drop(self, item, kind, amount, x, y, z, delay):
        node = self.drop_node(item, kind)
        node.setPos(x, y, z)
        drop = Pickup("item", node, x, y, z)
        drop.item, drop.block, drop.amount, drop.delay = item, kind, amount, delay
        self.drops.append(drop)
        return drop

    @staticmethod
    def _match_border():
        """After F11, drop the title bar in fullscreen and bring it back in a window."""
        window.borderless = window.fullscreen

    def held(self):
        """What is in your hands: the hotbar slot's item - or a door or a bed when the blocks slot builds one."""
        item = SLOTS[self.slot]
        if item == "blocks" and self.build != "block":
            return self.build
        return item

    def press_slot(self, index):
        """A number key: pick that hotbar slot. Pressing 1 again on the blocks slot switches between
        building blocks, doors and beds."""
        if index == 0 and self.slot == 0:
            self.set_build(BUILDS[(BUILDS.index(self.build) + 1) % len(BUILDS)])
        else:
            self.select_slot(index)

    def set_build(self, build):
        """What the blocks slot places: blocks, a door or a bed."""
        self.build = build
        self.select_slot(0)
        self.sfx.play("place", 0.5)
        if build == "door":
            self.hud.say("Building doors (%d left) - right click picks one back up" % self.door_count, 1.8)
        elif build == "bed":
            self.hud.say("Placing a bed (%d left) - sleep in it at night" % self.bed_count, 1.8)
        else:
            self.hud.say("Building with %s (%d left)" % (BLOCK_TYPES[self.block_kind][0],
                                                         self.block_stock[self.block_kind]), 1.5)

    def select_slot(self, index):
        if self.reloading > 0:
            self.reloading, self.reload_weapon = 0.0, None
        if self.state == "play" and index != self.slot:
            self.sfx.play("swap", 0.45)
        self.slot = index
        self.aiming = False
        self.view.select(self.held())
        self.hud.select(index)
        set_text(self.hud.hint, SLOT_HINTS[self.held()])

    def use_item(self):
        item = self.held()
        if item == "blocks":
            self.place_block()
        elif item == "door":
            self.place_door()
        elif item == "bed":
            self.sleep()
        elif item == "blade":
            self.slash()
        elif item in WEAPONS:
            self.shoot(item)
        elif self.cooldown > 0:
            return
        elif item == "flask":
            if self.flask <= 0:
                self.hud.say("Your flask is empty. Find an oasis to refill it.", 2)
            elif self.water >= 99:
                self.hud.say("You are not thirsty.", 1.5)
            else:
                self.flask -= 1
                self.water = min(100.0, self.water + 30)
                self.sunburn = max(0.0, self.sunburn - 8)          # cool water soothes the skin
                self.cooldown = 0.8
                self.sfx.play("drink", 0.7)
                self.view.motion(Vec3(-0.15, 0.12, -0.2), Vec3(-40, 20, 10), 0.8)
        elif item == "bottle":
            if self.bottles <= 0:
                self.hud.say("No healing bottles left. Loot them from ruins and fallen enemies.", 2.5)
            elif self.health >= 100 and self.regen <= 0:
                self.hud.say("You are already at full health.", 1.5)
            else:
                self.bottles -= 1
                self.regen += 45
                self.cooldown = 1.0
                self.sfx.play("gulp", 0.8)
                self.view.motion(Vec3(-0.15, 0.12, -0.2), Vec3(-45, 20, 10), 1.0)
                self.hud.say("Warm strength spreads through you... (+45 health over a few seconds)", 2.5)

    # ---- building ------------------------------------------------------------
    def block_target(self):
        """Returns (block you are looking at, empty cell in front of it) - either may be None."""
        origin = camera.world_position
        aim = camera.forward.normalized()
        previous = Blocks.cell_of(origin.x, origin.y, origin.z)
        t = 0.3
        while t <= REACH:
            p = origin + aim * t
            cell = Blocks.cell_of(p.x, p.y, p.z)
            if self.blocks.taken(cell):
                return cell, previous
            if p.y < self.world.ground(p.x, p.z) or self.world.solid_at(p.x, p.y, p.z):
                return None, previous
            previous = cell
            t += 0.1
        return None, None

    def cell_occupied(self, cell, include_player=True):
        """Is the player (optionally) or an enemy standing in this cell?"""
        x0, y0, z0 = cell[0] * BLOCK, cell[1] * BLOCK, cell[2] * BLOCK
        bodies = [(self.player.x, self.player.y, self.player.z, 0.32, 1.85)] if include_player else []
        bodies += [(e.x, e.y, e.z, e.radius, 1.5 * e.size) for e in self.horde.active
                   if not e.dead and e.kind != "worm"]
        for x, y, z, r, h in bodies:
            if (x + r > x0 and x - r < x0 + BLOCK and z + r > z0 and z - r < z0 + BLOCK
                    and y + h > y0 and y < y0 + BLOCK):
                return True
        return False

    def place_block(self):
        if self.cooldown > 0:
            return
        if self.block_stock[self.block_kind] <= 0:
            self.hud.say("No %s blocks left. Press E to pick another type." % BLOCK_TYPES[self.block_kind][0], 2)
            return
        _, cell = self.block_target()
        if cell is None or self.blocks.taken(cell) or self.cell_occupied(cell, include_player=False):
            return
        p = self.player
        lift = None
        if self.cell_occupied(cell):
            # building up: a block placed right under your feet pushes you up on top of it
            top = (cell[1] + 1) * BLOCK
            if not 0 < top - p.y <= BLOCK + 0.3:
                return
            lift = top
        self.blocks.add(cell, self.block_kind)
        if lift is not None:
            if self.blocked(p.x, p.z, lift + 0.02, 0.32, 1.85):     # no headroom - undo
                self.blocks.remove(cell)
                return
            p.y = lift
            self.vy = max(self.vy, 0.0)
            self.grounded = True
        self.blocks.rebuild()
        self.net_send({"t": "block", "op": 1, "c": list(cell), "k": self.block_kind, "land": self.world.biome})
        self.block_stock[self.block_kind] -= 1
        self.cooldown = 0.18
        self.sfx.play("place", 0.8)
        self.particles.dust(self.blocks.centre(cell) - Vec3(0, BLOCK * 0.45, 0), 5)
        self.view.motion(Vec3(0, -0.05, 0.08), Vec3(15, 0, 0), 0.3)

    def remove_block(self):
        cell, _ = self.block_target()
        if cell is None:
            return
        if cell in self.blocks.door_cells:
            self.hud.say("That's a door - pick it up with the door slot (6).", 2)
            return
        kind = self.blocks.remove(cell)
        if kind is None:
            return
        self.blocks.rebuild()
        self.net_send({"t": "block", "op": 0, "c": list(cell), "k": kind, "land": self.world.biome})
        self.block_stock[kind] += 1
        self.sfx.play("break", 0.7)
        self.particles.dust(self.blocks.centre(cell), 10)
        self.view.motion(Vec3(0, -0.05, 0.08), Vec3(15, 0, 0), 0.3)

    def door_spot(self):
        """Where a door would go: the empty cell you look at plus the ones above it, facing across your view."""
        _, cell = self.block_target()
        if cell is None:
            return None, None, False
        column = [(cell[0], cell[1] + k, cell[2]) for k in range(DOOR_HEIGHT)]
        along_x = abs(self.player.forward.z) >= abs(self.player.forward.x)
        ok = self.door_count > 0 and not any(self.blocks.taken(c) or self.cell_occupied(c) for c in column)
        return cell, along_x, ok

    def place_door(self):
        if self.cooldown > 0:
            return
        if self.door_count <= 0:
            self.hud.say("No doors left. Ruin chests sometimes hold one.", 2)
            return
        cell, along_x, ok = self.door_spot()
        if not ok:
            return
        self.blocks.add_door(cell, along_x)
        self.net_send({"t": "door", "op": 1, "c": list(cell), "ax": along_x, "land": self.world.biome})
        self.door_count -= 1
        self.cooldown = 0.3
        self.sfx.play("place", 0.8)
        self.particles.dust(self.blocks.centre(cell) - Vec3(0, BLOCK * 0.45, 0), 6)
        self.view.motion(Vec3(0, -0.05, 0.08), Vec3(15, 0, 0), 0.3)

    def pick_up_door(self):
        cell, _ = self.block_target()
        door = self.blocks.door_cells.get(cell) if cell is not None else None
        if door is None:
            return
        self.blocks.remove_door(door)
        self.net_send({"t": "door", "op": 0, "c": list(door.base), "land": self.world.biome})
        self.door_count += 1
        self.sfx.play("break", 0.6)
        self.particles.dust(self.blocks.centre(door.base), 8)

    def toggle_door(self):
        """E opens or shuts the door you are looking at (or the nearest one within reach)."""
        cell, _ = self.block_target()
        door = self.blocks.door_cells.get(cell) if cell is not None else None
        if door is None:
            p = self.player
            near = [(math.hypot(d.holder.getX() - p.x, d.holder.getZ() - p.z), d) for d in self.blocks.doors.values()]
            near = [entry for entry in near if entry[0] < 3.5]
            door = min(near, key=lambda pair: pair[0])[1] if near else None
        if door is None:
            return
        if door.open and any(self.cell_occupied(c) for c in door.cells):
            self.hud.say("Something is standing in the doorway.", 1.5)
            return
        door.open = not door.open
        self.sfx.play("creak", 0.8)

    @staticmethod
    def ghost_too_close(cell, cells_high=1):
        """Don't draw the placement outline when your head is inside (or right against) it."""
        cam = camera.world_position
        margin = 0.6
        x0, y0, z0 = cell[0] * BLOCK, cell[1] * BLOCK, cell[2] * BLOCK
        return (x0 - margin < cam.x < x0 + BLOCK + margin and z0 - margin < cam.z < z0 + BLOCK + margin
                and y0 - margin < cam.y < y0 + BLOCK * cells_high + margin)

    def update_ghost(self):
        item = self.held()
        if item == "door":
            hit, _ = self.block_target()
            cell, _, ok = self.door_spot()
            if cell is None or hit in self.blocks.door_cells or self.ghost_too_close(cell, DOOR_HEIGHT):
                set_visible(self.ghost, False)
                return
            self.ghost.setScale(1, DOOR_HEIGHT, 1)
            self.ghost.setPos(self.blocks.centre(cell) + Vec3(0, BLOCK * (DOOR_HEIGHT - 1) / 2, 0))
            self.ghost.setColorScale(*((0.5, 1, 0.5, 0.32) if ok else (1, 0.35, 0.3, 0.32)))
            set_visible(self.ghost, True)
            return
        if item != "blocks":
            set_visible(self.ghost, False)
            return
        _, cell = self.block_target()
        if cell is None or self.ghost_too_close(cell):
            set_visible(self.ghost, False)
            return
        ok = self.block_stock[self.block_kind] > 0 and not self.blocks.taken(cell) and not self.cell_occupied(cell)
        self.ghost.setScale(1, 1, 1)
        self.ghost.setPos(self.blocks.centre(cell))
        self.ghost.setColorScale(*((0.5, 1, 0.5, 0.32) if ok else (1, 0.35, 0.3, 0.32)))
        set_visible(self.ghost, True)

    # ---- shooting ---------------------------------------------------------------
    def reload(self):
        item = SLOTS[self.slot]
        if item not in WEAPONS or self.reloading > 0:
            return
        mag = self.ammo[item]
        if mag[0] >= WEAPONS[item]["mag"]:
            return
        if mag[1] <= 0:
            self.hud.say("No %s ammo left! Find ammo boxes." % item, 2)
            return
        self.reloading = WEAPONS[item]["reload"] * self.haste()
        self.reload_weapon = item
        self.aiming = False
        self.view.reload_gesture(self.reloading)
        self.sfx.play("reload", 0.7)
        invoke(self.sfx.play, "click", 0.6, delay=self.reloading * 0.85)    # snapped shut / bolt home

    def haste(self):
        """How long things take: adrenaline makes you shoot, slash and reload faster."""
        return BOOST_HASTE if self.boost > 0 else 1.0

    def start_boost(self):
        """Adrenaline: for a while you run, shoot and reload faster - with a guitar solo to match."""
        fresh = self.boost <= 0
        self.boost = BOOST_TIME
        self.sfx.play("horn", 0.6)
        self.hud.say("ADRENALINE!  Faster running, shooting and reloading for %d seconds!" % BOOST_TIME, 3)
        if fresh:
            self.music.rock(True)                  # the guitar kicks in right away

    def end_boost(self):
        self.boost = 0.0                          # (update_hud lets the rock music wind down)

    def shoot(self, item):
        weapon = WEAPONS[item]
        mag = self.ammo[item]
        if self.cooldown > 0 or self.reloading > 0:
            return
        if mag[0] <= 0:
            self.sfx.play("click", 0.6)
            self.cooldown = 0.25
            self.reload()
            return
        mag[0] -= 1
        self.cooldown = weapon["cooldown"] * self.haste()
        self.view.kick(weapon["kick"])
        self.sfx.play(item, 1.0)
        self.net_send({"t": "shot", "gun": item})           # your partner hears it from where you stand
        self.view_shake(0.1, 0.12 * weapon["kick"])
        origin = camera.world_position
        aim = camera.forward.normalized()
        muzzle = self.view.muzzle_world() + aim * 0.6       # let the smoke start just past the barrel
        self.particles.smoke(muzzle, 4 if item == "pistol" else 7, size=0.05, rise=0.5, life=1.1)
        target, best_t = None, weapon["range"]
        for enemy in self.horde.active:
            if enemy.dead or enemy.hidden:
                continue
            offset = enemy.centre() - origin
            t = offset.dot(aim)
            radius = enemy.hit_radius * enemy.size
            if 0 < t < best_t and offset.length_squared() - t * t < radius * radius:
                target, best_t = enemy, t
        balloon = None
        for candidate in self.world.balloon_list:
            if candidate.state != "floating":
                continue
            offset = candidate.centre() - origin
            t = offset.dot(aim)
            if 0 < t < best_t and offset.length_squared() - t * t < 5.3 ** 2:
                target, balloon, best_t = None, candidate, t
        t = 0.6                     # dunes and walls stop bullets
        while t < best_t:
            p = origin + aim * t
            if self.world.terrain_height(p.x, p.z) > p.y or self.solid_point(p.x, p.y, p.z):
                target, balloon, best_t = None, None, t
                break
            t += 0.5
        hit_point = origin + aim * best_t
        if balloon is not None:
            self.hit_balloon(balloon, weapon["damage"], hit_point)
        elif target is not None:
            target.aware = True                  # getting shot gives your position away
            damage = weapon["damage"]
            if target.humanoid and hit_point.y > target.y + 1.55 * target.size:
                damage *= 2                      # headshot
                self.hud.say("Headshot!", 1.0)
            killed = self.hit_enemy(target, damage, aim)
            self.particles.blood(hit_point, aim, 26 if killed else 12, 7 if killed else 5)
            self.hit_time = 0.25 if killed else 0.15
            self.sfx.play("hit", 0.9)
        elif best_t < weapon["range"]:
            self.particles.dust(hit_point, 4)
            if self.solid_point(hit_point.x, hit_point.y, hit_point.z) or random.random() < 0.3:
                self.play_near("ricochet", hit_point.x, hit_point.z, 0.5, 70)   # pings off stone, now and then sand
        if mag[0] == 0 and mag[1] > 0:
            invoke(self.reload, delay=0.35)

    def pick(self, slot, kind):
        """Start menu: choose one of the two options for a slot."""
        self.picks[slot] = kind
        self.hud.mark_loadout(self.picks)
        self.sfx.play("swap", 0.6)

    def begin(self):
        """Start menu -> play, with the guns and blade you picked."""
        if self.state != "title":
            return
        self.choose_gun("pistol", self.picks["pistol"])
        self.choose_gun("rifle", self.picks["rifle"])
        self.choose_blade(self.picks["blade"])
        self.choose_outfit(self.picks["outfit"])
        self.day_time = 0.3                       # the run starts in the morning
        self.apply_environment(0.0)
        self.head.y, self.head.rotation_x = 1.75, 0.0
        self.start()

    def choose_outfit(self, kind):
        """Dress your first-person arms and the body you see when you look down."""
        look = OUTFITS[kind]
        self.view.set_outfit(look)
        self.body.build(look)

    def choose_gun(self, slot, kind):
        """Put the picked gun in its hotbar slot: its stats, model, icon and a full magazine."""
        WEAPONS[slot] = self.modded(kind)
        self.view.set_gun(slot, kind)
        self.textures.icons[slot] = self.textures.icons[kind]
        self.hud.slot_icons[SLOTS.index(slot)].texture = self.textures.icons[kind]
        self.ammo[slot][0] = WEAPONS[slot]["mag"]

    def modded(self, kind):
        """A gun's stats with your attachments on it."""
        gun = dict(GUNS[kind])
        if "ext_mag" in self.mods:
            gun["mag"] = math.ceil(gun["mag"] * 1.5)
        if "barrel" in self.mods:
            gun["damage"] *= 1.3
            gun["range"] *= 1.3
        if "laser" in self.mods:
            gun["kick"] *= 0.5
        if "loader" in self.mods:
            gun["reload"] *= 0.6
        if "trigger" in self.mods:
            gun["cooldown"] *= 0.7
        return gun

    def fit_mod(self, mod):
        """Bolt a new attachment onto both your guns."""
        self.mods.add(mod)
        for slot in ("pistol", "rifle"):
            WEAPONS[slot] = self.modded(self.view.guns[slot])
        self.view.fit_mods(self.mods)

    def choose_blade(self, kind):
        """The melee weapon picked on the title screen: it sits in the last hotbar slot for the whole run."""
        self.blade = kind
        self.view.set_blade(kind)
        self.textures.icons["blade"] = self.textures.icons[kind]
        self.hud.slot_icons[SLOTS.index("blade")].texture = self.textures.icons[kind]

    def slash(self):
        """Swing your blade: it hits whatever is right in front of you (the cutlass can catch two at once)."""
        if self.cooldown > 0 or self.reloading > 0:
            return
        blade = BLADES[self.blade]
        self.cooldown = blade["cooldown"] * self.haste()
        self.view.swing()
        invoke(self.sfx.play, "slash", 0.8 if self.blade == "cutlass" else 0.6, delay=blade["hit_delay"] * 0.6)
        invoke(self.blade_hit, delay=blade["hit_delay"])         # damage lands when the blade actually swings

    def blade_hit(self):
        if self.state != "play" or SLOTS[self.slot] != "blade":
            return
        blade = BLADES[self.blade]
        origin = camera.world_position
        aim = camera.forward.normalized()
        reach_cos = math.cos(math.radians(blade["arc"]))
        targets = []
        for enemy in self.horde.active:
            if enemy.dead or enemy.hidden:
                continue
            offset = enemy.centre() - origin
            gap = offset.length() - enemy.hit_radius * enemy.size * 0.7     # measured to its skin, not its middle
            if gap > blade["reach"] or offset.length() < 1e-3:
                continue
            if offset.normalized().dot(aim) >= reach_cos or gap < 0.4:      # in front of you (or right on you)
                targets.append((gap, enemy))
        targets.sort(key=lambda pair: pair[0])
        for _, enemy in targets[:blade["targets"]]:
            if self.wall_between(enemy):
                continue
            enemy.aware = True
            push = enemy.centre() - origin
            push = Vec3(push.x, 0, push.z).normalized() if Vec3(push.x, 0, push.z).length() > 1e-3 else aim
            killed = self.hit_enemy(enemy, blade["damage"], aim)
            self.particles.blood(enemy.centre(), push, 22 if killed else 12, 5)
            self.sfx.play("hit", 1.0)
            self.hit_time = 0.25 if killed else 0.15
            if not enemy.boss and not enemy.flying and not self.guest():  # knocked back a step
                self.nudge(enemy, push.x * 0.9, push.z * 0.9)

    def on_kill(self, enemy, aim):
        self.kills += 1
        self.sfx.play("grunt" if enemy.humanoid else "death", 0.8)
        floor = self.world.ground(enemy.x, enemy.z)
        self.particles.blood(enemy.centre(), aim * 0.4, 30, 6)
        self.particles.splat(enemy.x, floor, enemy.z, 2.6 * enemy.size)
        roll = random.random()
        kind = ("ammo" if roll < 0.12 else "water" if roll < 0.22 else "bottle" if roll < 0.25
                else "boost" if roll < 0.31 else None)
        if enemy.kind == "giant" and roll < 0.5:
            kind = "bottle"
        if enemy is self.carrier:
            self.carrier = None
            self.fall_cause = "Fell from the sky after killing the giant vulture"
            self.hud.say("The giant vulture is dead - and you are falling!", 3)
        elif enemy.kind == "roc":
            self.hud.say("You shot down the giant vulture!", 3)
        if enemy.kind in RIDERS and enemy.bike_node is not None:     # the rider falls; the bike (or horse) stays
            set_visible(enemy.bike_node, False)
            parked = [b for b in self.bikes if b is not self.riding and b is not self.main_bike]
            if len(parked) >= 6:                 # don't let abandoned bikes pile up forever
                parked[0].remove()
                self.bikes.remove(parked[0])
            bike = make_mount(self.fx_root, enemy.x, floor, enemy.z, enemy.rotation_y, enemy.bike_kind)
            self.bikes.append(bike)
            for gang in self.gangs:              # the bike leaves with its gang when their minute is up
                if gang["riders"] is enemy.gang:
                    gang["bikes"].append(bike)
            if self.riding is None:
                if bike.kind in MOUNTS:
                    what = "horse"
                elif bike.kind == "bike":
                    what = "motorcycle"
                else:
                    what = "%s - a fast one" % BIKES[bike.kind]["name"]
                self.hud.say("The rider is down - walk to the %s and press F to ride it!" % what, 3)
        if enemy.boss:
            if enemy.camp is not None:
                enemy.camp.boss_dead, enemy.camp.boss_enemy = True, None
            self.boss_heard = None
            self.sfx.play("death", 1.0)
            self.bed_count += 1
            self.hud.say("%s has fallen! It dropped supplies and a bed (slot 7)." % BOSS_NAMES[enemy.kind], 4)
            for k, item in enumerate(("bottle", "bottle", "ammo", "ammo", "water", "boost")):
                a = k / 6 * 2 * math.pi
                x, z = enemy.x + math.cos(a) * 1.6, enemy.z + math.sin(a) * 1.6
                y = self.floor_at(x, z, enemy.y + 1.0, 0.3) + 0.6
                node = pickup_node(item, self.fx_root, self.textures)
                node.setPos(x, y, z)
                self.drops.append(Pickup(item, node, x, y, z))
            kind = None
        if kind:
            node = pickup_node(kind, self.fx_root, self.textures)
            node.setPos(enemy.x, floor + 0.6, enemy.z)
            self.drops.append(Pickup(kind, node, enemy.x, floor + 0.6, enemy.z))
        if random.random() < (0.45 if enemy.humanoid else 0.2) or enemy.boss:     # fabrics: the traders' money
            fx, fz = enemy.x + random.uniform(-0.9, 0.9), enemy.z + random.uniform(-0.9, 0.9)
            fy = self.floor_at(fx, fz, floor + 1.0, 0.2) + 0.6
            node = pickup_node("fabric", self.fx_root, self.textures)
            node.setPos(fx, fy, fz)
            self.drops.append(Pickup("fabric", node, fx, fy, fz))

    # ---- main loop -------------------------------------------------------------
    def update_torch(self, dt):
        """The weapon flashlight: on by itself at night while you hold the revolver or rifle (L turns it off)."""
        wanted = (self.state == "play" and self.torch_enabled and SLOTS[self.slot] in ("pistol", "rifle")
                  and self.daylight < 0.5)
        self.torch_level = clamp(self.torch_level + (dt if wanted else -dt) * 5.0, 0.0, 1.0)
        self.view.torch_on(self.torch_level > 0.5)
        if self.torch_level <= 0.0:
            if self.torch_shown:
                self.torch_shown = False
                set_visible(self.beam, False)
                scene.setShaderInput("flash_power", 0.0)
            return
        self.torch_shown = True
        aim = camera.forward.normalized()
        slot = SLOTS[self.slot] if SLOTS[self.slot] in self.view.torches else "pistol"
        lens = self.view.torches[slot][1]                    # the light comes out of the torch on the barrel
        origin = Vec3(*lens.getPos(scene))
        dark = clamp((0.6 - self.daylight) / 0.4, 0.0, 1.0)       # brighter the darker it gets
        scene.setShaderInput("flash_pos", origin)
        scene.setShaderInput("flash_dir", aim)
        scene.setShaderInput("flash_power", 1.25 * self.torch_level * dark)
        self.beam.setPos(origin + aim * 0.05)
        self.beam.lookAt(origin + aim * 10)
        self.beam.setAlphaScale(self.torch_level * dark * (1 - 0.7 * self.storm.strength))
        set_visible(self.beam, True)

    def frame(self):
        dt = min(CLOCK.getDt(), 0.05)
        if SETTINGS["fps"]:
            self.show_performance(CLOCK.getDt())
        self.music.tick(dt)
        self.update_torch(dt)
        self.animate_world(dt)
        self.quiet_clock -= dt
        if self.quiet_clock <= 0:
            self.quiet_clock = 2.0
            quiet_entities()
        if self.state in ("title", "dead", "won"):
            self.hud.animate_menu(dt, window.aspect_ratio)
        world_shown = self.state != "title"      # the menus hide the game: it isn't drawn until you set out
        if world_shown != self.world_shown:
            self.world_shown = world_shown
            self.app.camNode.setActive(world_shown)
        if self.state == "title":
            self.player.rotation_y += dt * 3
            self.world.stream(self.player.x, self.player.z, 0, slice_time=0.006)   # fill in the far ground
            if self.lobby_mode is not None:
                self.lobby_tick()
            return
        if self.state == "rescue":               # the helicopter is coming: a little film plays
            self.rescue_tick(dt)
            return
        if self.state == "pause" and self.net is not None:
            self.net_tick(dt)                    # (co-op: keep the link alive while one of you is paused)
        if self.state != "play":
            return
        self.elapsed += dt
        self.net_tick(dt)
        guest = self.guest()
        # new ground is built a few milliseconds per frame (skipped for a moment after a slow frame)
        self.stream_clock -= dt
        self.world.stream(self.player.x, self.player.z, 0, slice_time=0.0 if self.stream_clock > 0 else STREAM_SLICE)
        yaw = self.player.rotation_y
        if self.downed:                          # (co-op) lying in the sand until your partner revives you
            self.down_tick(dt)
        elif self.giving_up > 0:                 # sinking into the sand (DIE on the Esc menu)
            self.give_up_tick(dt)
        else:
            self.move(dt)
            self.check_edge()
            self.partner_down_hint(dt)
        walking = self.riding is None and self.grounded and any(held_keys[k] for k in "wasd")
        if walking:
            pace = 1.5 if self.sprinting else 1.0
        else:
            pace = 0.3 if self.riding is not None and abs(self.riding.speed) > 1 else 0.0
        self.view.sway(dt, pace * (1 - 0.8 * self.zoom), (self.player.rotation_y - yaw) / max(dt, 1e-3))
        p = self.player
        seat = self.riding.seat if self.riding is not None else 0.0       # higher up on a horse or camel
        self.body.update(dt, (p.x, p.y + seat - 0.7 * self.crouch, p.z), p.rotation_y, pace if walking else 0.0,
                         self.riding is not None)
        self.survival(dt)
        self.mirage_tick(dt)
        self.flare_check()
        self.weather(dt)
        if not guest:                            # (a co-op guest gets its storms and creatures from the host)
            self.hazards(dt)
        self.env_clock -= dt
        if self.env_clock <= 0:
            self.env_clock = 0.1
            self.apply_environment(self.storm.strength)
        if guest:
            self.mirror_creatures(dt)
        else:
            self.spawn_enemies(dt)
            self.wake_camps()
            self.enemies(dt)
        self.show_partner(dt)
        self.camp_people(dt)
        self.bar_life(dt)
        self.market_life(dt)
        self.buddy_life(dt)
        self.camel_life(dt)
        self.pet_life(dt)
        self.ground_shadows()
        if not guest:
            self.gang_clock(dt)
        if self.boost > 0:
            self.boost -= dt
            if self.boost <= 0:
                self.end_boost()
                self.hud.say("The adrenaline wears off.", 2)
        self.traps(dt)
        self.blocks.animate_doors(dt)
        if self.blocks.dirty:            # walls chewed by beetles show their cracks
            self.blocks.rebuild()
        if self.state == "play":         # skip the rest if we died this frame
            self.items(dt)
            self.interact(dt)
            self.particles.update(dt, self.particle_ground)
            self.update_hud(dt)

    def particle_ground(self, x, z):
        return self.world.terrain_height(x, z)

    # ---- temple traps and cave dwellers ------------------------------------------
    def traps(self, dt):
        p = self.player
        for trap in self.world.traps:
            x0, x1, z0, z1 = trap.bounds
            if not trap.fired and x0 <= p.x <= x1 and z0 <= p.z <= z1 and abs(p.y - trap.y) < 0.4:
                trap.fired, trap.volleys, trap.clock = True, 3, 0.25
                trap.plate.setY(-0.05)
                self.sfx.play("click", 1.0)
                self.hud.say("*click* - a pressure plate! Darts fly from the walls!", 2.5)
            if trap.volleys > 0:
                trap.clock -= dt
                if trap.clock <= 0:
                    trap.volleys -= 1
                    trap.clock = 0.4
                    self.sfx.play("slash", 0.9)
                    target = Vec3(p.x, p.y + 1.1, p.z)
                    for origin in random.sample(trap.origins, 6):
                        self.fire_dart(origin, target)
        chest = Vec3(p.x, p.y + 1.0, p.z)
        for dart in self.darts[:]:
            node, pos, vel, life, damage, cause, message = dart[:7]    # an 8th entry marks "already whizzed"
            life -= dt
            start, pos = pos, pos + vel * dt
            node.setPos(pos)
            dart[1], dart[3] = pos, life
            seg = pos - start                        # closest point of this frame's flight to your body
            k = clamp((chest - start).dot(seg) / (seg.length_squared() or 1e-6), 0.0, 1.0)
            miss = (start + seg * k - chest).length()
            if miss < 0.65 and self.invulnerable <= 0:
                self.invulnerable = 0.3
                if not self.attacked(damage, cause, message):
                    node.removeNode()                # it glances off harmlessly
                    self.darts.remove(dart)
                    continue
                self.particles.blood(pos, vel.normalized(), 6, 3)
                self.sfx.play("arrow_hit", 0.8)
                node.removeNode()
                self.darts.remove(dart)
                continue
            buddy = self.partner_spot()
            if buddy is not None and self.partner_invul <= 0:      # co-op: it can hit your partner too
                body = Vec3(buddy[0], buddy[1] + 1.0, buddy[2])
                k = clamp((body - start).dot(seg) / (seg.length_squared() or 1e-6), 0.0, 1.0)
                if (start + seg * k - body).length() < 0.65:
                    self.partner_invul = 0.3
                    self.proxy = True
                    self.attacked(damage, cause, message)
                    self.proxy = False
                    node.removeNode()
                    self.darts.remove(dart)
                    continue
            if miss < 3.0 and len(dart) < 8:             # it flew right past your ear
                dart.append(True)
                self.sfx.play("whizz", 0.55)
            if self.solid_point(pos.x, pos.y, pos.z) or self.world.terrain_height(pos.x, pos.z) > pos.y:
                self.play_near("arrow_hit", pos.x, pos.z, 0.7, 40)     # thunk - it sticks where it hit
                self.particles.dust(pos, 3)
                self.stuck.append([node, 8.0])
                self.darts.remove(dart)
            elif life <= 0:
                node.removeNode()
                self.darts.remove(dart)
        for item in self.stuck[:]:                       # stuck arrows fade away after a while
            item[1] -= dt
            if item[1] <= 0:
                item[0].removeNode()
                self.stuck.remove(item)

    def fire_dart(self, origin, target, damage=18, cause="Struck down by a temple dart trap", message=None,
                  speed=30.0, life=1.5, arrow=False):
        aim = (target - origin).normalized()
        mb = MeshBuilder()
        if arrow:                                # a longer shaft with white fletching
            mb.tube((0, 0, -0.45), (0, 0, 0.3), 0.015, 0.015, (0.5, 0.36, 0.2), 4)
            mb.tube((0, 0, 0.3), (0, 0, 0.4), 0.03, 0.0, (0.3, 0.3, 0.32), 4)
            mb.tube((0, 0, -0.48), (0, 0, -0.34), 0.045, 0.02, (0.95, 0.93, 0.88), 4)
        else:
            mb.tube((0, 0, -0.25), (0, 0, 0.2), 0.02, 0.0, (0.25, 0.2, 0.15), 5)
            mb.tube((0, 0, -0.3), (0, 0, -0.22), 0.05, 0.02, (0.8, 0.2, 0.15), 5)       # feathered tail
        node = mb.node(self.fx_root)
        node.setPos(origin)
        node.lookAt(origin + aim)
        self.darts.append([node, Vec3(origin), aim * speed, life, damage, cause, message])

    def wake_camps(self):
        """Cave dwellers appear the first time you come near their cave."""
        p = self.player
        for camp in self.world.camps:
            if math.hypot(p.x - camp.x, p.z - camp.z) > 70:
                continue
            if camp.boss and not camp.boss_dead and camp.boss_enemy is None:
                boss = self.horde.take(camp.boss)
                if boss is not None:
                    spot = camp.boss_spot
                    boss.spawn(spot.x, self.floor_at(spot.x, spot.z, spot.y + 0.5, 0.3), spot.z)
                    boss.camp = camp
                    camp.boss_enemy = boss
            if camp.spawned:
                continue
            camp.spawned = True
            group = []
            for kind, spot, perched in zip(camp.kinds, camp.spots, camp.perched):
                enemy = self.horde.take(kind)
                if enemy is None:
                    continue
                enemy.spawn(spot.x, self.floor_at(spot.x, spot.z, spot.y + 0.5, 0.3), spot.z)
                enemy.home_x, enemy.home_z = spot.x, spot.z
                enemy.perched = perched
                if camp.together:
                    enemy.gang = group
                    group.append(enemy)

    # ---- tornadoes, fire tornadoes and the giant night vulture ------------------------------
    def night_id(self):
        """Which night it is (a night runs past midnight, so it covers two days on the counter), or None by day."""
        if self.daylight >= 0.5:
            return None
        return self.day if self.day_time > 0.5 else self.day - 1

    def hazards(self, dt):
        p = self.player
        self.twister_clock -= dt
        if self.twister_clock <= 0:
            self.twister_clock = random.uniform(80, 140)
            idle = [t for t in self.twisters if not t.active]
            if idle:
                twister = random.choice(idle)
                a = random.uniform(0, 2 * math.pi)
                x, z = p.x + math.cos(a) * 85, p.z + math.sin(a) * 85
                twister.start(x, z, math.atan2(p.x - x, p.z - z))
                self.hud.say("A FIRENADO is coming - stay away from the flames!" if twister.fire else
                             "A tornado is tearing across the land - get away or get inside!", 4)
        near = 0.0
        for twister in self.twisters:
            if not twister.active:
                continue
            twister.update(dt, p.x, p.z, self.world.terrain_height)
            dx, dz = p.x - twister.x, p.z - twister.z
            d = math.hypot(dx, dz)
            near = max(near, 1 - d / 70)
            if twister.fire and random.random() < dt * 14:      # flames and smoke licking off the column
                y = self.world.terrain_height(twister.x, twister.z) + random.uniform(0.5, 20)
                self.particles.smoke(Vec3(twister.x, y, twister.z), 2, (1.0, 0.45, 0.12), 0.6, 4.0, 1.0)
            elif random.random() < dt * 8:
                self.particles.dust(Vec3(twister.x, self.world.terrain_height(twister.x, twister.z), twister.z), 3)
            self.twister_creatures(twister, dt)
            if self.at_home or d > (8.0 if twister.fire else 7.0):       # it roars past your home harmlessly
                continue
            d = max(d, 0.5)
            out_x, out_z = dx / d, dz / d
            if twister.fire:
                self.burning = 4.0
                self.sunburn = min(100.0, self.sunburn + 12 * dt)
                self.health -= 14 * dt
                self.death_cause = "Burned alive by a firenado"
                self.hurt_flash = max(self.hurt_flash, 0.3)
                self.push += Vec3(out_x, 0, out_z) * (20 * dt)
                if twister.hit_cool <= 0:
                    twister.hit_cool = 1.0
                    self.hud.say("You're on fire!", 1.2)
                    self.sfx.play("hurt", 0.8)
            else:                                  # whirled around, lifted and flung out
                self.push = Vec3(-out_z * 16 + out_x * 7, 0, out_x * 16 + out_z * 7)
                self.vy = max(self.vy, 11.0)
                self.grounded = False
                self.fall_cause = "Flung across the desert by a tornado"
                if twister.hit_cool <= 0:
                    twister.hit_cool = 1.2
                    self.damage(10, "Torn apart by a tornado")
                    self.hud.say("The tornado throws you into the air!", 1.5)
        if self.storm.strength < near:
            self.sfx.wind(0.9 * near)
        self.fire_clock -= dt
        fire_near = max([1 - math.hypot(p.x - t.x, p.z - t.z) / 40 for t in self.twisters if t.active and t.fire]
                        + [0.0])
        if (self.burning > 0 or fire_near > 0) and self.fire_clock <= 0:     # flames crackle and roar
            self.fire_clock = 0.7
            self.sfx.play("fire", 0.9 if self.burning > 0 else 0.8 * fire_near)
        if self.burning > 0:                       # still on fire for a few seconds after leaving
            self.burning -= dt
            if self.at_home:                      # made it home: the flames are put out
                self.burning = 0.0
            self.health -= 5 * dt
            if self.death_cause != "Burned alive by a firenado":
                self.death_cause = "Burned to death"
            if random.random() < dt * 10:
                self.particles.smoke(Vec3(p.x, p.y + 1.0, p.z), 1, (1.0, 0.5, 0.15), 0.35, 1.5, 0.7)
            if self.health <= 0:
                self.die()
        if not self.at_home and self.elapsed > 40 and not self.world.empty:   # sandworms hunt on open sand
            self.worm_clock -= dt
        if self.worm_clock <= 0:
            self.worm_clock = random.uniform(*WORM_GAP)
            worm = self.horde.take("worm")
            if worm is not None:
                a = random.uniform(0, 2 * math.pi)
                x, z = p.x + math.cos(a) * 35, p.z + math.sin(a) * 35
                worm.spawn(x, self.world.terrain_height(x, z), z)
                worm.phase, worm.phase_time, worm.breaches = "lurk", 0.0, 0
                worm.hidden = True
                set_visible(worm, False)
        night = self.night_id()
        if night is not None and night != self.roc_night and (self.day_time > 0.8 or self.day_time < 0.2):
            roc = self.horde.take("roc")
            if roc is not None:
                self.roc_night = night
                a = random.uniform(0, 2 * math.pi)
                x, z = p.x + math.cos(a) * 110, p.z + math.sin(a) * 110
                roc.spawn(x, self.world.ground(x, z) + 40, z)
                roc.phase, roc.phase_time, roc.aware = "circle", 0.0, True
                self.sfx.play("screech", 1.0)
                self.hud.say("A huge shadow crosses the moon... the GIANT VULTURE hunts tonight. Stay under a roof!", 5)

    def twister_creatures(self, twister, dt):
        """Tornadoes hurl creatures through the air; firenadoes set them alight."""
        for enemy in self.horde.active[:]:
            if enemy.dead or enemy.flying or enemy.hidden or enemy.kind == "worm" or enemy.toss is not None:
                continue
            ex, ez = enemy.x - twister.x, enemy.z - twister.z
            d = math.hypot(ex, ez)
            if d > (8.0 if twister.fire else 7.0) + enemy.radius:
                continue
            d = max(d, 0.5)
            out_x, out_z = ex / d, ez / d
            if twister.fire:
                if random.random() < dt * 6:
                    self.particles.smoke(enemy.centre(), 1, (1.0, 0.5, 0.15), 0.4, 1.5, 0.7)
                if enemy.hurt(3.0 * dt):
                    self.on_kill(enemy, Vec3(0, 1, 0))
            else:
                lift = 7.0 if enemy.boss else 14.0
                enemy.toss = Vec3(-out_z * 15 + out_x * 8, lift, out_x * 15 + out_z * 8) * (0.5 if enemy.boss else 1)
                enemy.aware = True

    def roc(self, enemy, dt):
        """Circles high above, dives at you in the open, carries you up into the sky - then lets go."""
        p = self.player
        enemy.phase_time += dt
        pos = Vec3(enemy.x, enemy.y, enemy.z)
        speed = enemy.speed
        if enemy.phase in ("circle", "dive") and self.daylight > 0.55:
            enemy.phase = "leave"
        if enemy.phase == "circle":
            enemy.orbit += dt * 0.35
            goal = Vec3(p.x + math.cos(enemy.orbit) * 30, p.y + 30, p.z + math.sin(enemy.orbit) * 30)
            if enemy.phase_time > 8 and (goal - pos).length() < 25:
                if self.at_home:
                    enemy.phase_time = 5.0          # can't reach you - keep circling and wait
                else:
                    enemy.phase, enemy.phase_time = "dive", 0.0
                    self.sfx.play("screech", 1.0)
                    self.hud.say("The giant vulture dives at you! Get under a roof!", 2.5)
        elif enemy.phase == "dive":
            goal = Vec3(p.x, p.y + 3.5, p.z)
            speed = 26.0
            if self.at_home or enemy.phase_time > 7:
                enemy.phase, enemy.phase_time = "circle", 0.0
            elif (goal - pos).length() < 3.0 and self.state == "play":
                enemy.phase, enemy.phase_time = "carry", 0.0
                enemy.heading = random.uniform(0, 2 * math.pi)
                self.carrier = enemy
                self.damage(8, DEATH_CAUSES["roc"])
                self.hud.say("The giant vulture grabs you! Shoot it to break free!", 3)
        elif enemy.phase == "carry":
            ground = self.world.terrain_height(enemy.x, enemy.z)
            climb = 9.0 if enemy.y - ground < 28 else 0.0
            enemy.position = pos + Vec3(math.sin(enemy.heading) * 9, climb, math.cos(enemy.heading) * 9) * dt
            enemy.x, enemy.z = clamp(enemy.x, -LIMIT, LIMIT), clamp(enemy.z, -LIMIT, LIMIT)
            enemy.rotation_y = math.degrees(enemy.heading)
            enemy.animate_body(9)
            if self.carrier is enemy:
                p.position = (enemy.x, enemy.y - 4.0, enemy.z)
                if enemy.phase_time > 4.5:          # ...then it releases you
                    self.carrier = None
                    self.vy = -2.0
                    self.fall_cause = DEATH_CAUSES["roc"]
                    self.sfx.play("screech", 0.9)
                    self.hud.say("It lets go!", 2)
                    enemy.phase, enemy.phase_time = "leave", 0.0      # one victim a night is enough
            else:
                enemy.phase, enemy.phase_time = "circle", 0.0
            return
        else:                                        # dawn: fly away for good
            goal = pos + Vec3(math.sin(enemy.orbit), 0.4, math.cos(enemy.orbit)) * 50
        gap = goal - pos
        step = min(gap.length(), speed * dt)
        if step > 1e-3:
            enemy.position = pos + gap.normalized() * step
            target_yaw = math.degrees(math.atan2(gap.x, gap.z))
            turn = (target_yaw - enemy.rotation_y + 180) % 360 - 180
            enemy.rotation_y += turn * min(1.0, dt * 3)
        enemy.rotation_z = -20 if enemy.phase == "circle" else 0
        enemy.animate_body(2.5 if enemy.phase == "dive" else 5)
        if enemy.phase == "leave" and enemy.phase_time > 20:
            self.horde.release(enemy)

    def sleep(self):
        if self.cooldown > 0:
            return
        if self.bed_count <= 0:
            self.hud.say("You have no bed. Defeat a boss to win one.", 2.5)
            return
        if self.night_id() is None:
            self.hud.say("You can only sleep at night.", 2)
            return
        p = self.player
        if self.carrier is not None or any(e.aware and not e.dead and math.hypot(e.x - p.x, e.z - p.z) < 30
                                           for e in self.horde.active):
            self.hud.say("You can't sleep with enemies nearby!", 2)
            return
        self.cooldown = 1.0
        self.bed_count -= 1
        if self.day_time > 0.5:
            self.day += 1
        self.day_time = 0.27
        for enemy in list(self.horde.active):
            if enemy.kind in ("roc", "ghoul") or (enemy.aware and not enemy.boss):
                self.horde.release(enemy)
        self.water = max(10.0, self.water - 20)
        self.sleep_fade = 3.0
        invoke(self.sfx.play, "dawn", 0.7, delay=1.2)       # you wake to birdsong
        self.apply_environment(self.storm.strength)
        self.particles.smoke(Vec3(p.x, p.y + 0.4, p.z), 10, (0.7, 0.6, 0.5), 0.4, 1.0, 1.6)
        self.sfx.play("break", 0.7)
        self.hud.say("You sleep through the night... Day %d. Your bed fell apart." % self.day, 4)

    def look(self):
        win = self.app.win
        if not self.mouse_locked or not win.getProperties().getForeground():
            self.mouse_skip = 2
            return
        pointer = win.getPointer(0)
        if not pointer.getInWindow():
            self.mouse_skip = 2
            return
        x, y = pointer.getX(), pointer.getY()
        if self.mouse_skip > 0:
            self.mouse_skip -= 1
        else:       # only real movement since last frame turns the view - never a leftover offset
            sens = MOUSE_SENS * SETTINGS["mouse"] * self.fov / 78
            flip = -1 if SETTINGS["invert"] else 1
            self.player.rotation_y += (x - self.last_pointer[0]) * sens
            self.head.rotation_x = clamp(self.head.rotation_x + (y - self.last_pointer[1]) * sens * flip, -85, 85)
        cx, cy = win.getXSize() // 2, win.getYSize() // 2
        self.last_pointer = (cx, cy) if win.movePointer(0, cx, cy) else (x, y)

    def move(self, dt):
        self.look()
        p = self.player
        if self.carrier is not None:            # dangling from the giant vulture's talons
            if self.riding is not None:
                self.dismount()
            self.vy, self.grounded = 0.0, False
            self.indoors = self.roofed = self.sheltered = False
            return
        w = self.world
        blocks = self.blocks
        bike = self.riding
        if bike is not None:
            step = self.ride(dt)
            walking, self.sprinting, self.crouch = False, False, 0.0
        else:
            fwd = Vec3(p.forward.x, 0, p.forward.z).normalized()
            right = Vec3(p.right.x, 0, p.right.z).normalized()
            step = fwd * (held_keys["w"] - held_keys["s"]) + right * (held_keys["d"] - held_keys["a"])
            walking = step.length() > 0
            want = 1.0 if self.ctrl_held() else 0.0
            if want == 0 and self.crouch > 0.3 and self.solid_point(p.x, p.y + 1.95, p.z):
                want = 1.0                       # no room to stand up under this roof
            self.crouch += clamp(want - self.crouch, -dt * 6, dt * 6)
            self.sprinting = bool(held_keys["shift"]) and walking and self.zoom < 0.3 and self.crouch < 0.5
            if walking:
                pace = 11.0 if self.sprinting else 7.0 * (1 - 0.5 * self.zoom) * (1 - 0.55 * self.crouch)
                step = step.normalized() * pace * dt
                if self.boost > 0:
                    step *= BOOST_SPEED
        body = 0.32 if bike is None else 0.45
        feet = p.y
        self.sheltered = self.solid_point(p.x - self.storm.wind.x * 1.6, feet + 1.0, p.z - self.storm.wind.z * 1.6)
        self.indoors = w.covered(p.x, feet + 1.9, p.z)
        self.roofed = self.indoors or any(blocks.solid(p.x, feet + 2.3 + k * BLOCK, p.z) for k in range(3))
        self.home_check(dt)
        if self.at_home:
            self.sheltered = True                # the storm's wind can't push you around at home
        if not self.sheltered and not self.indoors:
            step += self.storm.wind * (2.4 * self.storm.strength * dt)
        step += self.push * dt
        self.push *= max(0.0, 1 - 1.5 * dt)
        nx, nz = w.push_out(p.x + step.x, p.z + step.z, 0.45 if bike is None else 0.6)
        for fx, fz in ((nx, nz), (nx, p.z), (p.x, nz), (p.x, p.z)):
            if not self.blocked(fx, fz, feet, body, 1.85 - 0.75 * self.crouch):
                nx, nz = fx, fz
                break
        if bike is not None:
            wanted = math.hypot(step.x, step.z)
            moved = math.hypot(nx - p.x, nz - p.z)
            if wanted > 1e-4 and moved < wanted * 0.5:        # rode into a wall, rock or cactus
                # damage grows with speed (gently at first) and with how head-on the hit was:
                # about 3 at 18 m/s, 8 at 28 m/s (flat out on the red bike), 25 at 47 m/s (Night Phantom)
                impact = 1.0 - moved / wanted                  # 1 = dead stop, 0.5 = a glancing scrape
                speed = abs(bike.speed)
                hurt = 0.0135 * max(0.0, speed - 4) ** 2 * impact if speed > 12 else 0.0
                hurt *= 1.0 - 0.3 * getattr(bike, "tune", {}).get("frame", 0)   # a reinforced frame soaks it up
                if hurt >= 1.0:
                    self.damage(hurt, "Crashed a stolen motorcycle")
                    self.hud.say("CRASH!" if hurt > 8 else "Bump!", 1.2)
                    self.particles.dust(Vec3(p.x, feet + 0.4, p.z), int(4 + hurt))
                    self.sfx.play("break", min(1.0, 0.4 + hurt / 25))
                bike.speed *= 0.2 if moved < wanted * 0.1 else 0.6
        p.x = clamp(nx, -LIMIT, LIMIT)
        p.z = clamp(nz, -LIMIT, LIMIT)
        ground = self.floor_at(p.x, p.z, feet, 0.3)
        self.vy -= 22 * dt
        if self.vy > 0 and self.solid_point(p.x, p.y + 1.95 - 0.75 * self.crouch, p.z):
            self.vy = 0.0                       # bumped your head on a roof
        p.y += self.vy * dt
        if p.y <= ground:
            if not self.grounded and self.vy < -5:        # landing: a thud and the knees give a little
                self.sfx.play("land", clamp(-self.vy / 18, 0.3, 1.0))
                self.land_dip = clamp(-self.vy * 0.02, 0.08, 0.4)
            if self.vy < -16 and bike is None:            # the bike's suspension takes the landing
                self.damage((-self.vy - 16) * 4, self.fall_cause or "Fell to your death")
            self.fall_cause = None
            p.y = ground
            self.vy = 0.0
            self.grounded = True
        elif p.y - ground > 0.3:
            self.grounded = False
        if bike is not None:
            bike.x, bike.y, bike.z = p.x, p.y, p.z
            bike.animate(dt)                             # wheels spin - or legs gallop
            ahead = math.radians(bike.heading)          # pitch the bike along the slope it is riding
            slope = (self.world.terrain_height(p.x + math.sin(ahead) * 0.8, p.z + math.cos(ahead) * 0.8)
                     - self.world.terrain_height(p.x - math.sin(ahead) * 0.8, p.z - math.cos(ahead) * 0.8))
            bike.place()
            bike.root.setP(clamp(math.degrees(math.atan2(slope, 1.6)), -25, 25) if self.grounded else 0)
            bounce = 0.03 if bike.kind not in MOUNTS else 0.09 * math.sin(bike.spin * 2)   # a rolling gait
            self.head.y = 1.65 + bike.seat + bounce * math.sin(self.elapsed * 30) * clamp(abs(bike.speed) / 10, 0, 1)
            self.run_over(bike)
            self.engine_clock -= dt
            if self.engine_clock <= 0 and bike.kind in MOUNTS:      # hoofbeats
                self.engine_clock = max(0.25, 0.9 - abs(bike.speed) / 30)
                if abs(bike.speed) > 1:
                    self.sfx.play("step%d" % random.randrange(4), 0.5)
            elif self.engine_clock <= 0:
                self.engine_clock = max(0.5, 1.6 - 0.9 * abs(bike.speed) / BIKE_MAX_SPEED)
                self.sfx.play("engine", min(0.9, 0.35 + 0.4 * abs(bike.speed) / BIKE_MAX_SPEED))
            return
        bob = self.elapsed * (13 if self.sprinting else 9)
        self.land_dip = max(0.0, self.land_dip - dt * 1.6)
        self.head.y = (1.75 - 0.7 * self.crouch
                       + (math.sin(bob) * 0.07 if walking and self.grounded and SETTINGS["bob"] else 0)
                       - self.land_dip)
        if walking and self.grounded:                    # a footstep each time the bob reaches its low point
            steps = int((bob + math.pi / 2) / math.pi)
            if steps != self.step_count:
                self.step_count = steps
                volume = ((0.55 if self.sprinting else 0.38) * (1 - 0.6 * self.crouch)     # creeping is quiet
                          * random.uniform(0.85, 1.0))
                self.sfx.play("step%d" % random.randrange(4), volume)
        self.bike_hint -= dt
        near = self.nearest_bike() if self.bike_hint <= 0 else None
        if near is not None:
            self.bike_hint = 6.0
            what = MOUNTS[near.kind]["name"].lower() if near.kind in MOUNTS else "motorcycle"
            self.hud.say("Press F to ride the %s" % what, 2)

    def home_check(self, dt):
        """You are 'home' under any roof, or among your own buildings (enough of your blocks around you).

        At home no disaster can touch you: tornadoes, firenadoes, sandstorms and sandworms all leave you alone.
        """
        self.home_clock -= dt
        if self.home_clock <= 0:
            self.home_clock = 0.4                # counting blocks is cheap, but not every frame
            p = self.player
            near, reach = 0, HOME_RADIUS * HOME_RADIUS
            for i, k, j in self.blocks.cells:
                if (i + 0.5 - p.x) ** 2 + (j + 0.5 - p.z) ** 2 < reach and -2 <= k - p.y <= 5:
                    near += 1
                    if near >= HOME_BLOCKS:
                        break
            built = near >= HOME_BLOCKS
            was_safe, self.safe = self.safe, built or self.in_venue()
            if self.safe and not was_safe and self.elapsed > 1:
                self.hud.say("You're safe here - no bullet or blow can hurt you." if not built else
                             "You're home - no storm, sandworm, bullet or blow can hurt you here.", 2.5)
            was_home, self.at_home = self.at_home, built
            if built and not was_home and not self.safe:
                self.hud.say("You're home - storms, tornadoes and sandworms can't reach you here.", 2.5)
        if self.roofed:
            self.at_home = True

    def in_venue(self):
        """Inside a bar, or down in the underground market?"""
        p, w = self.player, self.world
        if self.roofed and any(math.hypot(p.x - bx, p.z - bz) < 6.5 for bx, bz, _ in w.bars):
            return True
        if w.market is not None:
            mx, mz, _ = w.market
            return (abs(p.x - mx) < MARKET_HALF + 0.5 and abs(p.z - mz) < MARKET_HALF + 0.5
                    and p.y < w.raw_height(mx, mz) - 0.5)
        return False

    def attacked(self, amount, cause, message=None):
        """An enemy's bullet, arrow or blow. It can't touch you at home, in a bar or in the market."""
        if self.proxy:                           # (co-op host) it was aimed at your partner: it lands over there
            if self.partner is None or self.partner["safe"]:
                return False
            self.net_send({"t": "hurt", "dmg": round(amount, 2), "cause": cause, "msg": message})
            return True
        if self.safe or self.downed:             # (a downed player isn't finished off - their partner may come)
            return False
        self.damage(amount, cause)
        if message:
            self.hud.say(message, 1.4)
        return True

    def survival(self, dt):
        storm_cost = 1 + self.storm.strength * (0.0 if self.at_home else 0.4 if self.sheltered else 1.0)
        drain = (0.42 * (2.2 if self.sprinting else 1.0) * storm_cost * (0.55 if self.roofed else 1.0)
                 * (0.6 + 0.4 * self.daylight))
        self.water = max(0.0, self.water - drain * dt)
        if self.water <= 0:
            self.health -= 4.0 * dt
            self.death_cause = "Died of thirst"
            if self.hud.msg_time <= 0:
                self.hud.say("You are dying of thirst! Drink from your flask or find an oasis!", 2)
        self.sun_exposure(dt)
        self.cactus_cool = max(0.0, self.cactus_cool - dt)
        p = self.player
        if self.cactus_cool <= 0 and self.world.touching_cactus(p.x, p.z):
            self.cactus_cool = 0.8
            self.damage(CACTUS_DAMAGE, "Pricked to death by a cactus")
            self.hud.say("Ouch! Cactus spines!", 1.2)
        if self.regen > 0:                   # only healing bottles restore health
            heal = min(self.regen, 12 * dt)
            self.regen -= heal
            self.health = min(100.0, self.health + heal)
        self.heart_clock -= dt
        if self.health < 30 and self.heart_clock <= 0:       # your heart pounds when you are close to death
            self.heart_clock = 0.55 + self.health / 30 * 0.5
            self.sfx.play("heartbeat", 0.9 - self.health / 60)
        self.hurt_flash = max(0.0, self.hurt_flash - dt)
        self.hit_time = max(0.0, self.hit_time - dt)
        self.invulnerable = max(0.0, self.invulnerable - dt)
        if self.health <= 0:
            self.die()

    def damage(self, amount, cause):
        self.health -= amount
        self.death_cause = cause
        self.hurt_flash = 0.5
        self.sfx.play("hurt", 0.8)
        self.view_shake(0.2, 0.6)
        if self.health <= 0:
            self.die()

    def die(self, lost=False):
        if self.state != "play":
            return
        if self.coop() and not lost:             # with a partner you go down - they can still pull you back up
            if not self.downed:
                self.go_down()
            return
        if self.net is not None:                 # (co-op over: you're both lost to the sands)
            self.net_send({"t": "lost"})
            self.net.close()
            self.net, self.net_role, self.partner = None, None, None
            self.show_partner()
        self.downed = False
        self.state = "dead"
        camera.rotation_z = 0
        set_visible(self.mirage, False)
        self.close_inventory()
        self.close_shop()
        self.lock_mouse(False)
        self.sfx.wind(0)
        self.sfx.loop("murmur", 0)
        self.sfx.play("gameover", 0.8)
        if self.boost > 0:
            self.end_boost()
        self.rock_hold = 0.0
        self.music.rock(False)
        self.riding = None
        self.head.animate("rotation_z", 75, duration=1.1, curve=curve.out_bounce)      # you crumple to the sand
        self.head.animate("y", 0.35, duration=0.9, curve=curve.in_quad)
        self.set_fov(78.0)
        set_visible(self.ghost, False)
        set_visible(self.view, False)
        self.body.show(False)
        set_text(self.hud.cause, "Day %d:  %s." % (self.day, self.death_cause))
        record = (self.day, self.clock_text(), self.kills, len(self.blocks.cells), self.fabrics)
        for text, value in zip(self.hud.stat_values, record):
            set_text(text, str(value))
        self.hud.show("dead")

    def clock_text(self):
        seconds = int(self.elapsed)
        return "%d:%02d" % (seconds // 60, seconds % 60)

    def sun_exposure(self, dt):
        """Direct sun burns your skin; shade and night let it heal. Bad sunburn hurts."""
        self.shade_time = max(0.0, self.shade_time - dt)
        in_sun = not self.roofed and self.sun_pos.y > 0.02 and self.shade_time <= 0     # a shade cloak keeps it off
        if in_sun:
            strength = self.sun_pos.y ** 0.7 * (1 - 0.7 * self.storm.strength)
            self.sunburn = min(100.0, self.sunburn + strength * SUNBURN_RATE * dt)
        else:
            self.sunburn = max(0.0, self.sunburn - (1.3 if self.daylight > 0.5 else 2.5) * dt)
        if self.sunburn > 50 and not self.burn_warned:
            self.burn_warned = True
            self.hud.say("The sun is burning your skin - find shade!", 3)
        elif self.sunburn < 30:
            self.burn_warned = False
        if self.sunburn > 60:
            self.health -= (self.sunburn - 60) / 40 * 2.2 * dt
            self.death_cause = "Burned to death by the desert sun"

    def mirage_tick(self, dt):
        """Parched or badly sunburnt in the daytime heat, you start seeing things: a cool oasis shimmering far
        ahead that melts away as you get near - and the hot air makes your view sway."""
        p = self.player
        thirst = clamp((40 - self.water) / 40, 0, 1)
        burn = clamp((self.sunburn - 40) / 45, 0, 1)
        dazed = max(thirst, burn) if self.daylight > 0.4 and not self.roofed and self.state == "play" else 0.0
        camera.rotation_z = math.sin(self.elapsed * 0.9) * 1.6 * dazed
        self.mirage_clock -= dt
        target = 0.0
        if self.mirage_on:
            mx, _, mz = self.mirage.getPos()
            dist = math.hypot(mx - p.x, mz - p.z)
            if dist < 35 or dist > 160 or dazed <= 0:
                self.mirage_on = False
                self.mirage_clock = random.uniform(15, 30)
                if dist < 35 and self.hud.msg_time <= 0:
                    self.hud.say("...the water was never there. Only a mirage.", 2.5)
            else:
                target = min(1.0, dazed * 1.6) * 0.55 * clamp((dist - 35) / 25, 0, 1)
        elif dazed > 0.15 and self.mirage_clock <= 0:     # it appears out in the haze, ahead of you
            a = math.radians(p.rotation_y + random.uniform(-30, 30))
            d = random.uniform(80, 105)
            x = clamp(p.x + math.sin(a) * d, -LIMIT + 20, LIMIT - 20)
            z = clamp(p.z + math.cos(a) * d, -LIMIT + 20, LIMIT - 20)
            self.mirage.setPos(x, self.world.ground(x, z) + 0.3, z)
            self.mirage.setH(random.uniform(0, 360))
            self.mirage_on = True
        if self.mirage_on or self.mirage_alpha > 0:
            self.mirage_alpha += clamp(target - self.mirage_alpha, -dt * 0.8, dt * 0.5)
            shown = self.mirage_alpha > 0.01
            set_visible(self.mirage, shown)
            if shown:                                     # it wavers in the rising heat
                self.mirage.setColorScale(1, 1, 1, self.mirage_alpha * (0.8 + 0.2 * math.sin(self.elapsed * 7)))
                self.mirage.setSz(1 + 0.12 * math.sin(self.elapsed * 4.3))

    def weather(self, dt):
        self.storm.update(dt, self.hud.say)
        self.sfx.wind(0.9 * self.storm.strength)
        if self.guest():                         # the host keeps the time (see follow_host)
            return
        before = self.day_time
        self.day_time = (self.day_time + dt / DAY_LENGTH) % 1.0
        if self.day_time < before:
            self.day += 1
            self.hud.say("Day %d dawns..." % self.day, 3)
        elif before < 0.26 <= self.day_time:
            self.sfx.play("dawn", 0.6)                     # birds greet the sunrise
        elif before < 0.77 <= self.day_time:
            self.hud.say("Night is falling. Ghouls walk in the dark.", 3)
            self.sfx.play("howl", 0.7)                     # a jackal howls somewhere in the dunes

    # ---- enemies ---------------------------------------------------------------
    def spawn_enemies(self, dt):
        horde = self.horde
        # never two bands at once: the gang waits for the outlaws to ride off, and the other way round
        free = not self.gangs
        late = self.day_time > GANG_HOURS[1] + 0.12      # too late in the day: today's band doesn't come at all
        if late and self.day != self.gang_day:           # (otherwise it rides in at midnight, and tomorrow's
            self.gang_day = self.day                     # gang right after it - two gangs in one go)
            self.gang_hour = random.uniform(*GANG_HOURS)
        if late and self.day != self.outlaw_day:
            self.outlaw_day = self.day
            self.outlaw_hour = random.uniform(*GANG_HOURS)
        if free and self.day != self.gang_day and self.day_time >= self.gang_hour and self.elapsed > 70:
            if self.spawn_gang():                # the day's motorcycle gang (once a day, by daylight) - anywhere
                self.gang_day = self.day
                self.gang_hour = random.uniform(*GANG_HOURS)      # tomorrow's gang comes at another time
        if self.world.empty:                     # the badlands: no wandering creatures - but the outlaws ride
            if (not self.gangs and self.day != self.outlaw_day and self.day_time >= self.outlaw_hour
                    and self.elapsed > 30):
                if self.spawn_gang("outlaw"):    # one band of outlaws a day, at a random hour of daylight
                    self.outlaw_day = self.day
                    self.outlaw_hour = random.uniform(*GANG_HOURS)
            return
        horde.clock -= dt
        night = self.daylight < 0.5
        cap = min(30, 6 + int(self.elapsed / 20)) + (4 if night else 0)
        if horde.clock > 0 or len(horde.active) >= cap:
            return
        horde.clock = max(0.7, 2.6 - self.elapsed / 180)
        choices = [("scorpion", 1.0)]
        if self.elapsed > 20:
            choices.append(("raider", 0.55))
        if self.elapsed > 45:
            choices.append(("gunman", 0.35))
        if night:
            choices.append(("ghoul", 1.2))       # the dead walk at night
            if self.elapsed > 120:
                choices.append(("mummy", 0.3))   # ...and now and then a mummy wanders far from its tomb
        elif self.elapsed > 80:
            choices.append(("ghoul", 0.3))
        if self.elapsed > 30:
            choices.append(("vulture", 0.35))
        if self.elapsed > 60:
            choices.append(("beetle", 0.4))
        if self.elapsed > 150:
            choices.append(("giant", 0.08))
        roll = random.uniform(0, sum(weight for _, weight in choices))
        kind = choices[-1][0]
        for name, weight in choices:
            roll -= weight
            if roll <= 0:
                kind = name
                break
        enemy = self.horde.take(kind)
        if enemy is None:
            return
        spot = self.spawn_spot(enemy.radius)
        if spot is None:
            self.horde.release(enemy)
            return
        x, ground, z = spot
        enemy.spawn(x, ground + (22 if enemy.flying else 0), z)

    def spawn_spot(self, radius, around=None, spread=None):
        """A clear, open-sky spot 55-95 m from you (or within `spread` of `around`)."""
        p = self.player
        for _ in range(8):
            a = random.uniform(0, 2 * math.pi)
            if around is None:
                d = random.uniform(55, 95)
                x, z = p.x + math.cos(a) * d, p.z + math.sin(a) * d
            else:
                d = random.uniform(2.5, spread)
                x, z = around[0] + math.cos(a) * d, around[1] + math.sin(a) * d
            x, z = clamp(x, -LIMIT, LIMIT), clamp(z, -LIMIT, LIMIT)
            ground = self.world.ground(x, z)
            if not self.blocked(x, z, ground, radius, 1.5) and not self.world.covered(x, ground + 1, z):
                return x, ground, z
        return None

    def spawn_gang(self, kind="biker"):
        """Riders come in gangs - motorcycle bandits, or the badlands' mounted outlaws: they arrive together,
        circle together and hunt together."""
        lead = self.spawn_spot(1.0)
        if lead is None:
            return False
        gang = []
        direction = random.choice((-1, 1))
        for k in range(random.randint(*GANG_SIZE)):
            rider = self.horde.take(kind)
            if rider is None:
                break
            spot = lead if k == 0 else self.spawn_spot(1.0, (lead[0], lead[2]), 7.0)
            if spot is None:
                self.horde.release(rider)
                continue
            rider.spawn(spot[0], spot[1], spot[2])
            if kind == "biker":   # the leader rides one of the fast bikes, and now and then so does one of his men
                fast = not gang or random.random() < 0.2
                rider.set_bike(random.choice(FAST_BIKES) if fast else "bike")
            rider.home_x, rider.home_z = lead[0], lead[2]       # they roam around the same patch of sand
            rider.circle_dir = direction                       # ...and circle you the same way
            rider.ring = 13 + 3 * len(gang) + random.uniform(-1, 1)
            rider.gang = gang
            rider.aware = rider.raiding = True                 # they've come for you: straight in, engines roaring
            rider.rotation_y = math.degrees(math.atan2(self.player.x - spot[0], self.player.z - spot[2]))
            gang.append(rider)
        if not gang:
            return False
        self.gangs.append({"riders": gang, "bikes": [], "clock": GANG_STAY})
        self.alert(gang[0], math.hypot(lead[0] - self.player.x, lead[2] - self.player.z))
        if kind == "outlaw":
            self.sfx.play("shout", 0.9)
            self.hud.say("Hoofbeats on the red rock... the Red Rock Outlaws are riding at you!", 3)
        else:
            self.sfx.play("engine", 0.9)
            self.hud.say("You hear engines... a motorcycle gang is coming for you!", 3)
        return True

    def make_shadow(self):
        node = alpha_blend(glowing(quad_node(self.fx_root, self.textures.shadow, 1.0, (1, 1, 1, 1), billboard=False),
                                   fog=True))
        node.setP(90)                            # lie flat on the ground
        node.setTwoSided(True)
        node.setDepthWrite(False)
        node.setBin("transparent", 0)
        return node

    def ground_shadows(self):
        """Soft round shadows under every creature and under you: nothing looks like it floats any more.
        They grow faint high in the air, at night and in a sandstorm."""
        strength = (0.3 + 0.7 * self.daylight) * (1 - 0.6 * self.storm.strength)
        live = set()
        people = [person.model for crowd in self.crowds.values() for person in crowd]
        for enemy in self.horde.active + people:
            if enemy.hidden or enemy.kind == "worm":
                continue
            node = self.shadow_nodes.get(enemy)
            if node is None:
                node = self.shadow_nodes[enemy] = self.make_shadow()
            ground = self.floor_at(enemy.x, enemy.z, enemy.y + 0.5, 0.3)
            height = max(0.0, enemy.y - ground)
            fade = clamp(1 - height / 30, 0.0, 1.0) * strength
            node.setPos(enemy.x, ground + 0.06, enemy.z)
            node.setScale(BODY_RADIUS.get(enemy.kind, 0.6) * 2.6 * (1 + height * 0.03))
            node.setAlphaScale(fade)
            set_visible(node, fade > 0.02)
            live.add(enemy)
        for enemy, node in self.shadow_nodes.items():
            if enemy not in live:
                set_visible(node, False)
        p = self.player
        ground = self.floor_at(p.x, p.z, p.y + 0.3, 0.3)
        self.player_shadow.setPos(p.x, ground + 0.06, p.z)
        self.player_shadow.setScale(2.2 if self.riding is not None else 1.1)
        self.player_shadow.setAlphaScale(clamp(1 - (p.y - ground) / 20, 0.0, 1.0) * strength)

    def camp_people(self, dt):
        """The people come out at a camp as you get near (and go about their day there); far away, they rest."""
        p = self.player
        for index, (ex, ez, _) in enumerate(self.world.encampments):
            d = math.hypot(p.x - ex, p.z - ez)
            crowd = self.crowds.get(index)
            if crowd is None and d < 110:
                crowd = [person for person in self.people if person.home is None][:5]
                for k, person in enumerate(crowd):
                    a = k / 5 * 2 * math.pi + 0.6
                    x, z = ex + math.cos(a) * 6, ez + math.sin(a) * 6
                    person.home, person.goal, person.wait = (ex, ez), (x, z), random.uniform(0, 4)
                    person.model.spawn(x, self.world.ground(x, z), z)
                self.crowds[index] = crowd
            elif crowd is not None and d > 150:
                self.send_home(crowd)
                del self.crowds[index]
        for crowd in self.crowds.values():
            for person in crowd:
                self.camp_person(person, dt)

    @staticmethod
    def send_home(crowd):
        for person in crowd:
            person.home = None
            person.model.enabled = False

    def camp_person(self, person, dt):
        m, p = person.model, self.player
        m.t += dt
        dx, dz = p.x - m.x, p.z - m.z
        if math.hypot(dx, dz) < 5 and abs(p.y - m.y) < 3:      # you come close: they stop and talk to you
            m.rotation_y = math.degrees(math.atan2(dx, dz))
            m.animate_body(0)
            person.talked -= dt
            if person.talked <= 0:
                person.talked = 25.0
                self.greeting()
            return
        gx, gz = person.goal
        ddx, ddz = gx - m.x, gz - m.z
        gap = math.hypot(ddx, ddz)
        if gap < 0.4:                                              # stand a while, then stroll somewhere else
            m.animate_body(0)
            person.wait -= dt
            if person.wait <= 0:
                a, r = random.uniform(0, 2 * math.pi), random.uniform(3.0, 8.5)
                person.goal = (person.home[0] + math.cos(a) * r, person.home[1] + math.sin(a) * r)
                person.wait = random.uniform(2.0, 7.0)
            return
        step = min(gap, 1.3 * dt)
        m.x += ddx / gap * step
        m.z += ddz / gap * step
        m.y = self.world.ground(m.x, m.z)
        m.rotation_y = math.degrees(math.atan2(ddx, ddz))
        m.animate_body(6)

    def greeting(self):
        """A word from someone at the camp - and water, if you look like you need it."""
        if self.water < 60 or self.flask < FLASK_MAX:
            self.water = min(100.0, self.water + 35)
            self.flask = FLASK_MAX
            self.sfx.play("drink", 0.6)
            self.hud.say("\"You look thirsty, friend - here, drink, and fill your flask.\"  (water +35, flask full)", 4)
        else:
            self.hud.say("\"%s\"" % random.choice(CAMP_LINES), 4)

    def gang_clock(self, dt):
        """Every motorcycle gang rides off one minute after it arrives: the riders and the bikes they left behind
        vanish - all except the bike you are sitting on."""
        for gang in self.gangs[:]:
            riders = [r for r in gang["riders"] if r in self.horde.active and r.gang is gang["riders"]]
            gang["bikes"] = [b for b in gang["bikes"] if b in self.bikes and b is not self.riding
                             and b is not self.main_bike]
            if not riders and not gang["bikes"]:
                self.gangs.remove(gang)          # nothing of them is left to leave
                continue
            gang["clock"] -= dt
            if gang["clock"] > 0:
                continue
            for rider in riders:
                self.horde.release(rider)
            for bike in gang["bikes"]:
                bike.remove()
                self.bikes.remove(bike)
            self.gangs.remove(gang)
            if any(not r.dead for r in riders):
                self.hud.say("The outlaws ride off." if riders[0].kind == "outlaw" else
                             "The motorcycle gang rides off into the dunes.", 2.5)

    def enemies(self, dt):
        p = self.player
        partner = self.partner_spot()            # co-op: creatures hunt whichever of you is closer
        self.alert_cool = max(0.0, self.alert_cool - dt)
        for enemy in self.horde.active[:]:
            enemy.t += dt
            enemy.swing = max(0.0, enemy.swing - dt)
            enemy.recoil = max(0.0, enemy.recoil - dt)
            if enemy.flinch > 0:                 # hit: the body jolts (a quick squash and stretch)
                enemy.flinch = max(0.0, enemy.flinch - dt)
                jolt = math.sin(math.pi * enemy.flinch / 0.18) * 0.12
                enemy.setScale(enemy.size * (1 + jolt), enemy.size * (1 - jolt), enemy.size * (1 + jolt))
            if enemy.flash_time > 0:
                enemy.flash_time -= dt
                if enemy.flash_time <= 0 and enemy.muzzle_flash is not None:
                    set_visible(enemy.muzzle_flash, False)
            if enemy.flash > 0:
                enemy.flash -= dt
                if not enemy.dead:
                    enemy.color = color.rgba(3, 1.4, 1.4, 1) if enemy.flash > 0 else color.white
            if enemy.dead:
                self.corpse(enemy, dt)
                continue
            dist = math.hypot(p.x - enemy.x, p.z - enemy.z)
            buddy = partner if enemy.kind not in ("roc", "worm") else None
            far = math.hypot(buddy[0] - enemy.x, buddy[2] - enemy.z) if buddy else 1e9
            if min(dist, far) > (120 if enemy.boss else 170):
                if enemy.camp is not None:       # the boss waits at home for your return
                    enemy.camp.boss_enemy = None
                self.horde.release(enemy)
                continue
            enemy.cool = max(0.0, enemy.cool - dt)
            self.fog_hide(enemy, dist)
            step = dt
            if min(dist, far) > AI_NEAR and not enemy.boss and enemy.kind not in ("roc", "worm"):
                enemy.idle_dt += dt              # far from both of you: think 10 times a second, not every frame
                if enemy.idle_dt < 0.1:
                    continue
                step, enemy.idle_dt = enemy.idle_dt, 0.0
            if far < dist:                       # co-op: your partner is closer - it goes after them instead
                home = (p.x, p.y, p.z)
                p.x, p.y, p.z = buddy
                self.proxy = True
                self.invulnerable, self.partner_invul = self.partner_invul, self.invulnerable
                try:
                    self.act(enemy, step, far)
                finally:
                    self.invulnerable, self.partner_invul = self.partner_invul, self.invulnerable
                    self.proxy = False
                    p.x, p.y, p.z = home
            else:
                self.act(enemy, step, dist)
        self.separate()

    @staticmethod
    def fog_hide(enemy, dist):
        """Don't draw a creature lost in the fog (co-op: the ones round a far-off partner) - it saves a lot of
        drawing. It still moves and fights; it shows again as soon as it comes near enough to be seen."""
        if enemy.kind == "worm":
            return
        hide = dist > FOG_END + 15
        if hide != enemy.fogged:
            enemy.fogged = hide
            set_visible(enemy, not hide)

    def act(self, enemy, dt, dist):
        """One creature's move this frame (towards self.player - or your partner, see enemies)."""
        if enemy.toss is not None:
            self.tumble(enemy, dt)
        elif enemy.kind == "roc":
            self.roc(enemy, dt)
        elif enemy.kind == "worm":
            self.worm(enemy, dt, dist)
        elif enemy.flying:
            self.fly(enemy, dt, dist)
        else:
            self.crawl(enemy, dt, dist)

    def separate(self):
        """Every creature has a solid body: they bump into each other (and you) instead of overlapping."""
        p = self.player
        px, py, pz = p.x, p.y, p.z
        # read every position once (ursina's x / z properties are slow when asked thousands of times a frame)
        alive = [[e, e.x, e.z, e.body, e.flying] for e in self.horde.active if not e.dead and e.kind != "worm"]
        for i, a in enumerate(alive):
            for b in alive[i + 1:]:
                if a[4] != b[4]:
                    continue
                dx, dz = b[1] - a[1], b[2] - a[2]
                reach = a[3] + b[3]
                if abs(dx) >= reach or abs(dz) >= reach:
                    continue
                d = math.hypot(dx, dz)
                if d >= reach:
                    continue
                if d < 1e-3:                          # exactly on top of each other: pick a direction
                    angle = random.uniform(0, 2 * math.pi)
                    dx, dz, d = math.cos(angle), math.sin(angle), 1.0
                push = (reach - min(d, reach)) / 2
                self.nudge(a[0], -dx / d * push, -dz / d * push)
                self.nudge(b[0], dx / d * push, dz / d * push)
                a[1], a[2], b[1], b[2] = a[0].x, a[0].z, b[0].x, b[0].z
            if not a[4]:
                dx, dz = a[1] - px, a[2] - pz
                reach = a[3] + 0.4
                d = math.hypot(dx, dz)
                if 1e-3 < d < reach and abs(a[0].y - py) < 1.8:
                    self.nudge(a[0], dx / d * (reach - d), dz / d * (reach - d))

    def nudge(self, enemy, dx, dz):
        if enemy.perched:                        # don't shove archers off their roofs and towers
            return
        x, z = enemy.x + dx, enemy.z + dz
        if not enemy.flying and self.blocked(x, z, enemy.y, enemy.radius * 0.6, 1.2 * enemy.size):
            return
        enemy.x, enemy.z = x, z

    def line_of_sight(self, enemy):
        """Can this enemy see your head (no dunes or walls in between)?"""
        p = self.player
        start = Vec3(enemy.x, enemy.y + 1.45, enemy.z)
        offset = Vec3(p.x, p.y + 1.5, p.z) - start
        steps = max(2, int(offset.length()))
        for k in range(1, steps):
            q = start + offset * (k / steps)
            if self.world.terrain_height(q.x, q.z) > q.y or self.solid_point(q.x, q.y, q.z):
                return False
        return True

    def rifleman(self, enemy, dist):
        """Bandit riflemen keep their distance and shoot when they can see you."""
        p = self.player
        sight = self.line_of_sight(enemy)
        if sight and dist < 34 and enemy.cool <= 0:
            enemy.cool = random.uniform(2.0, 3.2)
            set_visible(enemy.muzzle_flash, True)
            enemy.flash_time = 0.08
            self.sfx.play("rifle", clamp(1.0 - dist / 60, 0.25, 0.8))
            enemy.recoil = 0.25
            chance = 0.8 - dist / 70 - (0.25 if self.sprinting else 0.0)
            if random.random() < chance and self.invulnerable <= 0:
                self.invulnerable = 0.4
                self.attacked(enemy.damage * ENEMY_DAMAGE, "Shot by a bandit rifleman", "A bandit's bullet hits you!")
            else:                                    # the shot kicks up sand next to you
                self.particles.dust(Vec3(p.x + random.uniform(-2, 2), p.y + 0.2, p.z + random.uniform(-2, 2)), 4)
                self.sfx.play(random.choice(("whizz", "ricochet")), 0.45)
        if not sight or dist > 28:
            return p.x, p.z, enemy.speed, 3.0
        if dist < 10:                                # too close - back away
            return enemy.x - (p.x - enemy.x) / dist * 6, enemy.z - (p.z - enemy.z) / dist * 6, enemy.speed * 0.8, 0.5
        return enemy.x, enemy.z, 0.0, 1.0          # hold position and aim

    def archer(self, enemy, dist):
        """Village archers loose real arrows at you: they fly, can be dodged and stop at walls."""
        p = self.player
        sight = self.line_of_sight(enemy)
        if sight and dist < 42 and enemy.cool <= 0:
            enemy.cool = random.uniform(2.0, 3.0)
            yaw = math.radians(enemy.rotation_y)
            origin = Vec3(enemy.x + math.sin(yaw) * 0.7, enemy.y + 1.45, enemy.z + math.cos(yaw) * 0.7)
            target = Vec3(p.x + random.uniform(-0.7, 0.7), p.y + 1.1 + random.uniform(-0.3, 0.4),
                          p.z + random.uniform(-0.7, 0.7))
            if self.riding is not None:          # lead a moving rider a little
                rad = math.radians(self.riding.heading)
                lead = self.riding.speed * dist / 34 * 0.6
                target += Vec3(math.sin(rad) * lead, 0, math.cos(rad) * lead)
            self.fire_dart(origin, target, enemy.damage * ENEMY_DAMAGE, DEATH_CAUSES["archer"],
                           "An arrow hits you!", speed=34.0, life=2.0, arrow=True)
            self.play_near("bow", enemy.x, enemy.z, 0.8, 55)
            enemy.recoil = 0.35                      # the string snaps forward (see Humanoid.animate_body)
        if enemy.perched:
            return enemy.x, enemy.z, 0.0, 1.0
        if not sight or dist > 34:
            return p.x, p.z, enemy.speed, 3.0
        if dist < 9:                                 # too close - back away
            return enemy.x - (p.x - enemy.x) / dist * 6, enemy.z - (p.z - enemy.z) / dist * 6, enemy.speed * 0.8, 0.5
        return enemy.x, enemy.z, 0.0, 1.0

    def biker(self, enemy, dt, dist):
        """Riders race in circles around you, firing their revolvers - or loosing arrows - as they pass."""
        p = self.player
        enemy.phase_time += dt
        if enemy.phase_time > 1.6 and dist < 70:          # the engine roars (or hooves drum) as it closes in
            enemy.phase_time = 0.0
            self.sfx.play("engine" if enemy.kind == "biker" else "step%d" % random.randrange(4),
                          clamp(1.0 - dist / 70, 0.15, 0.8))
        sight = self.line_of_sight(enemy)
        if sight and dist < 38 and enemy.cool <= 0 and enemy.bow:      # an arrow from the saddle
            enemy.cool = random.uniform(1.6, 2.4)
            enemy.recoil = 0.2
            self.sfx.play("bow", clamp(1.0 - dist / 60, 0.25, 0.8))
            lead = Vec3(p.x, p.y + 1.1, p.z) + Vec3(random.uniform(-1, 1), 0, random.uniform(-1, 1)) * (dist / 30)
            self.fire_dart(Vec3(enemy.x, enemy.y + 1.6, enemy.z), lead, damage=enemy.damage * ENEMY_DAMAGE * 1.3,
                           cause=DEATH_CAUSES["outlaw"], message="An outlaw's arrow hits you!", speed=40.0,
                           life=2.0, arrow=True)
        elif sight and dist < 32 and enemy.cool <= 0 and not enemy.bow:
            enemy.cool = random.uniform(1.1, 1.8)
            set_visible(enemy.muzzle_flash, True)
            enemy.flash_time = 0.07
            self.sfx.play("pistol", clamp(1.0 - dist / 60, 0.25, 0.8))
            enemy.recoil = 0.2
            chance = 0.6 - dist / 80 - (0.2 if self.sprinting else 0.0)
            if random.random() < chance and self.invulnerable <= 0:
                self.invulnerable = 0.4
                self.attacked(enemy.damage * ENEMY_DAMAGE, DEATH_CAUSES[enemy.kind],
                              "A motorcycle bandit shoots you!" if enemy.kind == "biker" else
                              "An outlaw's bullet hits you!")
            else:
                self.particles.dust(Vec3(p.x + random.uniform(-2, 2), p.y + 0.2, p.z + random.uniform(-2, 2)), 4)
                if random.random() < 0.6:
                    self.sfx.play(random.choice(("whizz", "ricochet")), 0.4)
        if dist > 45:
            return p.x, p.z, enemy.speed, 3.0
        angle = math.atan2(enemy.x - p.x, enemy.z - p.z) + enemy.circle_dir * 0.7   # the gang circles one way
        return p.x + math.sin(angle) * enemy.ring, p.z + math.cos(angle) * enemy.ring, enemy.speed, 0.5

    def tumble(self, enemy, dt):
        """A creature thrown by a tornado flies, spins and crashes back down."""
        v = enemy.toss
        enemy.perched = False                    # blown off its post
        v.y -= 22 * dt
        enemy.x = clamp(enemy.x + v.x * dt, -LIMIT, LIMIT)
        enemy.z = clamp(enemy.z + v.z * dt, -LIMIT, LIMIT)
        enemy.y += v.y * dt
        enemy.rotation_y += 420 * dt
        enemy.rotation_z = math.sin(enemy.t * 7) * 50
        ground = self.floor_at(enemy.x, enemy.z, enemy.y + 0.5, enemy.radius * 0.4)
        if v.y < 0 and enemy.y <= ground:
            enemy.y, enemy.rotation_z, enemy.toss = ground, 0, None
            self.particles.dust(Vec3(enemy.x, ground, enemy.z), 10)
            if enemy.hurt(max(1.0, (-v.y - 8) * 0.4)):
                self.on_kill(enemy, Vec3(0, 1, 0))

    def worm(self, enemy, dt, dist):
        """Unseen under the sand it swims after you; then the ground shakes and it leaps out."""
        p = self.player
        w = self.world
        enemy.phase_time += dt
        enemy.aware = False
        on_sand = not self.at_home and self.carrier is None and p.y - w.terrain_height(p.x, p.z) < 0.7
        if enemy.phase in ("lurk", "under"):
            if not enemy.hidden:
                enemy.hidden = True
                set_visible(enemy, False)
            if dist > 1.5:
                step = min(dist - 1.0, enemy.speed * dt)
                enemy.x += (p.x - enemy.x) / dist * step
                enemy.z += (p.z - enemy.z) / dist * step
                enemy.y = w.terrain_height(enemy.x, enemy.z)
            if enemy.phase == "under" and enemy.phase_time > enemy.rest:
                enemy.phase, enemy.phase_time = "lurk", 0.0
            elif enemy.phase == "lurk":
                if enemy.phase_time > 45:                     # bored - it swims off
                    self.horde.release(enemy)
                elif dist < 3.0 and on_sand and enemy.phase_time > 2:
                    enemy.phase, enemy.phase_time = "rumble", 0.0
                    self.sfx.play("rumble", 1.0)
                    self.hud.say("The sand is shaking under your feet!", 1.5)
        elif enemy.phase == "rumble":                         # a short warning, then it bursts out
            if random.random() < dt * 20:
                a = random.uniform(0, 2 * math.pi)
                x, z = p.x + math.cos(a) * random.uniform(0, 3), p.z + math.sin(a) * random.uniform(0, 3)
                self.particles.dust(Vec3(x, w.terrain_height(x, z), z), 3)
            if enemy.phase_time > 0.9:
                a = random.uniform(0, 2 * math.pi)
                enemy.arc_dir = Vec3(math.sin(a), 0, math.cos(a))
                sx, sz = p.x - enemy.arc_dir.x * 2.5, p.z - enemy.arc_dir.z * 2.5   # its leap passes through you
                enemy.position = (sx, w.terrain_height(sx, sz), sz)
                enemy.rotation = (0, 0, 0)
                enemy.arc_t, enemy.struck, enemy.hidden = 0.0, False, False
                enemy.phase, enemy.phase_time = "breach", 0.0
                enemy.pose()
                set_visible(enemy, True)
                self.sfx.play("roar", 1.0)
                self.view_shake(0.6, 1.5)
                self.particles.dust(Vec3(sx, enemy.y, sz), 30)
        else:                                                 # mid-leap
            enemy.arc_t += dt / 2.4
            enemy.pose()
            head = enemy.centre()
            if (not enemy.struck and (head - Vec3(p.x, p.y + 1.0, p.z)).length() < 3.2
                    and self.carrier is None and not self.at_home):
                enemy.struck = True
                self.damage(enemy.damage, DEATH_CAUSES["worm"])
                self.vy = 10.0
                self.grounded = False
                self.push = enemy.arc_dir * 9
                self.hud.say("A SANDWORM bursts out of the sand!", 2.5)
            if 0.85 < enemy.arc_t < 0.95 and random.random() < dt * 30:
                end = Vec3(enemy.x, enemy.y, enemy.z) + enemy.arc_dir * (enemy.LENGTH * 0.9)
                self.particles.dust(Vec3(end.x, w.terrain_height(end.x, end.z), end.z), 6)
            if enemy.arc_t >= 1.12:                           # whole body back under the sand
                enemy.breaches += 1
                if enemy.breaches >= 3:
                    self.horde.release(enemy)
                    return
                enemy.phase, enemy.phase_time, enemy.rest = "under", 0.0, random.uniform(6, 12)
                enemy.position = (enemy.x + enemy.arc_dir.x * enemy.LENGTH, enemy.y,
                                  enemy.z + enemy.arc_dir.z * enemy.LENGTH)

    def corpse(self, enemy, dt):
        enemy.death_time += dt
        if enemy.flying:                       # shot birds tumble out of the sky
            ground = self.world.ground(enemy.x, enemy.z)
            if enemy.y > ground + 0.3:
                enemy.fall_speed += 22 * dt
                enemy.y = max(ground + 0.3, enemy.y - enemy.fall_speed * dt)
                return
        if enemy.kind == "worm":                # sinks back under the sand
            enemy.y -= dt * 5
        elif enemy.death_time > 2.0:
            enemy.y -= dt * 0.7
        if enemy.death_time > 4.0:
            self.horde.release(enemy)

    def wall_between(self, enemy):
        p = self.player
        for k in (0.33, 0.66):
            x = enemy.x + (p.x - enemy.x) * k
            z = enemy.z + (p.z - enemy.z) * k
            if self.solid_point(x, enemy.y + 1.0, z) or self.solid_point(x, p.y + 1.0, z):
                return True
        return False

    def target_crouch(self):
        """How crouched the one this creature is after is (you, or your co-op partner when it hunts them)."""
        if self.proxy:
            return float((self.partner or {}).get("crouch", 0.0))
        return self.crouch

    @staticmethod
    def ctrl_held():
        return bool(held_keys["control"] or held_keys["left control"] or held_keys["right control"])

    def senses(self, enemy, dist):
        """Enemies only notice you up close (and not through a wall); they lose you when you get far away."""
        if enemy.aware:
            if dist > enemy.sense * LOSE_TRACK and not enemy.raiding:     # a raiding gang never gives up
                enemy.aware = False
        elif dist < enemy.sense * (1 - 0.45 * self.target_crouch()) and (dist < 6 or not self.wall_between(enemy)):
            enemy.aware = True
            self.alert(enemy, dist)
        return enemy.aware

    ALERTS = {"scorpion": "hiss", "giant": "hiss", "beetle": "hiss", "scorpion_king": "hiss", "cave_mother": "hiss",
              "ghoul": "moan", "pharaoh": "moan", "mummy": "moan",
              "raider": "shout", "gunman": "shout", "biker": "shout", "outlaw": "shout",
              "archer": "shout", "bandit_king": "shout", "vulture": "screech"}

    def alert(self, enemy, dist):
        """The sound a creature makes when it notices you (one at a time, so a gang doesn't drown you out)."""
        sound = self.ALERTS.get(enemy.kind)
        if sound and self.alert_cool <= 0 and dist < 45:
            self.alert_cool = 0.8
            self.play_near(sound, enemy.x, enemy.z, 1.0 if enemy.boss else 0.75, 50)

    @staticmethod
    def roam_target(enemy, dt, reach):
        """Pick a spot near where the creature lives and amble towards it."""
        enemy.roam_clock -= dt
        if enemy.roam_clock <= 0 or math.hypot(enemy.roam_x - enemy.x, enemy.roam_z - enemy.z) < 1.5:
            a = random.uniform(0, 2 * math.pi)
            d = random.uniform(0, reach)
            enemy.roam_x = enemy.home_x + math.cos(a) * d
            enemy.roam_z = enemy.home_z + math.sin(a) * d
            enemy.roam_clock = random.uniform(4, 9)
        return enemy.roam_x, enemy.roam_z

    # boss -> (minion kind, how many at most alive at once, how many per call, seconds between calls, battle cry)
    SUMMONS = {"scorpion_king": ("scorpion", 5, 2, (8.0, 11.0), "The Scorpion King calls its brood out of the sand!"),
               "cave_mother": ("beetle", 3, 1, (9.0, 13.0), "The Cave Matriarch summons her young!")}

    def summon(self, boss, dt):
        """In battle the Scorpion King and the Cave Matriarch call minions that burst out of the sand around them."""
        kind, most, per_call, wait, cry = self.SUMMONS[boss.kind]
        boss.summon_clock -= dt
        boss.minions = [m for m in boss.minions if m.enabled and not m.dead and m in self.horde.active]
        if boss.summon_clock > 0 or len(boss.minions) >= most:
            return
        boss.summon_clock = random.uniform(*wait)
        called = 0
        for _ in range(per_call * 3):
            if called >= per_call or len(boss.minions) >= most:
                break
            a = random.uniform(0, 2 * math.pi)
            d = random.uniform(3.5, 6.5) * boss.size / 2
            x, z = boss.x + math.cos(a) * d, boss.z + math.sin(a) * d
            ground = self.floor_at(x, z, boss.y + 0.5, 0.4)
            if abs(ground - boss.y) > 1.5 or self.blocked(x, z, ground, 0.6, 1.2):
                continue
            minion = self.horde.take(kind)
            if minion is None:
                break
            minion.spawn(x, ground, z)
            minion.home_x, minion.home_z = boss.home_x, boss.home_z
            minion.aware = True
            minion.rotation_y = math.degrees(math.atan2(self.player.x - x, self.player.z - z))
            minion.scale = minion.size * 0.15                     # crawls up out of the sand
            minion.animate_scale(minion.size, duration=0.6, curve=curve.out_back)
            self.particles.dust(Vec3(x, ground + 0.3, z), 14)
            boss.minions.append(minion)
            called += 1
        if called:
            boss.swing = 0.4                     # the boss rears up as it calls them
            self.play_near("rumble", boss.x, boss.z, 0.9, 60)
            self.play_near("hiss", boss.x, boss.z, 0.8, 60)
            self.hud.say(cry, 2.5)

    def crawl(self, enemy, dt, dist):
        p = self.player
        w = self.world
        blocks = self.blocks
        hunting = self.senses(enemy, dist)
        if enemy.boss:                           # bosses never stray far from what they guard
            from_home = math.hypot(enemy.x - enemy.home_x, enemy.z - enemy.home_z)
            if from_home > 40:
                enemy.returning = True
            elif from_home < 6:
                enemy.returning = False
            if enemy.returning:                  # walk all the way home before hunting again
                hunting = enemy.aware = False
                enemy.roam_x, enemy.roam_z, enemy.roam_clock = enemy.home_x, enemy.home_z, 5.0
        if hunting and enemy.kind in self.SUMMONS and not enemy.returning:
            self.summon(enemy, dt)
        if hunting and enemy.gang:               # one spots you and the whole gang (or village) knows
            for mate in enemy.gang:
                if not mate.dead and mate.enabled:
                    mate.aware = True
        if hunting and enemy.kind in RIDERS:
            tx, tz, speed, stop = self.biker(enemy, dt, dist)
        elif hunting and enemy.kind == "gunman":
            tx, tz, speed, stop = self.rifleman(enemy, dist)
        elif hunting and enemy.kind == "archer":
            tx, tz, speed, stop = self.archer(enemy, dist)
        elif hunting:
            tx, tz, speed, stop = p.x, p.z, enemy.speed, enemy.reach * 0.6
        else:
            tx, tz = self.roam_target(enemy, dt, 4 if enemy.boss else 14)
            speed, stop = enemy.speed * (0.8 if enemy.returning else 0.3), 1.2
        if enemy.perched:                        # archers on towers and roofs never leave their post
            tx, tz, speed, stop = enemy.x, enemy.z, 0.0, 1.0
        gap = math.hypot(tx - enemy.x, tz - enemy.z)
        dx, dz = (tx - enemy.x) / (gap or 1), (tz - enemy.z) / (gap or 1)
        if enemy.detour > 0:                    # walk around an obstacle for a moment
            enemy.detour -= dt
            dx, dz = -dz * enemy.detour_sign, dx * enemy.detour_sign
        x, z = enemy.x, enemy.z
        feet = enemy.y
        if gap > stop:
            nx, nz = w.push_out(x + dx * speed * dt, z + dz * speed * dt, enemy.radius * 0.7)
            radius, height = enemy.radius * 0.6, 1.2 * enemy.size

            def clear(px, pz):
                return not self.blocked(px, pz, feet, radius, height)

            if clear(nx, nz):
                x, z = nx, nz
            elif clear(nx, z):
                x = nx
            elif clear(x, nz):
                z = nz
            elif hunting and (enemy.boss or enemy.kind in ("beetle", "giant")):
                cell = Blocks.cell_of(x + dx * (enemy.radius + 0.7), feet + 0.9, z + dz * (enemy.radius + 0.7))
                if blocks.blocking(cell) and blocks.damage(cell, dt * 1.6):
                    blocks.rebuild()
                    self.particles.dust(Blocks.centre(cell), 12)
                    self.sfx.play("break", 0.8)
                    self.hud.say("Something is smashing through your walls!", 2)
            else:
                enemy.detour = random.uniform(0.8, 1.6)
                enemy.detour_sign = random.choice((-1, 1))
        ground = self.floor_at(x, z, feet, enemy.radius * 0.4)
        enemy.position = (x, ground, z)
        steering = enemy.kind in RIDERS and gap > stop         # bikes and horses face where they go
        face_x, face_z = ((p.x - enemy.x, p.z - enemy.z) if hunting and enemy.detour <= 0 and not steering
                          else (dx, dz))
        turn = (math.degrees(math.atan2(face_x, face_z)) - enemy.rotation_y + 180) % 360 - 180
        enemy.rotation_y += turn * min(1.0, dt * 6)
        moving = gap > stop and speed > 0
        if dist < 70:
            if moving:
                enemy.animate_body(14 if hunting else 5)
            elif enemy.humanoid or enemy.swing > 0:
                enemy.animate_body(0)            # stand still, weapon raised (or striking)
        if (hunting and dist < enemy.reach and abs(p.y - enemy.y) < 2.5 and enemy.cool <= 0
                and self.invulnerable <= 0 and not self.wall_between(enemy)):
            enemy.cool = 1.5
            enemy.swing = 0.4
            self.invulnerable = 0.8          # a moment to react before the next hit lands
            if enemy.boss:
                enemy.cool = 1.9
            self.sfx.play("slash" if enemy.kind in ("raider", "bandit_king") else "sting", 1.0 if enemy.boss else 0.8)
            self.attacked(enemy.damage * ENEMY_DAMAGE, DEATH_CAUSES[enemy.kind], MELEE_LINES.get(enemy.kind, "Ouch!"))

    def fly(self, enemy, dt, dist):
        p = self.player
        enemy.phase_time += dt
        head = Vec3(p.x, p.y + 1.3, p.z)
        if not self.senses(enemy, dist):         # soar lazily around its home until it spots you
            enemy.orbit += dt * 0.35
            ground = self.world.terrain_height(enemy.home_x, enemy.home_z)
            target = Vec3(enemy.home_x + math.cos(enemy.orbit) * 14, ground + 18,
                          enemy.home_z + math.sin(enemy.orbit) * 14)
            speed = enemy.speed * 0.45
            enemy.phase, enemy.phase_time = "circle", 0.0
        elif enemy.phase == "circle":
            enemy.orbit += dt * 0.9
            target = Vec3(p.x + math.cos(enemy.orbit) * 18, p.y + 13, p.z + math.sin(enemy.orbit) * 18)
            speed = enemy.speed
            if enemy.phase_time > enemy.next_dive and dist < 45 and not self.roofed:
                enemy.phase, enemy.phase_time = "dive", 0.0
                self.play_near("flap", enemy.x, enemy.z, 0.8, 45)     # wings beat as it folds into a dive
        elif enemy.phase == "dive":
            target, speed = head, enemy.speed * 1.6
            if self.roofed or enemy.phase_time > 3.0:
                enemy.phase, enemy.phase_time = "climb", 0.0
            elif (enemy.position - head).length() < enemy.reach:
                if self.invulnerable <= 0:
                    self.invulnerable = 0.8
                    if self.attacked(enemy.damage * ENEMY_DAMAGE, DEATH_CAUSES[enemy.kind],
                                     "A vulture rakes you with its claws!"):
                        self.sfx.play("sting", 0.7)
                enemy.phase, enemy.phase_time = "climb", 0.0
        else:
            away = Vec3(enemy.x - p.x, 0, enemy.z - p.z).normalized()
            target, speed = Vec3(enemy.x, p.y + 16, enemy.z) + away * 8, enemy.speed
            if enemy.phase_time > 1.6:
                enemy.phase, enemy.phase_time, enemy.next_dive = "circle", 0.0, random.uniform(3, 7)
        to_target = target - enemy.position
        length = to_target.length()
        if length > 0.01:
            move = to_target / length * min(length, speed * dt)
            new_pos = enemy.position + move
            if not self.solid_point(new_pos.x, new_pos.y, new_pos.z):
                floor = self.world.ground(new_pos.x, new_pos.z) + 1.2
                enemy.position = Vec3(new_pos.x, max(new_pos.y, floor), new_pos.z)
            yaw = math.degrees(math.atan2(move.x, move.z))
            turn = (yaw - enemy.rotation_y + 180) % 360 - 180
            enemy.rotation_y += turn * min(1.0, dt * 5)
            enemy.rotation_x = clamp(-math.degrees(math.atan2(move.y, math.hypot(move.x, move.z) or 0.01)), -50, 50)
        enemy.animate_body(9 if enemy.phase != "dive" else 3)

    # ---- items, pickups and water ----------------------------------------------
    def items(self, dt):
        self.cooldown = max(0.0, self.cooldown - dt)
        if self.reloading > 0:
            self.reloading -= dt
            if self.reloading <= 0 and self.reload_weapon:
                mag = self.ammo[self.reload_weapon]
                loaded = min(WEAPONS[self.reload_weapon]["mag"] - mag[0], mag[1])
                mag[0] += loaded
                mag[1] -= loaded
                self.reload_weapon = None
        aiming = self.aiming and SLOTS[self.slot] == "rifle" and self.reloading <= 0
        self.zoom += ((1.0 if aiming else 0.0) - self.zoom) * min(1.0, dt * 12)
        rush = min(1.6, max(0.0, self.riding.speed) / BIKE_MAX_SPEED) if self.riding is not None else 0.0
        rush += 0.6 if self.boost > 0 else 0.0     # adrenaline widens your view a little
        self.set_fov(78 + 10 * rush - WEAPONS["rifle"]["zoom"] * self.zoom)      # sniper scopes zoom further
        scoped = self.zoom > 0.6
        if self.hud.scope.enabled != scoped:
            self.hud.scope.enabled = scoped
            self.hud.crosshair.enabled = not scoped
            set_visible(self.view, not scoped)
        self.view.tick(dt)
        self.update_ghost()

    def collect(self, pickup):
        pickup.taken = True
        set_visible(pickup.node, False)
        self.sfx.play("chime", 0.6)
        if pickup.net_id is not None:            # co-op: it vanishes from your partner's sand too
            self.net_send({"t": "take", "id": pickup.net_id})
        if pickup.item is not None:             # something you dropped earlier
            item, amount = pickup.item, pickup.amount
            if item == "blocks":
                self.block_stock[pickup.block] += amount
                label = BLOCK_TYPES[pickup.block][0] + " block"
            elif item == "flask":
                self.flask = min(FLASK_MAX, self.flask + amount)
                label = "flask sip"
            elif item in WEAPONS:
                self.ammo[item][1] += amount
                label = "revolver rounds" if item == "pistol" else "rifle rounds"
            elif item == "bottle":
                self.bottles += amount
                label = "healing bottle"
            elif item == "door":
                self.door_count += amount
                label = "door"
            else:
                self.bed_count += amount
                label = "bed"
            self.hud.say("Picked up %d %s" % (amount, label), 1.2)
        elif pickup.kind == "water":
            self.flask = min(FLASK_MAX, self.flask + 2)
            self.water = min(100.0, self.water + 10)
            self.hud.say("A water skin! (+2 flask sips)")
        elif pickup.kind == "ammo":
            self.ammo["pistol"][1] += 6
            self.ammo["rifle"][1] += 2
            self.hud.say("A box of bullets! (+6 revolver, +2 rifle)")
        elif pickup.kind == "boost":
            self.start_boost()
        elif pickup.kind == "fabric":
            amount = random.randint(1, 3)
            self.fabrics += amount
            self.hud.say("+%d fabrics (%d) - traders in the bars take them" % (amount, self.fabrics), 1.8)
        else:
            self.bottles += 1
            self.hud.say("A healing bottle!")
            self.share_bottles(1)

    def share_bottles(self, count):
        """Co-op: a healing bottle you find also gets your partner one - if they're close by."""
        q = self.partner
        if self.coop() and q is not None and q["land"] == self.world.biome and not q.get("down") \
                and math.hypot(q["x"] - self.player.x, q["z"] - self.player.z) < GIFT_REACH:
            self.net_send({"t": "gift", "n": count})
            self.hud.say("Your partner is close by - they got a healing bottle too!", 2)

    def open_chest(self, chest):
        chest.opened = True
        chest.open_t = 0.0                       # the lid swings open over the next moment (animate_world)
        self.sfx.play("creak", 0.7)
        set_visible(chest.halo, False)
        self.particles.smoke(Vec3(chest.x, chest.y + 0.8, chest.z), 6, (1.0, 0.85, 0.45), 0.12, 1.2, 1.0)  # sparkle
        self.world.looted.add(chest.key)
        loot = LOOT[chest.loot]
        self.add_blocks(loot["blocks"] * 2)              # blocks are small now, so loot gives twice as many
        self.door_count += loot["doors"]
        self.bottles += loot["bottles"]
        if loot["bottles"]:
            self.share_bottles(loot["bottles"])
        self.ammo["pistol"][1] += loot["pistol"]
        self.ammo["rifle"][1] += loot["rifle"]
        self.flask = min(FLASK_MAX, self.flask + loot["flask"])
        fabrics = random.randint(3, 8)
        self.fabrics += fabrics
        parts = [("+%d fabrics" % fabrics, fabrics),
                 ("+%d blocks" % (loot["blocks"] * 2), loot["blocks"]), ("+%d door" % loot["doors"], loot["doors"]),
                 ("+%d healing" % loot["bottles"], loot["bottles"]), ("+%d revolver" % loot["pistol"], loot["pistol"]),
                 ("+%d rifle rounds" % loot["rifle"], loot["rifle"]), ("a full flask", loot["flask"])]
        self.sfx.play("chime", 0.8)
        self.hud.say(LOOT_TITLES[chest.loot] + "  " + ", ".join(text for text, amount in parts if amount), 4)

    def interact(self, dt):
        p = self.player
        spin = CLOCK.getFrameTime() * 70
        for chunk in self.world.attached:
            for pickup in chunk.pickups:
                if pickup.taken:
                    continue
                pickup.node.setH(spin)
                pickup.node.setY(pickup.y + 0.15 * math.sin(spin * 0.04 + pickup.x))     # gentle float
                if abs(p.x - pickup.x) < 2.0 and abs(p.z - pickup.z) < 2.0 and abs(p.y - pickup.y) < 3:
                    self.collect(pickup)
        for drop in self.drops[:]:
            drop.age += dt
            drop.node.setH(spin)
            drop.node.setY(drop.y + 0.15 * math.sin(spin * 0.04 + drop.x))
            if (not drop.taken and drop.age > drop.delay and abs(p.x - drop.x) < 1.6 and abs(p.z - drop.z) < 1.6
                    and abs(p.y - drop.y) < 3):
                self.collect(drop)
            if drop.taken or drop.age > (600 if drop.item else 90):
                drop.node.removeNode()
                self.drops.remove(drop)
        for chest in self.world.chests:
            if (not chest.opened and not chest.locked and math.hypot(p.x - chest.x, p.z - chest.z) < 2.8
                    and abs(p.y - chest.y) < 3.5):
                self.open_chest(chest)
        self.drink_cool = max(0.0, self.drink_cool - dt)
        waters = [(ox, oz, 11.5) for ox, oz in self.world.oases] + self.world.springs
        for ox, oz, radius in waters:
            if math.hypot(p.x - ox, p.z - oz) < radius:
                self.refill_clock += dt
                if self.water < 100:
                    self.water = min(100.0, self.water + 30 * dt)
                if self.refill_clock > 0.6 and self.flask < FLASK_MAX:
                    self.refill_clock = 0.0
                    self.flask += 1
                if self.drink_cool <= 0 and (self.water < 99 or self.flask < FLASK_MAX):
                    self.hud.say("You drink deep and refill your flask...", 2)
                    self.sfx.play("drink", 0.6)
                    self.drink_cool = 3.0

    def animate_world(self, dt):
        t = CLOCK.getFrameTime()
        world = self.world
        for k, flame in enumerate(world.fire):
            flame.setSy(1 + 0.25 * math.sin(t * 13 + k * 2) + 0.1 * math.sin(t * 29))
            flame.setH(t * 90)
        if world.fire_glow is not None:
            world.fire_glow.setScale(5 + 0.6 * math.sin(t * 11))
        cam = camera.world_position
        self.sky.position = cam
        self.stars.position = cam
        self.sun.position = cam + self.sun_pos * 1000
        self.sun_halo.position = cam + self.sun_pos * 1050
        self.moon.position = cam - self.sun_pos * 1000
        for ox, _, shine in world.pools:
            shine.setColorScale(1, 1, 1, 0.25 + 0.1 * math.sin(t * 1.5 + ox))
        for glow, size, phase in world.flames:
            glow.setScale(size * (1 + 0.12 * math.sin(t * 11 + phase) + 0.06 * math.sin(t * 23 + phase)))
        self.update_balloons(dt, t)
        self.indoor_dark += ((0.35 if self.indoors else 0.0) - self.indoor_dark) * min(1.0, dt * 4)
        self.hud.indoor.color = color.rgba(0.08, 0.05, 0.03, self.indoor_dark)
        for chest in world.chests:
            if not chest.opened:
                chest.halo.setScale(3.0 + 0.4 * math.sin(t * 3 + chest.x))
            elif chest.open_t < 1.0:             # lid swings up, overshoots a touch and settles
                chest.open_t = min(1.0, chest.open_t + dt * 1.8)
                u = chest.open_t
                chest.lid.setP(-105 * (smooth_step(u) + 0.12 * math.sin(math.pi * u) * (1 - u)))
        if dt > 0.04:   # the frame was slow - give the next couple of frames a break from building
            self.stream_clock = max(self.stream_clock, 0.03)

    def update_balloons(self, dt, t):
        """Balloons drift in slow circles; a shot-down balloon sinks, deflates and crashes."""
        for b in self.world.balloon_list:
            if b.state == "floating":
                b.drift += dt * 0.04
                x = b.anchor[0] + math.cos(b.drift) * 10
                z = b.anchor[1] + math.sin(b.drift) * 10
                ground = self.world.terrain_height(b.anchor[0], b.anchor[1])
                b.root.setPos(x, ground + BALLOON_HEIGHT + 1.5 * math.sin(t * 0.4 + b.drift * 7), z)
                b.root.setR(2.5 * math.sin(t * 0.6 + b.drift * 5))
            elif b.state == "falling":
                b.fall_speed = min(10.0, b.fall_speed + 5 * dt)
                pos = b.root.getPos()
                ground = self.world.ground(pos.x, pos.z)
                y = max(ground, pos.y - b.fall_speed * dt)
                b.root.setY(y)
                b.envelope.setSy(max(0.3, b.envelope.getSy() - dt * 0.12))     # the fabric sags as it empties
                b.root.setR(min(35.0, b.root.getR() + dt * 9))
                if random.random() < dt * 8:
                    self.particles.smoke(b.centre() - Vec3(0, 6 * (1 - b.envelope.getSy()), 0), 2, (0.35, 0.33, 0.3),
                                         0.8, 1.5, 2.0)
                if y <= ground:
                    b.state = "landed"
                    b.chest.locked = False
                    b.chest.x, b.chest.y, b.chest.z = pos.x, ground + 1.2, pos.z
                    self.particles.dust(Vec3(pos.x, ground + 0.5, pos.z), 16)
                    self.sfx.play("break", 0.9)
                    if math.hypot(pos.x - self.player.x, pos.z - self.player.z) < 150:
                        self.hud.say("The balloon crashed into the sand - its supplies are yours!", 3)

    def hit_balloon(self, balloon, damage, point):
        balloon.hp -= damage
        self.particles.smoke(point, 4, (0.85, 0.3, 0.25), 0.4, 0.6, 1.0)     # torn red fabric
        self.hit_time = 0.15
        self.sfx.play("hit", 0.7)
        if balloon.hp <= 0 and balloon.state == "floating":
            balloon.state = "falling"
            set_visible(balloon.flame, False)
            self.sfx.play("break", 1.0)
            self.hud.say("The balloon is going down! Follow it to the supplies.", 3)

    def update_hud(self, dt):
        hud = self.hud
        hud.bars["water"].scale_x = 0.35 * self.water / 100
        hud.flare_note.enabled = self.has_flare
        if self.has_flare:                       # the flare note glows like an ember
            glow = 0.5 + 0.5 * math.sin(self.elapsed * 4)
            hud.flare_note.color = color.rgb32(255, int(100 + 60 * glow), int(70 + 50 * glow))
        hud.bars["health"].scale_x = 0.35 * max(0.0, self.health) / 100
        hud.bars["sunburn"].scale_x = max(0.001, 0.35 * self.sunburn / 100)
        heat = max(0.0, (35 - self.water) / 35, (self.sunburn - 45) / 55)
        hud.heat.color = color.rgba(1, 1, 1, 0.65 * heat * (0.8 + 0.2 * math.sin(self.elapsed * 4)))
        hud.hurt.color = color.rgba(1, 1, 1, min(1.0, self.hurt_flash * 1.6))
        hud.hitmarker.color = color.rgba(1, 1, 1, min(1.0, self.hit_time * 6))
        hud.hitmarker.scale = 0.05 + self.hit_time * 0.1
        if hud.msg_time > 0:
            hud.msg_time -= dt
            hud.msg.color = color.rgba(1, 0.93, 0.78, min(1.0, hud.msg_time))
        else:
            hud.msg.color = color.rgba(1, 1, 1, 0)
        reload_text = "..." if self.reloading > 0 else None
        pistol_text = "%d|%d" % tuple(self.ammo["pistol"])
        rifle_text = "%d|%d" % tuple(self.ammo["rifle"])
        build_text = {"block": str(self.block_stock[self.block_kind]), "door": "x%d" % self.door_count,
                      "bed": "x%d" % self.bed_count}[self.build]
        counts = [build_text, "%d/%d" % (self.flask, FLASK_MAX),
                  reload_text if self.reload_weapon == "pistol" and reload_text else pistol_text,
                  reload_text if self.reload_weapon == "rifle" and reload_text else rifle_text,
                  "x%d" % self.bottles]
        extra = {"door": "x%d" % self.door_count, "bed": "x%d" % self.bed_count}    # inventory only
        if self.sleep_fade > 0:                  # waking up: the screen fades in from black
            self.sleep_fade = max(0.0, self.sleep_fade - dt)
        sinking = 0.85 * (1 - self.giving_up / GIVE_UP_TIME) if self.giving_up > 0 else 0.0   # (DIE: going dark)
        hud.fade.color = color.rgba(0, 0, 0, max(sinking, min(1.0, self.sleep_fade / 2)))
        for text, value in zip(hud.counts, counts):
            set_text(text, value)
        icon = self.textures.icons["blocks" if self.build == "block" else self.build]
        tint = color.rgb(*BLOCK_TYPES[self.block_kind][2]) if self.build == "block" else color.white
        if hud.slot_icons[0].texture != icon:                # the blocks slot shows a door or a bed when it builds one
            hud.slot_icons[0].texture = icon
        if hud.slot_icons[0].color != tint:
            hud.slot_icons[0].color = tint
            base = BLOCK_TYPES["sandstone"][2]           # the held block is modelled in sandstone colours
            scale = [t / b for t, b in zip(BLOCK_TYPES[self.block_kind][2], base)]
            self.view.items["blocks"].setColorScale(scale[0], scale[1], scale[2], 1)
        if self.inventory_open:
            for (group, name), button, count in hud.inv_entries:
                if group == "block":
                    set_text(count, str(self.block_stock[name]))
                    chosen = name == self.block_kind
                    texture = self.textures.slot_selected if chosen else self.textures.slot
                    if button.texture != texture:
                        button.texture = texture
                else:
                    set_text(count, extra[name] if name in extra else counts[SLOTS.index(name)])
        set_text(hud.stats, "Day %d   %s     Survived %s     Kills %d" % (
            self.day, self.clock_of_day(), self.clock_text(), self.kills))
        set_text(hud.fabric_text, "%d fabrics" % self.fabrics)
        yaw = self.player.rotation_y
        half = hud.compass_width / 2 - 0.03
        for text, bearing in hud.marks:
            rel = (bearing - yaw + 180) % 360 - 180
            text.enabled = abs(rel) < 95
            text.x = rel / 95 * half
        p = self.player.position
        nearest = None
        for kind, icon in hud.icons:
            if kind == "ruin":
                spots = [(x, z) for x, z, key in self.world.treasures if key not in self.world.looted]
            elif kind == "cave":
                spots = [(c[0], c[1]) for c in self.world.caves + self.world.mines
                         if (c[0], c[1]) not in self.caves_seen]
            elif self.water < 50 or self.flask == 0:
                spots = self.world.oases
            else:
                spots = []
            target = min(spots, key=lambda spot: math.hypot(spot[0] - p.x, spot[1] - p.z)) if spots else None
            if target is None or math.hypot(target[0] - p.x, target[1] - p.z) > 400:
                icon.enabled = False
                continue
            rel = (math.degrees(math.atan2(target[0] - p.x, target[1] - p.z)) - yaw + 180) % 360 - 180
            icon.enabled = abs(rel) < 95
            icon.x = rel / 95 * half
            d = math.hypot(target[0] - p.x, target[1] - p.z)
            if abs(rel) < 12 and (nearest is None or d < nearest):
                nearest = d
        for wp in self.waypoints:              # your waypoints are always on the compass
            rel = (math.degrees(math.atan2(wp.x - p.x, wp.z - p.z)) - yaw + 180) % 360 - 180
            ahead = abs(rel) < 95
            x = rel / 95 * half if ahead else math.copysign(half + 0.01, rel)   # behind you: pinned to the edge
            wp.icon.x, wp.label.x = x, x
            wp.icon.scale = 0.045 if ahead else 0.035
            wp.icon.color = color.white if ahead else color.rgba(1, 1, 1, 0.6)
            d = math.hypot(wp.x - p.x, wp.z - p.z)
            set_text(wp.label, ("%d m" % round(d)) if d < 1000 else ("%.1f km" % (d / 1000)))
            fade = clamp((d - 4.0) / 30.0, 0.0, 1.0)          # the beam fades away as you walk up to it
            wp.beam.setColorScale(fade, fade, fade, fade)
            set_visible(wp.beam, fade > 0.01)
            wp.glow.setAlphaScale(fade)                        # (and the glow at its foot, so it never blinds you)
            set_visible(wp.glow, fade > 0.01)
        q = self.partner if self.coop() else None       # co-op: your partner is always on the compass
        hud.partner_icon.enabled = hud.partner_label.enabled = q is not None
        if q is not None:
            if q["land"] == self.world.biome:
                rel = (math.degrees(math.atan2(q["x"] - p.x, q["z"] - p.z)) - yaw + 180) % 360 - 180
                ahead = abs(rel) < 95
                x = rel / 95 * half if ahead else math.copysign(half + 0.01, rel)
                d = math.hypot(q["x"] - p.x, q["z"] - p.z)
                label = "partner %s" % (("%d m" % round(d)) if d < 1000 else ("%.1f km" % (d / 1000)))
            else:                                       # in the other land: shown in the middle, greyed
                x, ahead, label = 0.0, False, "partner: in the %s" % q["land"]
            hud.partner_icon.x = hud.partner_label.x = x
            hud.partner_icon.alpha = 1.0 if ahead else 0.55
            set_text(hud.partner_label, label)
        if nearest is None:
            set_text(hud.distance, "")
        else:
            set_text(hud.distance, f"{round(nearest)} m")
        for c in self.world.caves + self.world.mines:   # a cave counts as found once you've been to its mouth
            if math.hypot(c[0] - p.x, c[1] - p.z) < 25:
                self.caves_seen.add((c[0], c[1]))
        boss = None
        for enemy in self.horde.active:
            if enemy.boss and not enemy.dead and (enemy.aware or math.hypot(enemy.x - p.x, enemy.z - p.z) < 30):
                boss = enemy
                break
        hud.boss_root.enabled = boss is not None
        # rock music for the wild moments: adrenaline, riding a motorcycle, a boss fight (and a few seconds after)
        if self.boost > 0 or self.riding is not None or boss is not None:
            self.rock_hold = 4.0
        else:
            self.rock_hold = max(0.0, self.rock_hold - dt)
        self.music.rock(self.rock_hold > 0)
        if self.gangs:                          # the gang that leaves first
            first = min(self.gangs, key=lambda entry: entry["clock"])
            left = max(0, math.ceil(first["clock"]))
            who = "Outlaws ride off" if first["riders"] and first["riders"][0].kind == "outlaw" else \
                "Motorcycle gang leaves"
            hud.gang_timer.text = "%s in %d:%02d" % (who, left // 60, left % 60)
            hud.gang_timer.y = 0.245 if boss is not None else 0.35      # under the boss bar when there is one
        elif hud.gang_timer.text:
            hud.gang_timer.text = ""
        if self.boost > 0:                      # adrenaline: a pulsing countdown above the hotbar
            hud.boost_timer.text = "ADRENALINE  %d" % math.ceil(self.boost)
            hud.boost_timer.scale = 1.4 + 0.12 * math.sin(self.elapsed * 12)
        elif hud.boost_timer.text:
            hud.boost_timer.text = ""
        if boss is not None and boss is not self.boss_heard:     # a war horn when a boss first faces you
            self.boss_heard = boss
            self.sfx.play("horn", 0.9)
        if boss is not None:
            set_text(hud.boss_name, BOSS_NAMES[boss.kind])
            hud.boss_bar.scale_x = max(0.001, 0.58 * boss.hp / boss.max_hp)


# --------------------------------------------------------------------------
def game_icon():
    """Draw the window icon (a sun over a dune) once and return it as a Panda3D path."""
    path = Path(tempfile.gettempdir()) / "sandbound_icon.ico"
    if not path.exists():
        img = Image.new("RGBA", (64, 64), (0, 0, 0, 0))
        draw = ImageDraw.Draw(img)
        draw.rounded_rectangle((0, 0, 63, 63), 12, fill=(250, 170, 90, 255))
        draw.ellipse((30, 8, 54, 32), fill=(255, 236, 150, 255))
        draw.polygon([(0, 46), (18, 34), (38, 42), (63, 30), (63, 63), (0, 63)], fill=(196, 120, 60, 255))
        img.save(path, sizes=[(16, 16), (32, 32), (48, 48), (64, 64)])
    return panda_path(path)


def main():
    if "--render-music" in sys.argv:     # the background composer process started by Music
        render_missing_songs()
        return
    app = Ursina(title="Sandbound - a desert survival game", icon=game_icon(), borderless=True, fullscreen=True,
                 development_mode=False)
    Game(app)
    app.run()


if __name__ == "__main__":
    main()
