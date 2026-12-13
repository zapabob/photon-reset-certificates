"""Render the reset-floor example locally with Manim Community and Cairo."""

from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
CACHE = ROOT / "cache"
CACHE.mkdir(exist_ok=True)
for key in ("TMPDIR", "TEMP", "TMP"):
    os.environ[key] = str(CACHE)
os.environ["MPLCONFIGDIR"] = str(CACHE / "matplotlib")

import manim as m
import manimpango
import numpy as np


W, H = 2400, 1120
STEM = "reset_floor"
FONT = "Segoe UI"
INK = "#102F48"
SLATE = "#3A5264"
TEAL = "#006862"
RUST = "#A83D12"
HAIR = "#B3C4CD"
WARM = "#FFF3EC"
COLUMNS = (650, 1200, 1750)
LIMITS = (3, 2, 0)
ETA = (0, 2, 0)
INITIAL = 3
GAIN = 1


def trajectory(bits=None):
    incoming = INITIAL
    history = []
    for t, limit in enumerate(LIMITS):
        reset = incoming > limit if bits is None else bits[t]
        used = ETA[t] if reset else incoming
        if 2 * GAIN * used >= 2 * limit + 1:
            return None
        history.append((incoming, used, reset))
        incoming = used
    return history


def scenario():
    greedy = trajectory()
    early = trajectory((True, False, False))
    feasible = [b for b in product((False, True), repeat=3) if trajectory(b) is not None]
    assert greedy == [(3, 3, False), (3, 2, True), (2, 0, True)]
    assert early == [(3, 0, True), (0, 0, False), (0, 0, False)]
    assert min(map(sum, feasible)) == 1 and ETA[1] > ETA[0]
    return greedy, early


def pt(x, y):
    return np.array([(x - W / 2) / 100, (H / 2 - y) / 100, 0])


class FloorExample(m.Scene):
    """Coordinates in output pixels with the origin in the upper left."""

    def rule(self, x, y, end_x, end_y, color=HAIR, width=2):
        self.add(m.Line(pt(x, y), pt(end_x, end_y), stroke_width=width, color=color))

    def fill(self, x, y, width, height, color):
        self.add(m.Rectangle(width=width / 100, height=height / 100,
                             fill_color=color, fill_opacity=1, stroke_width=0)
                 .move_to(pt(x + width / 2, y + height / 2)))

    def arrow(self, x, y, end, color=INK, width=5):
        self.rule(x, y, end - 14, y, color, width)
        self.add(m.Polygon(pt(end, y), pt(end - 24, y - 15), pt(end - 24, y + 15),
                           fill_color=color, fill_opacity=1, stroke_width=0))

    def label(self, text, x, y, size, color=INK, *, bold=False, left=False, limit=None):
        # A shared font scale keeps digits, capitals and lowercase text consistent.
        obj = m.Text(str(text), font=FONT, font_size=48, disable_ligatures=True,
                     color=color, weight="BOLD" if bold else "NORMAL")
        obj.scale(size / self.scale_base)
        if limit and obj.width * 100 > limit:
            obj.scale_to_fit_width(limit / 100)
        obj.move_to(pt(x, y) + (m.RIGHT * obj.width / 2 if left else m.ORIGIN))
        if (obj.get_left()[0] < -11.85 or obj.get_right()[0] > 11.85
                or obj.get_top()[1] > 5.5 or obj.get_bottom()[1] < -5.5):
            raise ValueError(f"Label exceeds frame: {text}")
        self.add(obj)

    def construct(self):
        greedy, early = scenario()
        self.scale_base = 100 * m.Text("H", font=FONT, font_size=48).height
        left, side = 40, 2183
        self.rule(2000, 17, 2000, 1089)
        self.rule(32, 100, 2368, 100, INK, 3)
        self.label("Decision", left, 48, 41, bold=True, left=True)
        self.label("Setup", side, 48, 41, bold=True)
        for t, x in enumerate(COLUMNS):
            self.label(f"t = {t}", x, 48, 45, bold=True)
        self.label("Winner vs. rival", left, 162, 36, SLATE, left=True)
        self.label("Safe radius", left, 244, 36, SLATE, left=True)
        for x, limit in zip(COLUMNS, LIMITS):
            self.label(f"{2 * limit + 1} vs. 0", x, 162, 37)
            self.label(f"r ≤ {limit}", x, 244, 38, bold=True)
        self.label("r₀ = 3", side, 170, 39)
        self.label("g = 1", side, 258, 39)
        self.label("Uₜ(r) = r", side, 346, 39)

        self.fill(32, 300, 1936, 207, WARM)
        self.label("Reset radius", left, 351, 36, left=True)
        for x, tag in zip(COLUMNS, ("η₀ = 0", "η₁ = 2", "η₂ = 0")):
            self.label(tag, x, 351, 40, RUST if x < COLUMNS[2] else INK, bold=True)
        self.arrow(787, 351, 1063, RUST, 4)
        self.rule(925, 351, 925, 397, RUST, 3)
        self.label("Floor condition fails", left, 451, 35, RUST, bold=True, left=True)
        self.label("η₁ = 2  >  U₀(η₀) = 0", 925, 451, 41, RUST, bold=True)

        self.label("Policy", left, 569, 41, bold=True, left=True)
        self.label("Radius before and after each decision", 1200, 569, 36, SLATE)
        self.label("Resets", side, 569, 41, bold=True)
        self.rule(32, 623, 2368, 623, INK, 3)
        self.rule(32, 856, 2368, 856)
        self.rule(32, 1090, 2368, 1090, INK, 3)
        for name, y, row in (("Greedy", 739, greedy), ("Early reset", 973, early)):
            self.label(name, left, y, 45, bold=True, left=True, limit=395)
            self.label(sum(reset for _, _, reset in row), side, y, 79, bold=True)
            for x, (before, after, reset) in zip(COLUMNS, row):
                color = RUST if reset else TEAL
                self.label(before, x - 112, y - 34, 57)
                self.arrow(x - 56, y - 34, x + 56, color, 6)
                self.label(after, x + 112, y - 34, 57, color, bold=True)
                self.label("Reset" if reset else "Keep", x, y + 51, 35, color, bold=True)
            for x in COLUMNS[:-1]:
                self.rule(x + 174, y - 34, x + 376, y - 34, HAIR, 3)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def render():
    if FONT not in manimpango.list_fonts():
        raise RuntimeError(f"Missing font {FONT}")
    with m.tempconfig(dict(renderer="cairo", background_color="#FFFFFF",
                           pixel_width=W, pixel_height=H, frame_width=W / 100, frame_height=H / 100,
                           save_last_frame=True, write_to_movie=False, format="png",
                           media_dir=str(CACHE), images_dir=str(ROOT), output_file=STEM,
                           verbosity="ERROR", disable_caching=True)):
        FloorExample().render()
    target = ROOT / (STEM + ".png")
    receipt = dict(python=sys.version.split()[0], manim=m.__version__,
                   manimpango=manimpango.__version__, numpy=np.__version__,
                   font=FONT, renderer="cairo", pixels=[W, H],
                   figure=target.name, sha256=digest(target),
                   script_sha256=digest(Path(__file__)))
    (ROOT / "render.json").write_text(json.dumps(receipt, indent=2) + "\n",
                                       encoding="utf8", newline="\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    render()
