"""An interval certificate for the minimum number of safe resets."""

from hashlib import sha256
from itertools import combinations, product
import json
import os
from pathlib import Path
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
W, H = 2400, 960
FONT = "Segoe UI"
INK, SLATE = "#102F48", "#3A5264"
TEAL, RUST = "#006862", "#A83D12"
HAIR, GUIDE = "#ADBFCA", "#D7E1E6"
INITIAL, ETA = 4, 1
LIMITS = (4, 2, 3, 2, 2)
TIMES = tuple(range(len(LIMITS)))
RESET_X = tuple(1160 + 282 * t for t in TIMES)
Y = tuple(351 + 134 * t for t in TIMES)


def run(resets):
    radius = INITIAL
    used = []
    for t in TIMES:
        if t in resets:
            radius = ETA
        used.append(radius)
        radius += 1
    return tuple(used)


def verify():
    """Derive the required intervals from single resets and test every subset."""
    bare = run(())
    required = {}
    for t in TIMES:
        if bare[t] <= LIMITS[t]:
            continue
        times = [s for s in range(t + 1) if run((s,))[t] <= LIMITS[t]]
        if not times or times != list(range(times[0], t + 1)):
            raise ValueError("A required set is not a nonempty closed interval")
        required[t] = (times[0], t)

    greedy = []
    radius = INITIAL
    for t in TIMES:
        if radius > LIMITS[t]:
            greedy.append(t)
            radius = ETA
        radius += 1

    feasible = []
    for bits in product((False, True), repeat=len(TIMES)):
        chosen = tuple(t for t in TIMES if bits[t])
        safe = all(r <= cap for r, cap in zip(run(chosen), LIMITS))
        hits = all(any(lo <= s <= hi for s in chosen) for lo, hi in required.values())
        if hits != safe:
            raise ValueError(f"Interval equivalence failed for {chosen}")
        if safe:
            feasible.append(chosen)

    witness = tuple(required[t] for t in greedy)
    if not all(b < c or d < a for (a, b), (c, d) in combinations(witness, 2)):
        raise ValueError("The lower-bound intervals overlap")
    if tuple(greedy) not in feasible or len(witness) != min(map(len, feasible)):
        raise ValueError("The schedule and the lower bound disagree")
    if (bare != (4, 5, 6, 7, 8) or greedy != [1, 3]
            or required != {1: (0, 1), 2: (0, 2), 3: (2, 3), 4: (3, 4)}):
        raise ValueError("Unexpected instance")
    return dict(initial=INITIAL, restored=ETA, safe_caps=LIMITS, no_resets=bare,
                required=required, greedy=greedy, greedy_radii=run(greedy),
                disjoint=witness, minimum_resets=len(witness),
                schedules_checked=2 ** len(TIMES), feasible_schedules=len(feasible))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def render(cache):
    for key in ("TMPDIR", "TEMP", "TMP"):
        os.environ[key] = str(cache)
    os.environ["MPLCONFIGDIR"] = str(cache / "matplotlib")
    import manim as m
    import manimpango
    import numpy as np

    if FONT not in manimpango.list_fonts():
        raise RuntimeError(f"Missing font {FONT}")
    case = verify()

    def pt(x, y):
        return np.array([(x - W / 2) / 100, (H / 2 - y) / 100, 0])

    class Intervals(m.Scene):
        def rect(self, x, y, width, height, color):
            shape = m.Rectangle(width=width / 100, height=height / 100, stroke_width=0,
                                fill_color=color, fill_opacity=1)
            self.add(shape.move_to(pt(x + width / 2, y + height / 2)))

        def rule(self, x, y, end, color=HAIR, width=2):
            self.rect(x, y - width / 2, end - x, width, color)

        def text(self, label, x, y, size, color=INK, bold=False, *, limit=None, left=False):
            value = m.Text(str(label), font=FONT, font_size=48, disable_ligatures=True,
                           color=color, weight="BOLD" if bold else "NORMAL")
            value.scale(size / self.cap)
            if limit and value.width * 100 > limit:
                value.scale_to_fit_width(limit / 100)
            value.move_to(pt(x, y) + (m.RIGHT * value.width / 2 if left else m.ORIGIN))
            if (value.get_left()[0] < -11.85 or value.get_right()[0] > 11.85
                    or value.get_top()[1] > 4.7 or value.get_bottom()[1] < -4.7):
                raise ValueError(f"Label exceeds frame: {label}")
            self.add(value)

        def hit(self, x, y):
            points = (pt(x, y - 31), pt(x + 31, y), pt(x, y + 31), pt(x - 31, y))
            self.add(m.Polygon(*points, fill_color=RUST, fill_opacity=1,
                               stroke_color="#FFFFFF", stroke_width=4))

        def interval(self, a, b, y, double):
            color = TEAL if double else INK
            if double:
                self.rule(a, y - 10, b, color, 8)
                self.rule(a, y + 10, b, color, 8)
            else:
                self.rule(a, y, b, color, 10)
            for x in (a, b):
                self.add(m.Circle(radius=0.158, stroke_width=0, fill_color=color,
                                  fill_opacity=1).move_to(pt(x, y)))

        def construct(self):
            self.cap = m.Text("H", font=FONT, font_size=48).height * 100
            # Constants and a shape-coded key. Every label uses the same typeface.
            self.text(f"r₀ = {INITIAL}", 120, 51, 40)
            self.text(f"η = {ETA}", 351, 51, 40)
            self.text("U(R) = R + 1", 695, 51, 40)
            for x in (238, 460, 973):
                self.rect(x, 24, 2, 54, HAIR)
            self.hit(1065, 51)
            self.text("Greedy resets at 1 and 3", 1125, 51, 35, RUST, True,
                      left=True, limit=560)
            self.interval(1788, 1894, 51, True)
            self.text("Disjoint intervals", 1940, 51, 35, TEAL, True, left=True, limit=424)
            self.rule(29, 106, 2371, INK, 3)

            # Header and vertical guides for possible reset times.
            self.text("Time t", 120, 196, 38, bold=True)
            self.text("Radius", 467, 152, 37, bold=True)
            self.rule(231, 196, 705)
            self.text("Safe cap", 344, 239, 32, SLATE)
            self.text("No resets", 590, 239, 32, SLATE)
            self.text("Required", 894, 164, 35, bold=True)
            self.text("interval", 894, 224, 35, bold=True)
            self.text("Reset time s", RESET_X[2], 153, 38, bold=True)
            self.rect(1060, 107, 2, 829, HAIR)
            self.rule(29, 285, 1060, INK, 3)
            self.rule(RESET_X[0], 285, RESET_X[-1], INK, 4)
            for s, x in zip(TIMES, RESET_X):
                chosen = s in case["greedy"]
                color = RUST if chosen else INK
                self.text(s, x, 229, 39, color, True)
                self.rect(x - 2, 269, 4, 32, color)
                if chosen:
                    for y in range(309, 918, 33):
                        self.rect(x - 2.5, y, 5, 18, RUST)
                else:
                    self.rect(x - 1.5, 301, 3, 608, GUIDE)

            # The highlighted disjoint pair is induced by the greedy decisions.
            for t, y in zip(TIMES, Y):
                if t:
                    self.rule(29, y - 67, 1060, GUIDE)
                self.text(t, 120, y, 43, bold=True)
                self.text(LIMITS[t], 344, y, 42)
                self.text(case["no_resets"][t], 590, y, 42)
                if t not in case["required"]:
                    self.text("None", 894, y, 36, SLATE)
                    continue
                lo, hi = case["required"][t]
                lower_bound = (lo, hi) in case["disjoint"]
                self.text(f"[{lo}, {hi}]", 894, y, 41, TEAL if lower_bound else INK, lower_bound)
                self.interval(RESET_X[lo], RESET_X[hi], y, lower_bound)
                for s in case["greedy"]:
                    if lo <= s <= hi:
                        self.hit(RESET_X[s], y)
            self.rule(29, 936, 2371, INK, 3)

    with m.tempconfig(dict(renderer="cairo", background_color="#FFFFFF",
                           pixel_width=W, pixel_height=H, frame_width=W / 100, frame_height=H / 100,
                           save_last_frame=True, write_to_movie=False, format="png",
                           media_dir=str(cache), images_dir=str(ROOT), output_file="piercing",
                           verbosity="ERROR", disable_caching=True)):
        Intervals().render()
    target = ROOT / "piercing.png"
    receipt = dict(python=sys.version.split()[0], manim=m.__version__,
                   manimpango=manimpango.__version__, numpy=np.__version__,
                   font=FONT, renderer="cairo", pixels=[W, H], instance=case,
                   figure=target.name, sha256=digest(target),
                   script_sha256=digest(Path(__file__)))
    (ROOT / "render.json").write_text(json.dumps(receipt, indent=2) + "\n",
                                       encoding="utf8", newline="\n")
    print(receipt["figure"], receipt["sha256"])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT, prefix="manim-") as work:
        cache = Path(work).resolve()
        if cache.parent != ROOT or not cache.name.startswith("manim-"):
            raise ValueError("Unexpected render directory")
        render(cache)
