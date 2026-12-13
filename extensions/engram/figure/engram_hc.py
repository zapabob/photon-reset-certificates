"""Render the Q4 Lite PLE data flow as one print-sized Manim Cairo still."""

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import sys


HERE = Path(__file__).resolve().parent
STEM = "engram_hc"
FONT = "Segoe UI"
W, H = 2400, 1512
INK, SLATE, WHITE = "#102F48", "#3A5264", "#FFFFFF"
TEAL, MINT = "#006862", "#DDF2EE"
RUST, GOLD = "#9C3B14", "#FFE6C6"
BLUE, MIST = "#245785", "#E2EDF7"
RULE = "#B2C7D0"
SOURCE = "7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e"


def geometry():
    """Encode the source geometry and check the discrete dependency offsets."""
    orders, heads, width, streams = (2, 3), 8, 2048, 4
    rows = heads * len(orders)
    taps = [-max(orders) * k for k in range(4)]
    windows = {str(n): list(range(1 - n, 1)) for n in orders}
    if width % rows or max(taps + sum(windows.values(), [])) > 0:
        raise ValueError("Invalid PLE dimensions or future input")
    return dict(token_offsets=windows, heads_per_order=heads, rows_read=rows,
                values_per_row=width // rows, injection_layer_zero_based=1,
                normalized_offsets=taps, streams=streams, optional_mix_offsets=[0])


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def render():
    data = geometry()
    os.environ.update(CUDA_VISIBLE_DEVICES="-1", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
    with TemporaryDirectory(prefix="manim-engram-") as cache:
        os.environ["MPLCONFIGDIR"] = str(Path(cache) / "matplotlib")
        import manim as m
        import manimpango
        import numpy as np
        import cairo
        import PIL

        if FONT not in manimpango.list_fonts():
            raise RuntimeError(f"Missing font {FONT}")

        def pt(x, y):
            return np.array([(x - W / 2) / 100, (H / 2 - y) / 100, 0])

        def arg(delta):
            return "t" if not delta else f"t−{-delta}"

        class EngramHC(m.Scene):
            def box(self, x, y, w, h, fill):
                self.add(m.Rectangle(width=w / 100, height=h / 100, fill_color=fill,
                                     fill_opacity=1, stroke_width=0).move_to(pt(x, y)))

            def path(self, *points, color=INK, arrow=False, width=4):
                """Draw a polyline with an optional fixed-size arrowhead."""
                nodes = [pt(*p) for p in points]
                if arrow:
                    tip = nodes[-1]
                    v = tip - nodes[-2]
                    v /= np.linalg.norm(v)
                    normal = np.array([-v[1], v[0], 0])
                    center = tip - .24 * v
                    nodes[-1] = center + .02 * v
                    self.add(m.Polygon(tip, center - .13 * normal, center + .13 * normal,
                                       stroke_width=0, fill_color=color, fill_opacity=1))
                self.add(m.VMobject(stroke_color=color, stroke_width=width)
                         .set_points_as_corners(nodes))

            def label(self, text, x, y, size=35, color=INK, *, bold=False, left=False, limit=None):
                label = m.Text(text, font=FONT, font_size=48, disable_ligatures=True,
                               color=color, weight="BOLD" if bold else "NORMAL")
                label.scale(size / self.cap)
                if limit and label.width * 100 > limit:
                    ratio = limit / (100 * label.width)
                    if ratio * size < 30:
                        raise ValueError(f"Too small for print: {text} ({ratio * size:.1f} px)")
                    label.scale(ratio)
                label.move_to(pt(x, y) + (m.RIGHT * label.width / 2 if left else m.ORIGIN))
                if (label.get_left()[0] < -W / 200 or label.get_right()[0] > W / 200
                        or label.get_top()[1] > H / 200 or label.get_bottom()[1] < -H / 200):
                    raise ValueError(f"Outside frame: {text}")
                self.add(label)

            def section(self, letter, title, y):
                self.path((56, y - 64), (W - 56, y - 64), color=RULE, width=2)
                self.box(88, y, 64, 64, INK)
                self.label(letter, 88, y, 32, WHITE, bold=True)
                self.label(title, 151, y, 39, bold=True, left=True, limit=2170)

            def lookup(self):
                self.section("A", "Read the static PLE table at input position t", 187)
                xs = {-2: 146, -1: 348, 0: 550}
                for delta, x in xs.items():
                    self.box(x, 343, 184, 96, MIST if delta else INK)
                    self.label(f"x({arg(delta)})", x, 341, 35, INK if delta else WHITE,
                               bold=True, limit=164)
                for order, y, edge, color in [(3, 266, 289, TEAL), (2, 420, 397, RUST)]:
                    positions = data["token_offsets"][str(order)]
                    for delta in positions:
                        self.path((xs[delta], edge), (xs[delta], y), color=color)
                    self.path((xs[min(positions)], y), (703, y), color=color, arrow=True)
                    heads = data["heads_per_order"]
                    self.label(f"{order}-gram", 810, y, 33, color, bold=True, limit=187)
                    self.label(f"{heads} heads", 1054, y, 33, color, limit=192)
                    self.path((1178, y), (1264, y), (1264, (y + 343) / 2),
                              (1321, (y + 343) / 2), color=color, arrow=True)
                    for index in range(heads):
                        self.box(1416, (y + 343) / 2 + 9 * (index - 3.5), 140, 6, color)
                self.label(f'{data["rows_read"]} rows', 1695, 303, 35, bold=True)
                self.label(f'{data["values_per_row"]} values each', 1695, 380, 33, limit=365)
                self.path((1900, 343), (1977, 343), arrow=True)
                self.box(2170, 343, 348, 177, MINT)
                self.label("One gate", 2170, 308, 35, TEAL, bold=True, limit=319)
                self.label("per HC stream", 2170, 379, 32, TEAL, limit=322)

            def update(self):
                layer = data["injection_layer_zero_based"]
                self.section("B", f"Add two terms to each HC stream at layer {layer} (zero-based)", 561)
                for x, width, label, fill, color in [
                    (233, 354, "HC input", MIST, INK),
                    (794, 476, "Gated value", MINT, TEAL),
                    (1461, 561, "SiLU(causal conv)", GOLD, RUST),
                    (2119, 450, "Updated HC", INK, WHITE),
                ]:
                    self.box(x, 694, width, 109, fill)
                    self.label(label, x, 694, 35, color, bold=True, limit=width - 40)
                for x, op in [(483, "+"), (1106, "+"), (1818, "=")]:
                    self.label(op, x, 694, 50, bold=True)
                self.path((794, 748), (794, 923), (987, 923), color=TEAL, arrow=True)
                self.label("RMS normalization", 520, 838, 34, TEAL, limit=503)
                for k, delta in enumerate(data["normalized_offsets"]):
                    x = 1124 + k * 257
                    self.box(x, 923, 225, 91, MINT if not delta else MIST)
                    self.label(f"u({arg(delta)})", x, 923, 34, TEAL if not delta else INK,
                               bold=True, limit=194)
                    self.path((x, 878), (x, 829), color=RUST)
                self.path((1124, 829), (1895, 829), color=RUST)
                self.path((1461, 829), (1461, 759), color=RUST, arrow=True)
                self.label("Normalized", 2057, 889, 32, SLATE, left=True, limit=283)
                self.label("history", 2057, 951, 32, SLATE, left=True)

            def downstream(self):
                self.section("C", "The optional HP mixer acts only on the four streams at t", 1075)
                self.box(248, 1235, 384, 132, MIST)
                self.label("HC residual", 248, 1235, 35, bold=True, limit=355)
                for i in range(data["streams"]):
                    y = 1175 + i * 40
                    for start, end in [(440, 594), (1175, 1329)]:
                        self.path((start, y), (end, y), color=BLUE, arrow=True)
                self.box(891, 1235, 568, 190, MINT)
                self.label("4 × 4 HP mixer", 891, 1197, 35, TEAL, bold=True)
                self.label("Doubly stochastic", 891, 1271, 33, TEAL, limit=534)
                self.box(1503, 1235, 322, 132, MIST)
                self.label("FFN write", 1503, 1235, 34, bold=True, limit=284)
                self.path((1664, 1235), (1742, 1235), arrow=True)
                self.label("Later", 1871, 1200, 34)
                self.label("layers", 1871, 1270, 34)
                self.path((1989, 1235), (2067, 1235), arrow=True)
                self.box(2213, 1235, 262, 160, INK)
                self.label("Next", 2213, 1200, 35, WHITE, bold=True)
                self.label("token", 2213, 1270, 35, WHITE, bold=True)

            def construct(self):
                self.cap = 100 * m.Text("H", font=FONT, font_size=48).height
                self.label("Q4 Lite injects n-grams into four HC streams", 55, 60, 51,
                           bold=True, left=True, limit=2290)
                self.lookup()
                self.update()
                self.downstream()
                self.path((56, 1377), (W - 56, 1377), color=RULE, width=2)
                self.label("This path uses only the prefix through t. QSA reads a separate KV cache.",
                           56, 1440, 38, SLATE, bold=True, left=True, limit=2288)

        with m.tempconfig(dict(renderer="cairo", background_color=WHITE, pixel_width=W,
                               pixel_height=H, frame_width=W / 100, frame_height=H / 100,
                               save_last_frame=True, write_to_movie=False, format="png",
                               media_dir=cache, images_dir=str(HERE), output_file=STEM,
                               verbosity="ERROR", disable_caching=True)):
            EngramHC().render()

    target = HERE / f"{STEM}.png"
    receipt = dict(python=sys.version.split()[0], manim=m.__version__,
                   manimpango=manimpango.__version__, numpy=np.__version__,
                   pycairo=cairo.version, pillow=PIL.__version__, font=FONT,
                   renderer="cairo", pixels=[W, H], width_mm=160,
                   strata_source=SOURCE, geometry=data,
                   figure=target.name, sha256=digest(target),
                   script_sha256=digest(Path(__file__)))
    (HERE / "render.json").write_text(json.dumps(receipt, indent=2) + "\n",
                                      encoding="utf8", newline="\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    render()
