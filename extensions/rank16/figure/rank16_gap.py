"""Draw the finite rank-16 audit with Manim Community's Cairo renderer."""

from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import runpy
import sys


HERE = Path(__file__).resolve().parent
DOMAIN = HERE.parent / "audit_domain.py"
STEM = "rank16_gap"
FONT = "Segoe UI"
W, H = 2400, 1380
INK, SLATE = "#102F48", "#3A5264"
TEAL, SAND, MIST, RUST = "#006862", "#F1CA78", "#D4E5EB", "#A83D12"
WHITE = "#FFFFFF"


def counts():
    """Check all three input hashes, then recount by row multiplicity."""
    output = StringIO()
    with redirect_stdout(output):
        runpy.run_path(str(DOMAIN), run_name="__main__")

    # For fixed minimum q, the other fifteen entries form a multiset
    # of size 15 drawn from q,...,4. Stars and bars gives this weight.
    rows = {q: comb(15 + 4 - q, 4 - q) for q in range(1, 5)}
    settings = list(product(range(1, 18), range(-2, 3), range(-2, 3)))
    totals = dict(certified=0, positive=0, ties=0, reversals=0)
    for q, weight in rows.items():
        for g, x, y in settings:
            gap = g + q * (x - y)
            if g > 4*q:
                if gap <= 0:
                    raise ValueError("Certified gap is nonpositive")
                label = "certified"
            else:
                label = "positive" if gap > 0 else "ties" if gap == 0 else "reversals"
            totals[label] += weight
    n = sum(totals.values())
    row_count = sum(rows.values())
    expected = dict(assignments=n, safe=totals["certified"], tie=totals["ties"],
                    reversal=totals["reversals"])
    if n != row_count * len(settings) or output.getvalue().splitlines()[-1] != (
            f"PASS {row_count} rows, per denominator {expected}"):
        raise ValueError("Grouped counts disagree with audit_domain.py")
    return dict(rows=row_count, settings=len(settings), sign_inputs=len(rows) * len(settings),
                per_denominator=n, uncertified=n - totals["certified"], **totals)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def render():
    data = counts()
    with TemporaryDirectory(prefix=".cairo-", dir=HERE) as cache:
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

        class LocalGap(m.Scene):
            def rect(self, x, y, width, height, color):
                self.add(m.Rectangle(width=width / 100, height=height / 100,
                                     fill_color=color, fill_opacity=1, stroke_width=0)
                         .move_to(pt(x + width / 2, y + height / 2)))

            def line(self, x, y, x2, y2, color, width=3):
                self.add(m.Line(pt(x, y), pt(x2, y2), stroke_width=width, color=color))

            def label(self, text, x, y, size, color=INK, *, bold=False, align=0, limit=None):
                obj = m.Text(text, font=FONT, font_size=48, disable_ligatures=True,
                             color=color, weight="BOLD" if bold else "NORMAL")
                obj.scale(size / self.cap)
                if limit and obj.width * 100 > limit:
                    obj.scale_to_fit_width(limit / 100)
                obj.move_to(pt(x, y) + align * m.RIGHT * obj.width / 2)
                if (obj.get_left()[0] < -W / 200 or obj.get_right()[0] > W / 200
                        or obj.get_top()[1] > H / 200 or obj.get_bottom()[1] < -H / 200):
                    raise ValueError(f"Outside frame: {text}")
                self.add(obj)

            def construct(self):
                self.cap = 100 * m.Text("H", font=FONT, font_size=48).height
                left, right = 48, W - 48
                width = right - left
                n, u = data["per_denominator"], data["uncertified"]
                fraction = data["positive"] / u
                self.label(f"After adding rank 16, {fraction:.0%} of uncertified gaps stay positive",
                           left, 80, 59, bold=True, align=1, limit=width)
                self.label("Exact integer grid    •    Two coordinates    •    Fixed denominator D = S₈ or S₁₆",
                           left, 179, 38, SLATE, align=1, limit=width)
                self.line(left, 240, right, 240, INK)
                self.label(f"{n:,} assignments per denominator", left, 312, 43,
                           bold=True, align=1)
                self.label(f"{data['rows']:,} ranked rows × {data['settings']:,} settings",
                           right, 312, 38, SLATE, align=-1)

                boundary = left + width * data["certified"] / n
                self.rect(left, 376, boundary - left, 180, TEAL)
                self.rect(boundary, 376, right - boundary, 180, SAND)
                for a, b, value, tag, condition, color in (
                    (left, boundary, data["certified"], "Certified", "g > 4q", WHITE),
                    (boundary, right, u, "Uncertified", "g ≤ 4q", INK)
                ):
                    x = (a + b) / 2
                    self.label(f"{value:,}", x, 435, 56, color, bold=True)
                    self.label(f"{tag}    {condition}", x, 510, 36, color, limit=b - a - 40)

                # Enlarge just the uncertified interval for the second bar.
                self.add(m.Polygon(pt(boundary, 556), pt(right, 556), pt(right, 780),
                                   pt(left, 780), fill_color="#FFF5DC", fill_opacity=1,
                                   stroke_width=0))
                self.line(boundary, 556, left, 780, "#AC873D")
                self.line(right, 556, right, 780, "#AC873D")
                self.label("Local gap after adding rank 16", left, 634, 41,
                           bold=True, align=1, limit=1025)
                self.label(f"Of {u:,} uncertified cases", right - 32, 721, 37,
                           bold=True, align=-1, limit=850)

                x = left
                for key, tag, fill, color in (("positive", "Positive", TEAL, WHITE),
                                               ("ties", "Tie", MIST, INK),
                                               ("reversals", "Reversal", RUST, WHITE)):
                    count = data[key]
                    span = width * count / u
                    self.rect(x, 780, span, 214, fill)
                    for y, text, size, bold in ((824, tag, 36, False),
                                                (888, f"{count:,}", 49, True),
                                                (954, f"{count / u:.1%}", 34, False)):
                        self.label(text, x + span / 2, y, size, color,
                                   bold=bold, limit=span - 18)
                    x += span

                self.label("Gap = [g + q(x − y)] / D", left, 1078, 41, align=1, bold=True)
                self.label("g > 4q exactly when the gap stays positive for every x, y.",
                           right, 1078, 36, align=-1, limit=1470)
                self.label("g = prior lead in numerator units (1–17)     q = rank-16 mass (1–4)     x, y ∈ {−2, −1, 0, 1, 2}",
                           left, 1162, 35, SLATE, align=1, limit=width)
                self.line(left, 1228, right, 1228, "#B3C4CD")
                self.label(f"Only {data['sign_inputs']:,} distinct (q, g, x, y) inputs. Each denominator gives the same signs.",
                           left, 1277, 34, SLATE, align=1, limit=width)
                self.label("This exhaustive grid counts repeated inputs. There are no independent model trials.",
                           left, 1340, 34, SLATE, align=1, limit=width)

        with m.tempconfig(dict(renderer="cairo", background_color=WHITE, pixel_width=W,
                               pixel_height=H, frame_width=W / 100, frame_height=H / 100,
                               save_last_frame=True, write_to_movie=False, format="png",
                               media_dir=cache, images_dir=str(HERE), output_file=STEM,
                               verbosity="ERROR", disable_caching=True)):
            LocalGap().render()

    target = HERE / f"{STEM}.png"
    receipt = dict(python=sys.version.split()[0], manim=m.__version__,
                   manimpango=manimpango.__version__, numpy=np.__version__,
                   pycairo=cairo.version, pillow=PIL.__version__,
                   font=FONT, renderer="cairo", pixels=[W, H], counts=data,
                   figure=target.name, sha256=digest(target),
                   script_sha256=digest(Path(__file__)), audit_domain_sha256=digest(DOMAIN))
    (HERE / "render.json").write_text(json.dumps(receipt, indent=2) + "\n",
                                      encoding="utf8", newline="\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    render()
