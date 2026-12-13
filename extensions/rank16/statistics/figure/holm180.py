"""Draw an exact Holm family-size counterexample with Manim Community and Cairo."""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import runpy
import sys


HERE = Path(__file__).resolve().parent
STEM = "holm180"
FONT = "Segoe UI"
W, H = 2400, 1450
INK, SLATE = "#102F48", "#3A5264"
TEAL, WARM, HAIR, RUST = "#006862", "#FFF5DC", "#B3C4CD", "#A83D12"
WHITE = "#FFFFFF"
N = 180
ALPHA = Fraction(1, 20)


def require(condition, name):
    if not condition:
        raise ValueError(name)


def rejects(values):
    # Compute Holm's adjusted p-values and check the equivalent first step.
    running = Fraction(0)
    reject = False
    for rank, p in enumerate(sorted(values)):
        running = max(running, min(Fraction(1), (len(values) - rank) * p))
        reject |= running <= ALPHA
    require(reject == (min(values) <= ALPHA / len(values)), "first step")
    return reject


def counts():
    """Exhaust the 180 atoms using exact rational arithmetic."""
    atoms = []
    raw_columns = [[] for _ in range(9)]
    filled_columns = [[] for _ in range(9)]
    for x in range(N):
        raw = []
        for i in range(9):
            start, width = (3 * i, 3) if i < 3 else (i + 6, 1)
            raw.append(Fraction(width, N) if start <= x < start + width else Fraction(1))
        missing = x < 9
        full = raw[:3] + [Fraction(1)] * 6 if missing else raw
        reduced = raw[:3] if missing else raw
        for i in range(9):
            raw_columns[i].append(raw[i])
            filled_columns[i].append(full[i])
        require(min(full) == min(reduced), "changed minimum p")
        atoms.append(dict(missing=missing, numerator=int(N * min(full)),
                          fixed_m=len(full), reduced_m=len(reduced),
                          fixed=rejects(full), reduced=rejects(reduced),
                          separate=rejects(full[:3]) or rejects(full[3:])))

    # At every CDF jump the greatest tied rank divided by N is at most p.
    for col in raw_columns + filled_columns:
        require(all(Fraction(i, N) <= p for i, p in enumerate(sorted(col), 1)),
                "invalid marginal p-value")
    groups = []
    start = 0
    for record, block in groupby(atoms):
        end = start + len(list(block))
        groups.append(dict(lo=start, hi=end - 1, **record))
        start = end
    require([(g["lo"], g["hi"]) for g in groups] == [(0, 8), (9, 14), (15, 179)],
            "unexpected partition")
    rates = {}
    for key in ("fixed", "reduced", "separate"):
        total = sum(atom[key] for atom in atoms)
        rates[key] = dict(any_rejection=total, fwer=str(Fraction(total, N)))
    require([r["any_rejection"] for r in rates.values()] == [6, 15, 15], "error counts")
    require([i for i, atom in enumerate(atoms) if atom["fixed"] != atom["reduced"]]
            == list(range(9)), "changed decisions")
    return dict(atoms=N, alpha=str(ALPHA), marginal_checks=18, groups=groups, rates=rates)


def check_sources(data, pilot):
    receipt = json.loads((HERE.parent / "verification.json").read_text(encoding="utf8"))
    hashes = {name: digest(HERE.parent / name) for name in ("Holm180.lean", "Holm180.v")}
    require(hashes == receipt["sha256"], "source hashes differ from formal receipt")
    if pilot:
        path = list(sys.path)
        try:
            example = runpy.run_path(str(pilot.resolve()))["family_size_example"]()
        finally:
            sys.path[:] = path
        require(example == dict(points=N, all_marginals_superuniform=True,
                                fixed_9=data["rates"]["fixed"],
                                shrink_on_failure=data["rates"]["reduced"],
                                two_families_at_5_percent=data["rates"]["separate"]),
                "paired_pilot.py disagrees")
        hashes["paired_pilot.py"] = digest(pilot)
    return hashes


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def render(data, sources):
    for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[name] = "1"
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

        class Holm180(m.Scene):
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
                self.label("Shrinking Holm’s family can push the error rate above 5%",
                           left, 76, 59, bold=True, align=1, limit=width)
                self.label(f"Constructed example    •    {N} equally likely outcomes X    •    All nine null hypotheses are true",
                           left, 178, 37, SLATE, align=1, limit=width)
                self.line(left, 241, right, 241, INK)
                self.label("The family has three quality tests and six timing tests. Missing timing tests get p = 1 if kept.",
                           left, 309, 37, align=1, limit=width)
                self.label("For family size m, Holm rejects at least once if and only if the smallest p ≤ 0.05 / m.",
                           left, 388, 37, align=1, limit=width)

                cols = (206, 573, 998, 1528, 2098)
                for x, title in zip(cols, ("Outcome X", "Timing tests", "Smallest p",
                                           "Keep all nine", "Drop missing")):
                    self.label(title, x, 510, 40, bold=True)
                self.line(left, 564, right, 564, INK)
                for i, group in enumerate(data["groups"]):
                    y = 620 + 108*i
                    if group["fixed"] != group["reduced"]:
                        self.rect(left, y - 54, width, 108, WARM)
                    self.label(f"{group['lo']}–{group['hi']}", cols[0], y, 39, bold=True)
                    self.label("All missing" if group["missing"] else "Available",
                               cols[1], y, 38)
                    v = group["numerator"]
                    self.label("1" if v == N else f"{v}/{N}", cols[2], y, 40, bold=True)
                    for k, x in zip(("fixed", "reduced"), cols[3:]):
                        self.label(f"m = {group[k + '_m']}", x - 156, y, 35, SLATE)
                        self.label("Reject" if group[k] else "No rejection",
                                   x + 90, y, 36, RUST if group[k] else INK, bold=group[k])
                    self.line(left, y + 54, right, y + 54, INK if i == 2 else HAIR)

                self.label("Family-wise error probability", left, 971, 43, bold=True, align=1)
                self.label("Each square adds 1/180", right, 971, 36, SLATE, align=-1)
                # The scale runs from 0 to 10%. Every square spans one atom.
                origin, step = 572, 65
                cutoff = origin + step * float(N * ALPHA)
                self.label(f"{float(ALPHA):.0%} target", cutoff, 1023, 34, bold=True)
                for i, (key, tag, color) in enumerate((
                    ("fixed", "Keep all nine", TEAL), ("reduced", "Drop missing", RUST)
                )):
                    count = data["rates"][key]["any_rejection"]
                    y = 1114 + i * 130
                    self.label(tag, left, y, 39, color, bold=True, align=1)
                    for j in range(N // 10):
                        self.rect(origin + step*j + 4, y - 28.5, 57, 57,
                                  color if j < count else "#E0E9EF")
                    self.label(f"{count}/{N}  ≈  {count / N:.2%}", right, y, 46,
                               color, bold=True, align=-1, limit=546)
                self.line(cutoff, 1060, cutoff, 1300, INK, 5)
                self.line(left, 1326, right, 1326, HAIR)
                self.label("All nine p-values are individually valid. These exact probabilities use no model data.",
                           left, 1391, 36, SLATE, align=1, limit=width)

        with m.tempconfig(dict(renderer="cairo", background_color=WHITE, pixel_width=W,
                               pixel_height=H, frame_width=W / 100, frame_height=H / 100,
                               save_last_frame=True, write_to_movie=False, format="png",
                               media_dir=cache, images_dir=str(HERE), output_file=STEM,
                               verbosity="ERROR", disable_caching=True)):
            Holm180().render()

    target = HERE / f"{STEM}.png"
    receipt = dict(python=sys.version.split()[0], manim=m.__version__,
                   manimpango=manimpango.__version__, numpy=np.__version__,
                   pycairo=cairo.version, pillow=PIL.__version__,
                   font=FONT, renderer="cairo", pixels=[W, H], counts=data,
                   figure=target.name, sha256=digest(target),
                   script_sha256=digest(Path(__file__)), sources_sha256=sources)
    (HERE / "render.json").write_text(json.dumps(receipt, indent=2) + "\n",
                                      encoding="utf8", newline="\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--pilot", type=Path, help="also check a local Strata paired_pilot.py")
    cli.add_argument("--check-only", action="store_true", help="verify inputs without Manim")
    args = cli.parse_args()
    data = counts()
    sources = check_sources(data, args.pilot)
    if args.check_only:
        print(json.dumps(dict(counts=data, sources_sha256=sources)))
    else:
        render(data, sources)
