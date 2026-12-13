# Piercing a family of reset intervals

[The figure](piercing.png) is a 2,400 × 960 pixel static image. Place it at
155 × 62 mm (approximately 393 pixels per inch). The manuscript provides the
caption and number. The chart uses the decision time t for the rows and the
possible reset time s for the horizontal axis. Diamonds mark the intersections
of required intervals with the two selected times. The double lines distinguish
a disjoint pair even in grayscale.

## How to read the numbers

Start with radius 4. A reset sets the radius to 1 before scoring. The next
incoming radius equals the scoring radius plus 1. The safe caps at times 0
through 4 are (4, 2, 3, 2, 2). Without resets the scoring radii are (4, 5, 6, 7, 8),
so time zero requires no interval. For a decision t that needs a reset, the
last reset s must satisfy 1 + t − s ≤ cap[t]. This gives the closed integer
intervals [0, 1], [0, 2], [2, 3] and [3, 4].

Greedy resets at times 1 and 3 and scores at radii (4, 1, 2, 1, 2).
It hits all four intervals. The two disjoint intervals [0, 1] and [2, 3]
require at least two distinct resets. Together these facts certify the minimum.

## Reproduce

Copy [piercing.py](piercing.py) to a writable directory. With the packages and
font below installed, run the following PowerShell command.

```powershell
py -3 -B -X utf8 piercing.py
```

The script derives each interval from all possible single resets, tests all
32 action sequences for agreement between direct safety and interval coverage,
then checks the greedy decisions, disjointness and minimum count before drawing.
It writes `piercing.png` and [render.json](render.json), which records the
numbers, package versions and SHA-256 digests of the script and image. A
temporary directory beside the script holds the intermediate Manim files.

The original render used Windows x64, CPython 3.12.10, Manim Community 0.19.0,
ManimPango 0.6.0, NumPy 2.5.3, pycairo 1.27.0, Pillow 12.2.0 and Segoe UI in
regular and bold weights. Rendering uses Cairo and Pango. No TeX installation,
model, network connection or input data files are needed. Font versions and
graphics libraries can affect pixel-level reproduction.
