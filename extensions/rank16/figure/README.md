# What the rank-16 certificate leaves open

![Of 411,825 assignments per denominator, 297,825 satisfy the strict uniform test. Among 114,000 others, 91,200 gaps stay positive, 9,690 tie and 13,110 reverse.](rank16_gap.png)

The upper bar counts every assignment for one fixed denominator. The lower
bar expands only the gold segment. Its percentages use 114,000 as their
denominator. At a print width of 155 mm the image is about 89 mm tall
and provides 393 pixels per inch. Labels give counts and signs directly.

## Scope

Hold the first fifteen terms and the denominator $D$ fixed. Compare two
coordinates whose lead before adding rank 16 is $g/D$. The new term
has mass $q$ and coordinates $x,y$. The signed gap becomes

$$
  \frac{g + q(x-y)}{D},\qquad D\in\{S_8,S_{16}\}.
$$

Here $S_k$ sums the first $k$ masses. Both denominators are positive.
The smallest numerator over the grid occurs at $x=-2,y=2$ and equals
$g-4q$. Thus the gap stays positive for **every** pair exactly when
$g>4q$. At equality the corner ties. Below it the corner reverses.
Many other pairs retain a positive gap. See the
[local theorem and its limits](../route/README.md).

Each row is a nonincreasing sequence of sixteen masses in $\{1,2,3,4\}$.
For a fixed minimum $q$, the remaining fifteen entries form a multiset
over $5-q$ values. Their multiplicity is $\binom{19-q}{4-q}$.
The four multiplicities are 816, 136, 16 and 1. Each row contributes
$17\times5\times5=425$ assignments from $g=1,\ldots,17$ and
$x,y=-2,\ldots,2$. The signs depend on just $4\times425=1,700$
distinct inputs. Both denominator choices repeat the same signs.

The 80% figure is the exact ratio $91,200/114,000$ with this row
multiplicity. It estimates neither a model success probability nor a
token agreement rate. The grid has no random sampling, fitted weights,
downstream routing or hardware measurements.

## Reproduction

Use the checked-out directory structure. From this folder run

```powershell
py -3.12 -I -B -X utf8 rank16_gap.py
```

The [renderer](rank16_gap.py) first runs [the full domain check](../audit_domain.py)
to verify all three independent audit stream hashes. It then counts again
with the multiset formula, verifies the totals and draws the bars to scale.
Manim Community renders one still with Cairo. It needs no GPU, TeX, model
or network access. The script writes `rank16_gap.png` and
[render.json](render.json) beside itself, using a temporary cache.

The receipt records the software versions, counts, pixel dimensions and
SHA-256 hashes for both scripts and the image. Two runs on Windows with
separate temporary caches produced byte-identical PNGs and receipts.
The recorded build used Segoe UI regular and bold. Font or graphics
library changes may affect rasterization even when counts agree.
