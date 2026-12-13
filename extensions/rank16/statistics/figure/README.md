# How a changing Holm family affects false rejections

![Under the complete null, keeping nine positions rejects on six of 180 equally likely outcomes. Dropping missing tests rejects on fifteen, exceeding the 5% target.](holm180.png)

The table shows the first Holm decision for every outcome of the
[finite example](../README.md). The gold row is the only group whose
decision changes. The chart shows the probability of at least one
false rejection, or family-wise error rate. Its scale spans 0 to 10%.
Each square adds $1/180$ of probability. Nine squares reach the 5% target.
The squares count probability mass and have no assigned outcome indices.

## Why the cutoff changes

All nine null hypotheses hold in this construction. The first three
tests concern quality and the other six concern timing. On outcomes
$X=0,\ldots,8$, all timing results are missing. Keeping each position
with $p=1$ leaves the first cutoff at $0.05/9=1/180$. Dropping those
positions raises it to $0.05/3=3/180$. The minimum p-value on those
outcomes is exactly $3/180$, which passes the second cutoff by equality.

On the six outcomes $X=9,\ldots,14$, both rules keep all nine positions
and reject at equality. The remaining 165 outcomes cause no rejection.
The two exact probabilities are $6/180=1/30$ and $15/180=1/12$.
The figure rounds percentages to two decimal places.

This counterexample uses individually valid p-values and missingness
that depends on the outcome. It gives no estimate of failure rates or
timing effects in a model run. The separate policy of testing quality
and timing as two families at 5% each also gives $15/180$ here.
The receipt records this third check separately.

## Reproduction

Run in this folder, keeping the proof files and their receipt in
the parent directory. The first command checks the enumeration
with only Python's standard library. The second renders the image.

```powershell
py -3.12 -I -B -X utf8 holm180.py --check-only
py -3.12 -I -B -X utf8 holm180.py
```

For the recorded run, with local Strata and article checkouts under
one parent, use the additional comparison below.

```powershell
py -3.12 -I -B -X utf8 holm180.py --pilot ../../../../../Strata/research/moe-routing/statistics/paired_pilot.py
```

The [script](holm180.py) enumerates all atoms with exact rational
arithmetic and checks every ordered marginal p-value before and after
missing-value replacement. It computes Holm's adjusted p-values,
checks the first-step equivalence and groups adjacent identical
decisions. It verifies both proof source digests against the
[proof receipt](../verification.json). The proof checkers have their
own [reproduction steps](../README.md#recheck).

The optional `--pilot` argument runs `family_size_example()` in the
specified local Python script. It checks the complete-null counts for
all three policies and adds that script's hash to [render.json](render.json).
Omitting this option leaves the PNG unchanged and omits that hash.

Manim Community draws one still with Cairo and Segoe UI. The recorded
software versions, arithmetic results and hashes are in the receipt.
Two runs with the local Strata comparison and separate caches gave
byte-identical PNG files and receipts. The standalone check produced
the same arithmetic results.
The script uses a temporary cache. It needs no model, GPU, TeX or network
access. Font and graphics library changes can affect rasterization.
At 155 mm wide the image is about 94 mm tall and provides 393 pixels
per inch.
