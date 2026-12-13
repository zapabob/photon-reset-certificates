# The query cost of validating a reset schedule

At time t the free choice has code 0 and a paid reset at s has code s+1.
The immediate reset t+1 is known to pass. All other bits are independent
oracle inputs. The promise is upward closure of the **feasible family of
schedules**. The output for a frontier query is the vector of minimum
reachable codes, one per decision.

For N positive and M = N(N+1)/2 the deterministic worst cases are as follows.

| Task | Upward closure promised | Exact queries | Witness |
| --- | --- | ---: | --- |
| Return a minimum count or one optimal schedule | Yes | N | Drop any free cell of an all-accepting table |
| Report all minima | Yes | 2N−1 | Each row accepts just t and t+1 in code space |
| Recognize upward closure | No | M−(N mod 2) | A nonzero alternating sum after fixing one bit for odd N |
| Recognize and return all minima on success | No | M | Every unknown cell matters on the all-accepting input |

The empty table requires zero queries. No bound counts evaluations
inside one oracle call. A compressed representation with accessible
transition structure changes the model.

## Independent checks

Use Python 3.12 with the standard library. From this directory run

~~~sh
python -I -B scan.py
python -I -B oracle.py
~~~

[scan.py](scan.py) compares both scans with the set recurrence. It
checks the two one-cell adversaries, the paid-zero example and a
reachable hole. [oracle.py](oracle.py) directly evaluates all schedules
on every table through five decisions. It checks the strongest subfamily
closed under adding payments, the sign sum, all four algorithms and
their maxima. For up to four rows it also minimizes decision-tree depth
recursively over all remaining binary queries. Results must match
[queries.json](queries.json) and [oracle.json](oracle.json) byte for byte.
A null minimax entry marks an omitted computation. Counts are deterministic.

## Kernel boundary

[Lean](ReachScan.lean) and [Coq](ReachScan.v) index the first decision
by row 1, leaving row 0 for initialization. They establish the scan
specification, candidate interval, first feasible code, exact no-hole
condition and telescoping cost. The function walk charges even a known
successful diagonal lookup. Under the prefix-suffix hypothesis,
walkBound gives N plus the final code, hence at most 2N. Skipping known
diagonals saves a query if the last code is N. The sharper bounds,
signed lower bound and conservative subfamily argument in the paper
are mathematical proofs outside these kernels.

The [combined receipt](verification.json) covers five theorems and seven
definitions in each kernel. Check them again with Lean 4.36.0, Coq 8.16.1
and a new output file.

~~~sh
python -I -B run.py --report new-report.json
~~~

Use --lean to select a binary and --coq-image for a prebuilt offline
image. The runner imports the [shared checker](../speculative/run.py).
The empty global dependency reports retain all explicit hypotheses.
