# Finite falsification plan for score and reset certificates

This deterministic plan fixes the domain and decision rules before running the
enumeration. Record the SHA-256 digest of these exact bytes in
`deterministic_plan.sha256`. The standard-library Python checker will verify it
before any comparisons. No random draws, fitted parameters, significance tests,
model calls, network access or timing comparisons enter the results. Counts
describe finite sets, with no interpretation as independent statistical trials.

## Scope

The executable side transcribes the definitions below in Python. The reference
side enumerates concrete score arrays or action sequences independently. This
checks the finite correspondence of two implementations. It cannot replace a
kernel proof or establish facts about a checkpoint. The source snapshots are
identified by SHA-256.

| Lean module | SHA-256 |
| --- | --- |
| PhotonRecGenRobust | `4ded4c77f734120bf82eb02a4a6dd75d310604589d38e0ca908e1311444421d8` |
| PhotonRecGenTrace | `fb3755aac4092fbca3895b94f5533bc372b4bc43c4145220686a8ce8597e8923` |
| PhotonRecGenSchedule | `08beae1a8a792e9820819084ee87c4456c2f66b887f2df8018e8525f3bc208e4` |

## Integer score boxes

A reference row has a proposed winner u, n indexed rivals v and error radius e.
The checker passes exactly when u > v[j] + 2e for every j. Its diagnostic is the
least failing index, or none. Admit scores a satisfying a ≥ 0 and |a − x| ≤ e
separately for every reference score x. Enumerate their entire Cartesian product,
including ties and initially nonwinning proposals. In each concrete row compare
the perturbed winner directly with every rival. A tie is a failure. Test universal
success and the least index that can fail. Also verify admissibility of the single
corner (max(0, u − e), v[j] + e for all j) and that it realizes the diagnostic.

Use n in {0, 1, 2}, scores in {0, 1, 2, 3, 4} and e in {0, 1, 2}. These give
3 × (5 + 25 + 125) = 465 reference rows. The respective totals of allowed values
over one score coordinate are 5, 14 and 22. Summing s + s² + s³ over those three
s gives 14,263 concrete rows.

## Fixed-prefix traces

Independently choose a reference row at each time using n in {0, 1, 2}, scores
in {0, 1, 2, 3} and e in {0, 1}. Use each horizon N in {0, 1, 2}. There are
168 reference rows and 1,547 concrete rows counting reference labels per slot.
This gives 1 + 168 + 168² = 28,393 reference traces and
1 + 1,547 + 1,547² = 2,394,757 concrete traces. Count the empty trace once.
Every full product includes all choices after any earlier failure.

The trace checker scans for the first rejecting time and the least failing rival
at that time. Compare its result with the lexicographically earliest failure over
the full concrete product. A row's direct comparisons may be cached once for
each concrete row. Traverse the full product without dropping multiplicities.
Check that the joint corner attains the same diagnostic. The success criterion
is strict victory at every time on every allowed table. Every entry refers to
its fixed reference prefix, including entries after an earlier divergence.

## Schedules

Use N = 3, initial radius r0 in {0, 1, 2, 3}, four floors eta[0..3] in {0, 1},
and three independently selected thresholds T[t] in {0, 1, 2}, gains L[t] in
{0, 1} and increments d[t] in {0, 1}. This gives 4 × 2⁴ × 3³ × 2³ × 2³ =
110,592 parameter tuples before filtering. Retain exactly the tuples with
r0 ≥ eta[0], eta[t] ≤ T[t] and eta[t+1] ≤ U[t](eta[t]) for t = 0, 1, 2,
where U[t](r) = L[t] r + d[t]. These updates are monotone. The terminal floor
applies after the last transition. Downward-closed safety is r ≤ T[t].
Implement greedy safety by a one-rival score test with u = 2T[t] + 1,
v[0] = 0, e = r. Cross-check this encoding against the direct threshold test.

At each time, greedy resets exactly when the incoming radius fails. Resetting
replaces the radius by eta[t] before the safety test and costs one. Update the
chosen radius after the decision. Independently run all eight fixed action
sequences through all three updates, even after failures. At prefix lengths
0 through 3 check the floor for every trajectory. For every feasible prefix
check greedy feasibility, no larger greedy reset count and, at equal counts,
no larger greedy next radius. Compare each greedy prefix state with the
lexicographic minimum (count, radius) over feasible action prefixes. Report
full trajectories and prefix visits with multiplicity, and also distinct
prefixes counted once per parameter tuple. Check the final minimum count.

## Controls outside the claims

1. Remove the floor-step law only. Use r0 = 3, eta = (0, 2, 0, 0), identity
   updates and T = (3, 2, 0). Expect two greedy resets against one offline.
2. Price resets unequally. Use r0 = 1, eta = (0, 0, 0), identity updates,
   T = (1, 0) and costs (1, 2). Expect one reset for both policies, with
   greedy cost two against minimum cost one.
3. Restrict errors to a common shift in {−1, 0, 1} for u = 2, v = 1, e = 1.
   All three shifted pairs preserve order although the independent box fails.
4. At u = 3, v = 1, e = 1 the corner ties at (2, 2). A deliberately weak
   comparator using ≥ would incorrectly accept this case.
5. At u = 1, v = 0, e = 2 the lower endpoint clips to zero and the corner
   (0, 2) reverses the proposed order.

## Decision rule and reproduction

Run `python -I -S -B deterministic_check.py` from this directory. The program
must exit nonzero on the first discrepancy, missing control response, changed
plan digest or coverage mismatch. An in-domain discrepancy falsifies agreement
on that input. Control failures identify a defective test or scope assumption.
Passing controls are excluded from the in-domain totals. Write a compact,
deterministically ordered `deterministic_results.json` only on success. Include
the plan and program digests. A replay must reproduce the result bytes exactly.
