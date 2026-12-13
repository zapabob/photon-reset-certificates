# Executing the certified definitions on the fixed finite domains

Use an installed Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Python 3.10+ with its standard library. Preserve source bytes, including LF
line endings. From this directory in a writable copy of the artifact, run

```sh
python -I -S -B run_crosscheck.py --proofs ../proofs --analysis ../analysis
```

The default rebuilds six pinned proof modules in a temporary subdirectory,
then invokes `lean -j 5 --run Crosscheck.lean`. The working directory is
removed at exit. Set `--lean` to select an installed executable. An optional
shortcut, `--reuse ../replay/lean1`, requires a trusted local build made with
`proofs/audit.py`. It checks source digests and the audit report but trusts
the compiled files. Use the default for independent reproduction.

The driver executes the imported functions directly. The Python runner
independently enumerates the inputs, concrete outcomes and feasible prefixes.
It never imports the earlier Python transcription. It checks the pinned plan,
program and result files in `analysis` and compares all coverage counts and
five controls with the saved results. This additional implementation check
uses the domains fixed in the earlier plan.

| Tag | Records | Lean computation | Python reference |
| --- | ---: | --- | --- |
| B | 465 | `check`, `firstRival`, worst corner | 14,263 concrete rows, strict comparison |
| T | 28,393 | `checkTrace`, `diagnose`, all corners | 2,394,757 concrete traces, earliest time and rival |
| S | 31,176 | `run (model x) (policy x)` at lengths 0–3 | 249,408 action words, 124,704 prefix optima |
| C | 2 | same policy, two out-of-scope schedules | missing floor step and unequal prices |

For S, each one-rival test uses winner score `2T+1`, rival score zero and
error equal to the incoming radius. Each output state is the pair (reset
count, next radius), including the initial state. Python minimizes this pair
lexicographically over every feasible prefix, even those with infeasible
continuations. It checks that one path following the direct threshold rule
attains all prefix minima. Consecutive count differences encode its actions.
For C the policy is compared to the threshold path, with offline counts and
costs checked separately. The three score controls reuse B inputs.

The driver emits B, T, S, C in that order. Each ASCII line includes the input
and output. Space separates fields, commas separate numbers and semicolons
separate rows or states. A dash encodes absence or an empty group. A row key
lists winner, rivals and error. Rows are ordered by rival count, scores and
error. Traces use increasing horizon and Cartesian order. Schedule keys list
initial radius, floors, thresholds, gains and increments in Cartesian order.
Output is captured in memory. Only CRLF is normalized to LF. The comparison
requires each line to match before reporting SHA-256 digests. A mismatch,
missing record, extra record or changed saved report produces a nonzero exit.

A passing replay checks `crosscheck_results.json` byte for byte, or creates
it if absent. Expected output for both complete record streams is

```text
PASS 60036 records 69f9b5a769abebf7cca75f47cb501d340df1913f6b9dce921d39f829d453b7d4
```

This is a deterministic, bounded execution check. The driver, Lean runtime
and Python oracle are outside the kernel proof. Agreement gives no statistical
estimate and makes no claim about an actual model or storage system.
