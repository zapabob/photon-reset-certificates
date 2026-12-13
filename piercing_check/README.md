# Post hoc check of restoration intervals

This is an additional deterministic check. It reuses the scheduling domain
of the earlier plan. The interval questions and their comparison program
were developed afterwards. Counts are exhaustive for this small domain.
They provide no sampling estimate or validation of a decoder.

## Offline reproduction

Use an installed Lean 4.36.0 at commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Python 3.10+ with the
standard library. Keep the source files byte-identical, including line
endings. Copy this directory, the seven Lean modules named in the JSON
under sibling `proofs/` and the two listed files under sibling `analysis/`.
From a writable copy of this directory run

```sh
python -I -S -B run_piercing.py --proofs ../proofs --analysis ../analysis
```

The runner checks the pinned hashes, builds seven imported modules in a
temporary directory with five jobs, and runs `lean -j 5 --run PiercingTest.lean`.
Use `--lean` to select an installed executable. For a shortcut, `--reuse`
takes a trusted local build from `proofs/audit.py`. That option verifies
the sources and report and trusts the compiled files. The default rebuilds
from sources and needs no saved Lean build. No network access or model is
required. Temporary build outputs are removed on exit. A passing run checks
`piercing_results.json` byte for byte or creates it if absent.

## What is compared

For each legal three-decision model the Lean harness calls the imported
`baseline`, `restored`, `miss` and `left`. It calls `bit`, `arrival`
and `used` on the actual greedy policy and on all eight fixed policy words.
The statements `Feasible` and `Pierces` are propositions. The harness
records the Boolean tests at each time and tracks the most recent prior
restoration to test interval membership. The independent Python oracle
computes all eight trajectories by direct threshold comparisons. It obtains
success sets from the single-restoration words and tests the complete sets
for holes before comparing their minima to Lean. For every word it checks
all three decisions, even after a prior failure, by intersecting the entire
set of restoration times with each required interval. It independently finds
the greedy word and selects the right endpoints of uncovered intervals.
The runner fails on any unexpected difference or coverage change.

The in-domain comparison covers 31,176 models, 93,528 left endpoints,
39,320 required intervals and 249,408 fixed action words. It compares
748,224 decision tests and 93,528 greedy choices. Exactly 150,379 words
are feasible and the same words hit every required interval.

## Outside-domain control

Take initial radius 3, floors (0, 2, 0, 0), thresholds (3, 2, 0), and
identity updates. The first floor step fails. At time 2 only a single
restoration at time 0 or 2 succeeds. Replacing this set by [0, 2] incorrectly
includes time 1. Both 010 and 110 then falsely appear
feasible. The interval rule selects 010 while the actual greedy policy
selects 011. These expected failures are checked separately from all totals.

## Record format

One ASCII line per model, lexicographic order with the last coordinate
varying fastest. The tag S denotes the legal domain and the final C line
is the control. The model key concatenates the initial radius, four floors,
three thresholds, three gains and three increments. Every numeric entry is
one decimal digit on these domains. Three time fields contain baseline
radius, demand bit and left endpoint followed by slash-separated vectors of
single-restoration radii and success bits. Nine policy fields follow in the
order greedy, 000 through 111. Each contains six slash-separated vectors
for actions, incoming radii, chosen radii, direct safety, earlier hit, and
absence of demand or a hit by this time. The runner compares every field,
normalizes only CRLF to LF and hashes both complete streams including the
control. The expected output starts with

```text
PASS 31177 records cb48ddb96fb6cbad350afdad975c07dfb6be35198636ea8c43575b237ef751ae
```
