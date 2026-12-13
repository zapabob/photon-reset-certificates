# STOP controls and the limits of agreement

**STRICT_FAIL.** All 27 pairs returned the same output sequence. Only 25
pairs matched bit for bit on the first logit row. Only 20 matched all four
end-of-request fingerprints. The two criteria remain separate.

Run `python -I -B check.py` here after extracting the evidence ZIP. Python
3.10 or later suffices. Exit zero means the archived counts and the
**failed** strict verdict were reproduced. A changed file or inconsistent
summary fails the check. The script reads only [results.json](results.json),
a byte-for-byte copy of the [public Strata aggregate](https://github.com/zapabob/Strata/blob/78b407707e95efecb11277759546a651bc0b22be/research/certified-kv/control/stop-controls-summary.json).

| Phase | Pairs | Same output | Same first-row bits | All four fingerprints match |
| --- | ---: | ---: | ---: | ---: |
| Initial request and repeat | 9 | 9 | 9 | 9 |
| STOP boundaries and repeats | 9 | 9 | 9 | 4 |
| Alternate continuation | 3 | 3 | 3 | 3 |
| Two-token cap | 3 | 3 | 3 | 3 |
| Continuation after cap | 3 | 3 | 1 | 1 |

The [procedure](https://github.com/zapabob/Strata/blob/78b407707e95efecb11277759546a651bc0b22be/research/certified-kv/control/STOP_CONTROLS.md)
used a STOP process, a matched process with a one-token cap at the same
boundaries, and a fresh-prefill control. The 28 requests include six
resets and one longer coverage check. Seven shared cases give 21
cross-process pairs. Two within-process comparisons per process give
six more. These overlapping comparisons cannot serve as independent
statistical trials.

The script sums both partitions independently, checks the reported
coverage and reconstructs the strict verdict. Five boundary comparisons
differed in PLE history. A fingerprint after cancellation alone does
not establish that a subsequent request consumed the discarded history.
The two continuation comparisons with fresh prefill differed in GDN,
KV and pooled keys. The same pattern arose without STOP.

## What the public numbers establish

For each first-row pair let $e$ be its maximum absolute coordinate
difference. A top-two gap greater than $2e$ preserves a unique winner.
The aggregate reports this strict inequality in both directions for
27 of 27 pairs. For the two numerically unequal pairs the published
minimum gap, 12.120308, exceeds twice the maximum error, 1.143534
(rounded here). The checker compares the stored decimal extrema as
rationals. This single inequality suffices for those two pairs given
the reported extrema.

For the other 25 pairs equality implies $e=0$. A tie remains possible
in equal rows, so positive gaps there rely on the reported counts.
The public aggregate cannot independently reconstruct raw logits,
unrounded gaps, emitted sequences, fingerprint inputs or reuse decisions.
The [original offline replay](https://github.com/zapabob/Strata/blob/78b407707e95efecb11277759546a651bc0b22be/research/certified-kv/control/audit_stop_controls.py)
required private captures. No later logit rows were measured. The observed
bound does not predict the next decision.
