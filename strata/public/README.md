# Local Strata reference scores

**Partial run on 13 December 2026.** Three of eight planned prompts completed. Prompt 4 reached the 40-second socket read timeout. Collection stopped as planned, with no retry. Prompts 5–8 were never sent. The cause of the timeout was not determined. There are no measurements for the remaining five prompts.

The active service reported Strata 0.1.79 and a Qwen4-35B-A3B IQ3_S trunk. No server configuration was changed. All three completed calls used the eight-token cap, had finish category `length` and supplied eight visible entries. At all 24 entries the reported top scorer matched the emitted token by bytes and reported score. The minimum and maximum reported gaps were 2.509785 and 17.439360 nats. The minimum was position 3 of prompt 3.

| Hypothetical per-score radius (nats) | Gap > twice radius | Gap > twice radius + 0.000001 |
| --- | --- | --- |
| 0.01 | 24/24 | 24/24 |
| 0.1 | 24/24 | 24/24 |
| 0.5 | 24/24 | 24/24 |

For all rows, each initial run spanned the eight reported positions on each completed prompt. These are three short list or repetition prompts selected by the stopping rule. The 24 scores come from dependent positions in a partial run. Missing positions do not enter the denominator. The first three prompts may be substantially easier than later prompts.

The thresholds are hypothetical. Only the reference was measured. There is no measured state error, approximation error, readout gain, common-prefix comparison, PHOTON run or estimate of normal traffic. No external service was used.

## Replay

From this directory, run the following offline check with Python 3.10 or later.

```text
python -I -B gaps.py
```

It checks the frozen [plan](plan.json) and [protocol](PROTOCOL.md), recalculates [gaps.json](gaps.json) from [scores.jsonl](scores.jsonl) and checks equality. All numerical score and gap fields are integer millionths of a nat. Entry numbers start at one within each prompt. Each pair of results in `pass`, `passed` and `initial_runs` gives the plain and rounding-adjusted comparisons in that order. Outer arrays follow the three radii in the plan. Token bytes were compared during collection and removed. The offline check can verify the arithmetic from the recorded scores and admission labels. It cannot recheck the discarded bytes or regenerate the original model states.

Live collection is optional and separate. The script's `--collect` mode needs an idle Windows Strata service matching the plan on loopback port 8080 and its credential in an environment variable. It writes to a new directory. The collector preserves numeric rows received before a timeout. For the dataset here, the offline report function was applied to those saved rows after the timeout. Different software, load or model configurations can change both completion and scores.
