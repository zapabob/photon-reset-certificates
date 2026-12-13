# Which errors can a state reset remove?

This supplement extends version 1.2 of
[Minimum-Reset Certificates](https://doi.org/10.5281/zenodo.25150207).
That archive remains unchanged. This experiment compares stored rows.
It supplies no model answers or benchmark of disk traffic.

## A static table can change the winning token

Fix the same token history, vocabulary and score convention. Let $z$ use
the reference state and table, $y$ the approximate state and reference
table, and $q$ the same approximate state with a replacement table. These
are final scores. Suppose $|z_i-y_i|\le a$ and $|y_i-q_i|\le b$ for all
tokens. A reference winner $w$ stays the unique winner if

$$z_j+2(a+b)<z_w\quad\text{for every }j\ne w.$$

The triangle inequality gives the bound $a+b$ per coordinate. In the worst
case the competitor gains that much and the winner loses that much.
With the state exactly restored, $z=y=(2,1)$ and $q=(1,2)$ satisfy
$a=0,b=1$ and reverse the winner. At $z=y=(2,0)$, $q=(1,1)$ the gap
equals twice the bound and uniqueness fails.

[Lean 4](TableGap.lean) and [Coq](TableGap.v) prove these four statements
over natural scores with a common offset and scale. The [receipt](verification.json)
checks four theorems and three definitions per kernel, including fresh
imports and Coq's independent checker. The reported global axiom sets
are empty. Both score bounds remain hypotheses. The two examples are
abstract score rows, not measured logits. For a growing prefix one must
include any table-induced change to persistent state in the next bound.
Neither a median row error nor an observed speed can supply $b$.

## Matched row measurement

The [plan and draws](https://github.com/zapabob/photon-reset-certificates/tree/f6ae6923cb789b190b1510f46c450d6f9734f406/extensions/engram)
preceded retrieval of the sampled vectors. We queried three tables at a
[single public revision](https://huggingface.co/unsloth/Qwen4-35B-A3B-GGUF/tree/3260a77d6f04ad2a5b227b1915b6a1d148140fad/engram).
Each has 160,003,584 rows of 128 values. Each file has 192 bytes before
the tensor. The logical gather below counts 16 row requests per input
position, before caching, alignment, page faults or read amplification.

| Representation | Tensor bytes | Bytes per row | Bytes per gather | Median relative L2 error |
| --- | ---: | ---: | ---: | ---: |
| BF16 reference | 40,960,917,504 | 256 | 4,096 | 0 |
| Q8_0 | 21,760,487,424 | 136 | 2,176 | 0.005198 |
| IQ4_NL | 11,520,258,048 | 72 | 1,152 | 0.074764 |

All 32 draws had nonzero reference norm. Q8_0 had smaller squared error
than IQ4_NL on 32 draws, the reverse occurred on zero, with zero ties.
The prespecified two-sided exact sign test gives $2/2^{32}=1/2147483648$.
It tests signs under independent uniform **row** sampling. It says nothing
about the frequency of correct factual answers. The median is descriptive.
Row error is the L2 norm of the difference divided by the BF16 row norm.

The [receipt](row-results.json) contains 96 row digests, three header
digests and exact squared sums. The two implementations use rational
arithmetic and integer multiples of $2^{-133}$ respectively. The small
download checked 15,424 payload bytes, including the headers. It did not
validate the full weight files. No private prompts or weights are included.

## Reproduce

Use Python 3.12 with the standard library. Run these commands here.
Choose a new local cache outside the repository. The first command
fetches only the specified byte ranges. The next two checks are offline.

~~~sh
python -I -B rows.py --fetch --cache CACHE --verify row-results.json
python -I -B rows.py --cache CACHE --verify row-results.json
python -I -B check_rows.py --cache CACHE --results row-results.json
python -I -B test_rows.py
python -I -B test_check_rows.py
~~~

With Lean 4.36.0 and Coq 8.16.1 run the following in the same directory.
The runner reuses the [audit procedure](../speculative/run.py).
Pass --coq-image with the name of a local [Coq image](../../independent/coq-build/Dockerfile)
to use a network-disabled container. Choose an unused report filename.

~~~sh
python -I -B run.py --with-cone --report new-check.json
~~~

## Prefix causality and its hypotheses

[Lean](PrefixCone.lean) and [Coq](PrefixCone.v) prove that agreeing
through the current input position suffices for agreement of the abstract
lookup, gate, temporal taps and mixing output there. The input at position
$t$ is available when predicting $t+1$. This uses a prefix-causal hidden
state, deterministic operations and common boundary history. The stale
history counterexample shows why the last condition matters. The
[combined check](verification-cone.json) covers **ten theorems and eleven
definitions per kernel**, including TableGap. It does not certify a device
kernel or an inference transcript.

[Figure and reproduction instructions](figure/)

![Time dependence and residual mixing](figure/engram_hc.png)

## Implementation boundary

In the [Q4 Lite source](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/src/core/layer.cpp#L1639-L1675)
a gate and a causal convolution inject the PLE lookup into four residual
streams before attention at zero-based layer 1. The
[hash](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/src/kernels/ngram.cpp#L106-L135)
uses the current input and up to two predecessors. The
[convolution](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/src/kernels/cuda/native_ple_postops.cu#L159-L177)
uses normalized rows at offsets 0, 3, 6 and 9 into the past. These are
direct taps. Earlier hidden states can depend on the full causal prefix.
The optional [four-stream mixer](../residual-mix/) operates within each
position before FFN injection. Its non-expansion property concerns the
mixing step alone. The [speculative proofs](../speculative/) require
correct causal history and rollback of all mutable side state.

The [community report](https://www.reddit.com/r/LocalLLaMA/comments/1yjbkpv/qwen4_you_can_use_a_higher_quant_engram_table/)
describes a different HIP runtime on an AMD card. Its impressions about
knowledge and throughput motivate a separate experiment. They are not
observations from our NVIDIA runs.
