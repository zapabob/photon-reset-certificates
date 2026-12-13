# Where the Q4 Lite n-gram lookup enters the residual streams

![The current token and up to two predecessors select sixteen static rows. Each of four HC streams receives a gated term and a causal convolution. An optional mixer acts within one position before the feed-forward write.](engram_hc.png)

**A. Lookup.** The current input is $x(t)$. Each of the
[two n-gram hashes](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/src/kernels/ngram.cpp#L106-L135)
selects eight rows of the static per-layer embedding (PLE) table. At a missing
predecessor or an end-of-sequence marker, the lookup pads that position and
all earlier positions with the end marker. The bars group the requested
rows by order. Their order in the figure has no storage significance.
The [head count](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/include/strata/kernels/ngram.hpp#L35-L42)
and [Q4 Lite width](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/include/strata/core/geometries/q4_lite.hpp#L13-L16)
give $2048/16=128$ values per row. Each gate depends on a projected key
and the incoming hyper-connection (HC) stream. It scales the projected
value shared by the four streams.

**B. Injection.** With PLE active, [layer 1](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/src/core/layer.cpp#L1639-L1670)
updates its residual before attention. Write $g_i(t)$ for the gated value
of stream $i$ and $u_i(t)$ for its [weighted RMS normalization](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/src/kernels/cuda/native_ple_postops.cu#L363-L370).
For one channel, suppressing its index, the
[depthwise convolution and update](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/src/kernels/cuda/native_ple_postops.cu#L159-L177)
have the following dependency structure.

$$
R'_i(t)=R_i(t)+g_i(t)+
\operatorname{SiLU}\left(\sum_{k=0}^{3} w_{i,k} u_i(t-9+3k)\right).
$$

The four taps access normalized gated values. Their offsets describe
direct reads only. Earlier HC inputs can carry information from the entire
prefix. Correct causal history, including any required [rollback](../../speculative/),
is assumed. The static table, the changing convolution history and the
key/value cache used by Qwen Sparse Attention (QSA) are distinct.

**C. Downstream.** The figure omits intervening computation. When enabled,
the [HP mixer](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/src/kernels/cuda/kv_stream.cu#L421-L436)
mixes the four residual coordinates at the same position and channel
[before the feed-forward write](https://github.com/zapabob/Strata/blob/7758bb4a59abfe4387a35d91da5ccbcaf70e6f2e/engine/src/core/layer.cpp#L1775-L1784).
The [doubly stochastic property](../../residual-mix/) applies to this mixing
step in exact arithmetic. Causal dependencies alone give no guarantee
of token agreement under [table replacement](../).

## Reproduction

At 160 mm wide the image is 100.8 mm high and provides 381 pixels per inch.
Run the [Manim source](engram_hc.py) from this folder.

~~~powershell
py -3.12 -I -B -X utf8 engram_hc.py
~~~

The renderer uses CPU Cairo and a fresh system temporary directory. It
requires Segoe UI regular and bold. No model, network, TeX or GPU is needed.
The script draws the stated source geometry, checks offsets and label
placement, and writes the PNG and [receipt](render.json). The receipt
records the input parameters, source revision, environment versions and
SHA-256 hashes. Two Windows runs with separate temporary directories
produced byte-identical PNGs and receipts. Different font builds can
change rasterization.
