# Fixed plan for the table-only comparison

This is a new measurement. The three headers and the provider's summary
error numbers were already public and were inspected before the draw.
No values in the sampled rows were inspected. This plan does not
preregister the prior device diagnostics.

Use the [Unsloth table files](https://huggingface.co/unsloth/Qwen4-35B-A3B-GGUF/tree/3260a77d6f04ad2a5b227b1915b6a1d148140fad/engram)
at revision `3260a77d6f04ad2a5b227b1915b6a1d148140fad`. Treat their
BF16 row at each index as the reference. The population is **all
160,003,584 row indices**, including any unused ones. Draw 32 times
independently with replacement using Python `secrets.randbelow(160003584)`.
Freeze the ordered indices in [draws.json](draws.json) before reading
the corresponding vectors. Equal indices count with multiplicity.
Keep the same indices for every representation. If a download fails,
retry only that exact range. Do not replace an index, impute a vector,
drop a bad value or test an incomplete sample.

## Single inferential question

For each row compute the sum of squared coordinate differences from
the BF16 row after decoding Q8_0 and IQ4_NL. Use exact dyadic arithmetic.
The only primary test asks whether Q8_0 and IQ4_NL are equally likely
to have the smaller squared error, conditional on unequal errors.
Condition on the number of non-ties. Under independent uniform sampling
and this null the Q8_0 win count is binomial with probability one half.
Use twice the smaller inclusive tail, capped at one. Set p to one if all
draws tie. Use a two-sided 5% test. A significant opposite direction
counts against a Q8_0 advantage. Report the direction even for a null
result. There is one test and no optional stopping or subgroup analysis.

Describe the median of the 32 rowwise relative L2 errors for each
method without testing it. A zero BF16 norm makes the relative statistic
undefined. Report how many rows have this problem and leave the relative
summary unavailable if any do. Retain these rows in the primary test.
Validate dimensions, format, byte offsets, finite values and response
ranges. Publish per-range checksums, squared sums and code. Do not
redistribute the weights. A range digest does not check a full file.

Independent sampling of indices does not imply uniform model access.
A text stream may visit only a small and highly nonuniform subset.
This comparison cannot measure factual accuracy, retrieval, disk I/O
or decoding speed. It has no common endpoints with the separate
nine-test expert-count family.
