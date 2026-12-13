# Strata reference score gaps, plan 1

This is a descriptive check of a loaded local Strata Qwen4 reference. It is independent of any GUI or language test. The eight original prompts, request parameters, order and thresholds are fixed in [plan.json](plan.json). Record SHA-256 of these two files before sending any generation request. Use the model identifier returned by the already loaded local service. Supply only one user message containing the listed prompt. No tools, draft model, external API, conversation history or custom system message.

## Sampling and stopping

Run the eight prompts once each, sequentially and in file order. Each response can supply at most eight visible positions, for up to 64 measurements. Do not replace failures, short completions or unreported tokens. A position is an entry in the returned logprobs.content list, counted from one within that response. Exclude reasoning, stop tokens and unreported entries. Keep the actual number of entries, completion usage if available and finish reason for each prompt. No inference is made about hidden positions.

Use only an idle, loaded, local Strata instance. Check the service's in-flight count before each request. Halt on external demand, loss of service identity, a failed resource check, a transport or API error, a missing logprob channel or a malformed reply. If logprobs are unavailable, record the cause and stop. Do not alter the service or cancel other requests. Preserve the measured prefix of the run. Never retry or increase the token cap.

## Measurement

Require two ordered, distinct candidate byte sequences with finite nonpositive log probabilities and an emitted token matching the first candidate in bytes and reported score. Record unmatched or invalid positions separately and never treat them as passing. The primary quantity is the reported difference between the two log probabilities in natural log units. A tie has zero gap. This check uses the reported ranking only. The reported log probabilities can differ from the values used to sample.

For each hypothetical per-candidate error radius ε in {0.01, 0.1, 0.5} nats, test the strict comparison gap > 2ε using integer millionths. Strata's LP formatter uses six decimals. Include a second comparison gap > 2ε + 0.000001 to allow two half-unit decimal rounding errors. This allowance only concerns nearest decimal formatting. It cannot bound kernel, model, cache, approximation or decoding errors. Reject nonintegral millionths. For each comparison report the number passing among valid positions, and the initial run of passing visible entries per prompt, ending before the first invalid or failed entry. An observed run of passing entries does not establish a common output prefix.

## Public record

Publish only plan and protocol hashes, code, service and model family label, native version, aggregate counts, per-prompt index, finish category, usage count, visible position index, status, top two numeric scores and their gap in millionths of a nat, the two threshold decisions per ε and initial run lengths. Never publish token text, candidate bytes, private inputs, generated prose, account or session identifiers, credentials, request headers, paths, device IDs or private settings. Save numeric observations separately for offline checking.

Token positions in one prompt are dependent. The prompts are fixed examples. There is no population inference, confidence claim, cross-engine comparison or throughput result. The study does not estimate δ, η or a state-to-score gain, certify an approximate branch, measure PHOTON, or establish output equivalence.
