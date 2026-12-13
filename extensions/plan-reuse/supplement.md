# When Can an Optimal Placement Plan Be Reused?

**Ryo Minegishi** · Independent Researcher, Japan · [ORCID 0009-0007-1271-0690](https://orcid.org/0009-0007-1271-0690)

**Abstract.** A loader can save a plan that assigns model items to GPU memory, host RAM or a file. On the next launch the plan may still fit and earn exactly its old score, yet lose to a newly feasible rival. We give conditions for reusing a certificate or only its maximizing action. For independent intervals of current scores we characterize robust reuse and construct a refuting score table on failure. We connect the result to a two-budget placement model and check the arguments in Lean and Coq.

## 1. A counterexample at the next launch

Consider two plans A and B, with A saved after the first launch. Suppose a lookup key records only the item count. The following four instances all have two items. Parentheses mark an infeasible plan.

| Instance | Ordered IDs | Score of A | Score of B | Consequence |
| --- | --- | --- | --- | --- |
| First launch | 0, 1 | 2 | 1 | A wins |
| Rival improves | 0, 1 | 2 | 3 | B wins |
| Tighter budget | 0, 1 | 2 | (3) | A wins again |
| Items swap | 1, 0 | 2 | 1 | Positions change meaning |

From row one to row two only the rival’s score changes. From row three to row two only the feasible set grows. The last row keeps the first row’s numerical optimum but reverses the item order. A positional mask can now move a different item.

## 2. What a reusable certificate records

Fix an action space X. A problem consists of stable item IDs I in order, feasible actions D and a natural-valued objective f. A certificate (L, x, b) states

> L = I,     x belongs to D,     f(x) = b,     f(y) ≤ b for every y in D.

**Theorem 1.** If two problems have identical ordered IDs, the same feasible actions and equal values on that set, a certificate is valid for the first if and only if it is valid for the second. The action encoding must keep the same meaning.

**Proof.** Transfer membership and the attained value of x. For each feasible challenger in the second problem, its membership and value in the first give the claimed bound. Reverse the two problems for the converse. This transports a given valid witness. Retrieving a record does not prove that it was valid when saved.

---

# What the first solve certifies

## 3. From a GPU mask to three storage tiers

A list position i has natural size w(i) and gain p(i). Each item occupies one tier. Let G and R be GPU and RAM capacities in the same size unit. If V and U sum the gains assigned to GPU and RAM respectively, the placement model uses nonnegative integer coefficients H and F.

> score = (H + F)V + HU = H(V + U) + FV ≤ H · total gain + F · dp(G).

Here dp(G) is the maximum gain of a GPU subset fitting G. For an empty list its value is zero. For a list beginning with item i, let d(c) denote the maximum for the remaining list at capacity c. If w(i) exceeds G, take d(G). Otherwise compute

> dp(G) = max { d(G), d(G - w(i)) + p(i) }.

Both calls use only the tail, so even zero-size items can be selected only once. The [placement proofs](https://github.com/zapabob/photon-reset-certificates/tree/main/extensions/placement) establish attainment and an upper bound for every feasible mask.

**Proposition 2.** Assign the complement of a chosen GPU maximizer to RAM. If that complement fits, the resulting placement attains the displayed bound. In particular, for a list of distinct IDs aligned with the items, the result supplies a certificate for Theorem 1.

**Proof.** The GPU projection of every feasible placement gives V ≤ dp(G). Disjointness and nonnegative gains give V + U ≤ total gain. The proposed assignment has equality in both comparisons. If a cached proposal is untrusted, independently showing its present feasibility and equality to this current upper bound also suffices. Computing the bound may itself require another solve.

**A tie matters.** Take sizes 2 and 3, gains 1 and 1, G = 3, R = 2 and H = F = 1. Both GPU choices maximize V. Taking size 2 leaves size 3 in the file and scores 2. Taking size 3 leaves size 2 in RAM and scores 3. The sufficient condition concerns the particular chosen mask. Failure of that condition leaves optimality undecided.

## 4. Reusing an action with a new score

**Theorem 3.** Let x maximize the old score f. Keep the ordered IDs. Suppose the current feasible set is a subset of the old one and contains x. For the new score g, require every current challenger y to satisfy

> g(y) + f(x) ≤ f(y) + g(x).

Then x maximizes g. Indeed, use f(y) ≤ f(x) and cancel f(x) to obtain g(y) ≤ g(x). This permits a common score shift or removal of alternatives. The new certificate records g(x). A rival may improve relative to x and still lose. For example, changing the pair (5, 1) to (5, 3) violates the inequality while preserving the first choice. The test is sufficient only.

---

# When the current scores are uncertain

## 5. A sharp test for independent intervals

Keep a fixed current feasible set D and a specific x in D. For each y in D supply a nonempty closed integer interval from lo(y) to hi(y). The uncertainty model admits **every** assignment of one score per feasible action within those bounds. This product assumption controls the converse.

**Theorem 4.** Suppose equality with x is decidable. The stored action x maximizes every admitted score assignment if and only if

> hi(y) ≤ lo(x)     for every feasible y distinct from x.

**Proof.** Under this inequality each rival scores at most the floor for x. Conversely, set the score of x to its lower endpoint and every rival to its upper endpoint. The product contains that assignment. A violation makes some rival strictly better. The same adverse assignment works for every violating rival.

| Interval for x | Interval for y | Adverse pair | Consequence |
| --- | --- | --- | --- |
| [3, 5] | [1, 2] | (3, 2) | Strict win |
| [3, 5] | [1, 3] | (3, 3) | Reuse as a maximizer |
| [3, 5] | [1, 4] | (3, 4) | Refutation in the box |

A tie can change which optimal mask a deterministic solver returns. The theorem guarantees the objective value of a maximizer for that realization. It gives neither the old score nor a unique mask. In the [archived decoding result](https://doi.org/10.5281/zenodo.25150207), preserving a unique greedy token requires strict victory.

**Dependence changes necessity.** Allow only the two pairs (3, 2) and (5, 4). The first coordinate always wins. The coordinatewise box also admits (3, 4), which the paired model excludes. A box violation need not identify an attainable workload.

## 6. Finite attempts to refute the test

Fix three feasible choices, the first as x. Each choice has ten possible nonempty intervals with endpoints in 0 through 3. Exhausting all 1,000 boxes and all 8,000 score vectors counted with their boxes gives 203 robust boxes. Of these, 146 admit a tie with a rival at the boundary. Every one of the remaining 797 boxes has the predicted adverse corner. No outcome contradicts Theorem 4. These are complete counts on a specified finite domain.

A second finite check fixes two choices with the same ordered labels. Enumerate all four feasible subsets and all nine score tables in 0 through 2 for each problem, then each candidate x. Of 2,592 comparisons, 26 keep an old maximizer feasible at its old value while it loses. The tests use exhaustive enumeration without statistical sampling.

---

# What a loader must check

## 7. Separating lookup, validity and execution

**Identity.** Compare the meaning and order of item IDs, including the model and encoding to which they refer. A reordered list calls for an explicit remapping proof or a new plan. Equal numeric labels are meaningful only under a stable naming convention.

**Feasibility and scores.** Check the current capacities, sizes, ranking inputs, excluded items, score coefficients and policy version. New reservations can shrink available memory. A larger budget can introduce a winning rival. Reconstruct tier membership and aggregate totals from authoritative inputs.

**Stored evidence.** A digest may locate a proposal. We assume no injectivity of a hash and no authentication of the saved action. Even on identical inputs, replacing an optimal action by a feasible loser and saving the loser’s true score defeats a check of feasibility and score alone. Use a justified prior certificate or revalidate against the current problem.

**Execution.** Exact [KV page residency](https://github.com/zapabob/photon-reset-certificates/tree/main/extensions/kv-residency) concerns equality of encoded cells under a completed serialized resolution. A plan score gives no guarantee about the numerical order of reductions on different devices. This supplement establishes no timing, energy, GPU memory availability or token agreement on a particular engine.

## 8. Proof and replication record

| Claim | Lean 4.36.0 | Coq 8.16.1 |
| --- | --- | --- |
| Theorem 1 | exactReuse | exact_reuse |
| Proposition 2 | firstPlan, revalidate | first_plan, revalidate |
| Theorem 3 | restrictedReuse | restricted_reuse |
| Theorem 4 | robustIff | robust_iff |

The [replication directory](https://github.com/zapabob/photon-reset-certificates/tree/main/extensions/plan-reuse) contains 12 declarations per system and rebuilds the 14 placement declarations they use. Neither audit reports a global axiom dependency. Coq also passes coqchk. The premises above remain explicit. The proofs concern mathematical functions and relations. They do not verify an implementation of a cache.

**Reproduction.** Run the proof checker and finite enumerator separately with Python 3.12. The companion README lists commands and versions. The counterexamples use a deliberately lossy count key. They demonstrate a logical failure without asserting a collision in any particular hash function.

**Related work.** R. Minegishi, *Minimum-Reset Certificates for Greedy Decoding with Inexact State Restoration*, v1.2.0 (2026), [doi:10.5281/zenodo.25150207](https://doi.org/10.5281/zenodo.25150207). This companion has its own revision and lies outside that archive.
