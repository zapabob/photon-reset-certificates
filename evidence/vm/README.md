# Verification on two systems

The final [metric and interval VM archive](Metric_Piercing_VM_Evidence.zip) contains the inputs, command transcripts, output streams, summary, development attempts, separate declaration audits and the additional Coq proof constructed in a ChatGPT Pro Linux VM. Its SHA-256 is `85b44acb38ea14b46743230ec2347b15fea0216d15e70dfae30ae17acda5f3e2`. All 142 entries in its internal checksum file matched. The 21 Lean inputs and two initial Coq sources match this repository byte for byte. The added `additional/GreedyPiercing.v` matches [the published source](../../independent/GreedyPiercing.v).

The core Lean inventory covers 180 distinct lemmas and theorems. `PhotonGeometricPolicy.metricPathAndPiercing` consumes the specified hypotheses. The auxiliary Coq proof of `right_endpoint_greedy_optimal` handles sorted nonempty closed intervals using a separate list algorithm. Its 17 checks include two examples. It assumes neither the correctness of the Lean policy nor the conclusion of the interval lower bound.

The [earlier policy VM archive](PhotonPolicyBridge_VM_Evidence.zip) preserves development and verification of the 145-declaration subset and the local solver queries. SHA-256 is `d9e125ce9995b96cf844b486ed336fde59ced3e64bef09a151d5d7d19188f53b`. All 213 entries in its checksum file matched. The later audit supersedes this count. Do not add counts from consecutive builds or repeated assumption queries.

Unpack each archive into its own empty directory. Its README identifies authoritative final logs and records any normalized path prefixes. For a fresh offline check from source use `reproduce.py` at the repository root. The Linux VM audit used Lean 4.36.0 with import trust level zero. The [Windows replay](../windows/transcript.txt) used the same Lean commit and five jobs. Neither the logs nor digests are cryptographic attestations of the execution host. The independent verifiers must be trusted or rebuilt separately.

## Additional checks in 1.1.0

The [order and real interval archive](Topological_Cover_VM_Evidence.zip) contains 85 verified manifest entries. Its three Lean sources and one Coq source match the published inputs. The 19 Lean statements use explicit order and logic hypotheses. Six separate Coq results use the standard real library. See [the real assumption table](../../foundations/coq/README.md) and the authoritative final logs identified in the archive. SHA-256 is 24230cd83ca930209be54fe4b639366df5cbafaa6726604d0b0c83fe6e8a723a.

The [congruence and floor archive](Congruence_and_Floor_VM_Evidence.zip) contains 57 verified manifest entries. The four Lean sources and one Coq file match the published inputs. Its 28 Lean declarations include the preceding 19 and nine more on the equivalence of cut representatives. The six closed Coq results are about the finite counterexample. These are separate from the six real-library statements. SHA-256 is 00dd9cb06a6ce9297387c17a3d0b6efa20d034b4a0b92084b34ab83e713a80d1.

## Fixed and universal tests in 1.2.0

The [row tests](Row_Criterion_VM_Evidence.zip) contain 51 verified checksums. SHA-256 is f1893995bc674e4fdd04dbcb6a08a2f0cee10c0017a7fe4ca1fa36b855c3a65c. The original sources agree with both ResetRows files. The row residual belongs to the lower set for that row. The two Boolean arguments indicate paid actions at zero and one. The functions called r0 and r1 in this example give the scoring radii. The final identity transition is why the second scoring radius is also the next incoming radius.

The [reachability audit](Reachable_VM_Evidence.zip) has 54 verified checksums. SHA-256 is e35716345f3f997cb76fc12553253c13e78b63d3d15bc1c1c1fae4429db94270. Both Reachable sources, check_rows.py and the SHA-256 of the 20-page PDF were matched locally. The abstract schedules in Section 8 use instantiated last-action codes. The two additional Lean modules in rows/ use Lean's standard inductive Nat and order lemmas, separately from the recursive arithmetic of the main proof library. Both additional Coq modules use inductive naturals. The finite realization and forward recurrence are proved on paper and tested by enumeration.

These archives add eight Lean declarations and six closed Coq results in total. They include development notes. The manuscript and exact theorem statements take precedence over interpretations offered during review.
