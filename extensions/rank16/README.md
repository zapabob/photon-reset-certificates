# Rank sixteen in a fixed routed mixture

This supplement concerns the arithmetic of selecting sixteen experts
when the reference route selects eight. It is independent of the
archived v1.2.0 article. The proofs establish exact properties of
ranked masses and the scalar bound used in a sensitivity estimate.
The [downstream routing supplement](route/) has its own checker.
None of these arithmetic results measures speed or decoding quality.

Together the four modules contain 64 Lean and 60 Coq theorems,
including auxiliary lemmas. Each system also rechecks 36 definitions
or records on import. The two receipts below and in the routing
supplement bind these reports to the checked source files.

## Statement

Use zero-based indices in both programs. Write `p i` for the natural
mass at rank $i+1$ in one common unit. The first sixteen masses are
in nonincreasing order. For any starting index $a$, the recursive
function `mass p a n` sums $n$ consecutive entries from $a$. Let
$S_k$ sum the first $k$ masses, $T$ sum ranks 9 through 16 and $q$
denote the mass at rank 16. Assume $S_8>0$. No total probability
normalization is needed.

* `shiftBound` and `splitMass` prove $T\le S_8$ and $S_{16}=S_8+T$.
  `scaleBounds` and `orderedScale` therefore place $S_{16}/S_8$ in $[1,2]$.
* `rescale` checks for any selected mass $a$ that
  $$\frac{a}{S_{16}}\frac{S_{16}}{S_8}=\frac{a}{S_8}.$$
  `correctedLarger` proves strict increase for $a>0$ and $T>0$.
  `rank16Gap` derives $q/S_{16}<q/S_8$ from $q>0$ and $S_8>0$.
* `lastLower` and `lastBounds` use the first $n$ ranks to obtain
  $nq\le S_n$ for $n\le16$. Consequently the corrected last coefficient
  is at most $1/8$ and its ordinary top-sixteen coefficient at most
  $1/16$. `flatMass` and `equalRanks` show equality for constant positive
  masses. In a tie the statement is about a rank after tie resolution.
* For a fixed denominator $S_8$, hold all retained contributions
  and the common state fixed. Let $m$ be their scalar numerator. A
  positive rank-sixteen mass $q$ and positive coordinate $c$ give
  $(m+qc)/S_8>m/S_8$ by `lastIncrement`. The `positiveCoordinate`
  theorem instantiates this comparison with explicit sums over the
  first fifteen and sixteen experts. Setting $c=1$ isolates
  the additional routing mass. This comparison holds the first
  fifteen terms fixed. Changing the denominator from $S_{15}$ to
  $S_{16}$ would change the earlier terms as well.
* `oppositeExample` gives a counterexample for a score gap. All masses
  equal one, so $S_8=8$. The first fifteen experts together contribute
  numerator coordinates $(1,0)$. Expert sixteen contributes $(0,2)$.
  The first score leads by $1/8$ before adding the last term and
  trails by $1/8$ afterwards. The formal comparison is fifteen versus
  sixteen terms. Terms nine through fifteen vanish in this example,
  so the eight-term reference also gives the first score pair.
  No tokenizer, attention layer or downstream state enters this example.

## When is equality possible?

The original `equalRanks` only exhibits attainment. The new
[Lean](Extrema.lean) and [Coq](Extrema.v) modules prove both directions.
For a ranked row with $S_8>0$, `upperEquality` shows that **each**
of the three equations

$$
 q/S_8=1/8,\qquad q/S_{16}=1/16,\qquad S_{16}/S_8=2
$$

is equivalent to all sixteen masses having the same positive value.
Nothing is required of later ranks. For either coefficient, equality
in $nq\le S_n$ forces the first mass to equal the last one.
For the ratio, equality of the two eight-term sums forces equality
between each pair of ranks eight positions apart. The first and last
pairs together with the order between ranks eight and nine force
the two endpoints to agree. The proof of `sumRigidity` uses induction
on the number of ordered pairs.

The lower endpoint $S_{16}/S_8=1$ holds exactly when all eight tail
masses are zero by `lowerScale`. With a positive denominator,
`zeroCoefficient` characterizes a zero coefficient by $q=0$.

## The scalar step in the sensitivity bound

[ScaleSharp.lean](ScaleSharp.lean) and [ScaleSharp.v](ScaleSharp.v)
take natural numbers $a,b,m$ and $D=a+b>0$ with $m\le D$. They prove

$$
 4ab\le D^2,\qquad 16ab+8am\le 9D^2.
$$

The second inequality follows by increasing $m$ to $D$ and using
$9D^2=16ab+8aD+(a-3b)^2$. The code expresses the square using
the unsigned gap. Substitution of $u=a/D$ and $t=m/D$ in the
cross products gives $4u(1-u)+2tu\le9/4$. Equality in this scalar
bound occurs at $a=3,b=1,m=D=4$. The first inequality is tight at
$a=b=1$. Both witnesses are checked in `attained`.

The [real-variable derivation](https://github.com/zapabob/Strata/blob/d44cfe6825a80f806d568dd33b0e4e60516d75fd/research/moe-routing/rank16/SHARP.md)
also needs differentiation of the exponential weights, convexity,
integration over ordered segments, and a sharp directional limit.
Those analytic steps remain outside these formal modules. With more
than sixteen experts the derivation requires that the sixteen selected
IDs stay fixed. It does allow changes among the top eight within them.

## Interpretation and roundoff

[Lean](Rank16.lean) and [Coq](Rank16.v) each use primitive natural
numbers, recursion, induction, addition, multiplication and order.
`LEq`, `Eqv` and `Less` check both denominators for strict positivity
and compare cross products. There is no integer division or numerical
tolerance. These are exact finite statements in the respective type
theories. Neither development formalizes the conversion from model
logits to natural masses, tie behavior in floating point, quantization,
expert outputs, shared-expert processing or the implementation of a
routing kernel. In particular, these bounds alone do not show a gain
in decoding quality or a direction of change in the output token.

Keep the shared contribution $h$ fixed. If $N$ is the ordinary
sixteen-term output including $h$, the correction gives
$h+(S_{16}/S_8)(N-h)$. Multiplying the whole output adds
$(S_{16}/S_8-1)h$ in excess. With all masses one and every expert
returning the same nonzero vector $v$, the ordinary sixteen-term
and renormalized fifteen-term mixtures both equal $v$. Muting just
the sixteenth term with the original denominator gives $15v/16$.
Track the original rank even if dispatch changes the execution order.

The independent audit gives an instructive binary32 example.
With three masses of four and thirteen of one, $S_8=17$ and $S_{16}=25$.
Rounding each operation to nearest with ties to even gives
`0x3d70f0f0` for $(1/25)(25/17)$ and `0x3d70f0f1` for $1/17$.
The rational identity in `rescale` permits this one-ULP discrepancy.

## Audit history

An independent review supplied on 14 December 2026 reported a failure
in the original Lean source. We reproduced it on Windows with Lean
4.36.0 at trust level zero. Twelve declarations had empty global axiom
reports, `rescale` depended on `propext` through `Nat.mul_assoc` and
`oppositeExample` failed to synthesize a decision procedure for
`Less`. The compiler's recovery output for the failed declaration
mentioned `sorryAx`. The source contained no explicit `sorry`.
The original Coq file passed its fourteen checks and is unchanged.

The review recorded a separate fifteen-theorem Lean repair. We wrote
the repair in this checkout independently in the existing `Rank16`
namespace. It proves multiplication associativity by induction,
reduces the concrete sums and unfolds `Less` before `decide`.
In a separate local draft of `ScaleSharp`, eight of nine declarations
used `propext`. The current version uses explicit rewrites, three
additional lemmas and the new multiplication proof. The independent
review covered only the original pair of `Rank16` sources. It did
not audit the later modules, CUDA logs or model trials. Its assistant
model label was unverified.

| Input or artifact | SHA-256 |
| --- | --- |
| Review text | `0e6bb52204c86bc9d824f8cdde4d985987f9ab55515ec5b0e38a44d4ce90db9f` |
| Review RESULTS.json | `c43cb9a72576d958f3315a31032717c4f8c22ea59434f323e4feed551d8cdec1` |
| Original Rank16.lean, failed | `f4ae4fcb123a6ae9dc5a109fe9819ee03e834b49372b1c7e08aeea82ef136ea9` |
| Original Rank16.v | `c8ab1c3fc955921e882d7f1119dd6585af5677ebc308931b8a259faff74639a9` |
| Separate repair reported by the review | `6358eb266f9399d3c8a0f9a89ae22ff48ac559f328cc2cd8e0ed15319dfc1f14` |
| Local Rank16.lean, repaired | `5cd6a59f81e9877ecb8e0fe6f36931b8441a50ef9082935cb9bf544cfb815697` |

## Reproduce the checks

Run in this directory with Python 3.12, Lean 4.36.0 and Coq 8.16.1.

```sh
python -B -I run.py --lean /path/to/lean --report local-check.json
python -B -I audit_domain.py
```

To use a previously built [local Coq image](../../independent/coq-build/Dockerfile),
append `--coq-image IMAGE` to the first command. The container runs
offline with one CPU and 512 MiB. The recorded run used an image
tagged `photon-coq:bookworm-20261213`. The optional `--scratch DIRECTORY`
chooses a parent for the disposable build directory. The optional
report path must be new.

[The local receipt](verification.json) records the program versions,
source hashes and exact declaration names. One runner now checks
all three modules, including the former standalone scalar checks.

| Module | Lean theorems | Coq theorems | Definitions per system |
| --- | ---: | ---: | ---: |
| Rank16 | 15 | 14 | 9 |
| ScaleSharp | 12 | 9 | 1 |
| Extrema | 10 | 10 | 1 |

The runner checks each source report, reimports all theorems
and definitions in fresh files, and checks the context reported
by `coqchk -silent -o`. Lean uses `-t 0` with warnings as errors.
Empty global axiom reports are relative to each kernel, its
inductive types and the explicit hypotheses. They do not establish
the consistency of either foundation.

[The domain check](audit_domain.py) independently regenerates the three
input streams hashed by the review. It reverses each ascending tuple
of sixteen masses from one through four, then visits
$g=1,\ldots,17$ and $x,y=-2,\ldots,2$ in ascending order. Both
denominator labels are retained. All three stream hashes match.
The 969 rows give 411,825 assignments per denominator, of which
297,825 satisfy $g>4q$. There are 9,690 ties and 13,110 reversals,
all outside the certificate. This gives 823,650 labelled cases
with multiplicity. Only 1,700 distinct $(q,g,x,y)$ inputs determine
the signs. These are exhaustive arithmetic checks with no randomness
or model observations.

![A fixed-denominator comparison of the certificate and the signed gap](figure/rank16_gap.png)

The [figure and reproduction instructions](figure/) show why an
uncertified pair can still have a positive gap. Of 114,000 pairs outside
the strict bound, 91,200 retain their lead on this grid.

## Pilot inference

The [statistical supplement](statistics/) studies the nine planned
comparisons in the [three-arm pilot](https://github.com/zapabob/Strata/tree/e6f2f9078f7abfc9af4f4b499912eafcc5fde631/research/moe-routing/fixed).
It has its own sources and theorem counts. The example below uses 180
equally likely outcomes under the complete null. There are no model
observations in this figure.

![Keeping nine slots gives 6 false rejections in 180 outcomes. Changing the family after a failure gives 15.](statistics/figure/holm180.png)

Report missing timing tests as untested. Use one as the internal
p-value for each of those positions in the fixed Holm sequence.
The [Manim source and reproduction instructions](statistics/figure/)
include an independent check of the counts and the two-family comparison.
