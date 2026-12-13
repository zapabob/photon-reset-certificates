# Direct check of minimum reset counts

Run `python -I -B check.py` here with Python 3.10 or later. The standard
library script enumerates the finite domain and checks [results.json](results.json)
byte for byte. It imports no other experiment. Any discrepancy fails the run.

## Domain and counts

$T$ counts decisions at times $0,\ldots,T-1$. The last reset at row $t$
belongs to $\bot<0<\cdots<t$. In the JSON, `null` means no reset so far.
A reset at zero costs one. A nonempty suffix of these choices starts at
one of $t+2$ positions. There are $(T+1)!$ row families, each with $2^T$
candidate schedules.

| Decisions | Families | Family–schedule pairs | Feasible pairs | Interval subfamilies checked |
| --- | ---: | ---: | ---: | ---: |
| 1 through 6 | 5,912 | 347,740 | 110,233 | 146,598 |
| 0 through 6 | 5,913 | 347,741 | 110,234 | 146,599 |

The empty horizon adds one to each count. For every schedule the script
compares direct acceptance of the last reset with hitting each interval
whose row rejects $\bot$. For every family it checks that the greedy
right endpoints are feasible and their triggering intervals pairwise
disjoint. The number selected equals both the least cost over all feasible
schedules and the maximum number of disjoint intervals over all subfamilies.
Histogram entry $k$ counts families of minimum cost $k$. All counts apply
to this finite domain, with unit costs and fixed rows.

## Controls

**Reachability.** Outside the suffix domain, take $A_0=\{0\}$ and
$A_1=\{\bot,1\}$. The first row forces payment at zero, so the reachable
choices are $K_0=\{0\}$ and $K_1=\{1\}$. Checking only rows that reject
$\bot$ would accept $\{0\}$. The only feasible schedule is $\{0,1\}$.
The script realizes this example in the coordinatewise order on $\mathbb N^2$
with identity updates, initial state $(1,0)$, reset states $(0,1),(0,0)$
and inclusive upper thresholds $(0,1),(1,0)$. The initial state and the
first reset state are incomparable.

**Terminal radius.** Start at 2 with reset values $(0,1)$, inclusive
thresholds $(2,1)$ and identity updates. Both singleton schedules are
optimal in count. Greedy pays at 1 and ends at radius 1. Paying at 0
ends at radius 0. Changing only the final update to the constant zero
map ties both terminal radii. The later reset still has the larger
scoring radius. Thus this instance attains the minimum terminal radius
at minimum count without monotone improvement.
