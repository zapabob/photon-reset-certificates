# Exact residency for selected KV pages

This companion to the [reset paper](https://doi.org/10.5281/zenodo.25150207)
is outside the archived v1.2.0 files. It concerns the placement of already
encoded KV data. [The reload certificate](../kv-reload/) addresses a
different question, when a greedy decision can tolerate a bounded error.

## Statement

Fix a layer and a serialized history of completed operations. A logical
address is a pair of natural numbers (page, offset), with four offsets per
page. An element of type `A` is one complete encoded cell. For INT8, choose
the whole sequence of K and V codes and scale **bits**, including every
head. Equality of decoded real numbers would be too weak for this claim.

A good page table is a partial injection into the allocated slots. Its
entries are in range. Each mapped page agrees at all four offsets with the
authoritative host copy. This holds initially for an empty table. A write
updates the host and any mapped cell using the same value. A completed
install evicts the previous owner of a slot and copies the entire page.
While resolving a list, an install must protect every previously resolved
page of that list. The inductive relation processes a suffix first. Readout
preserves the input order, including repeated requests.

In [Lean](KVResidency.lean), `writeGood` and `installGood` preserve the
invariant. `resolved` supplies both readiness and preservation of the host.
`traceGood` handles arbitrary finite histories. `sameOutput` then gives

```text
map (downstream z ∘ attention) (gather after requests)
  = some (downstream z (attention (reference before requests)))
```

for a successful final resolution and the **same** deterministic functions,
side input and ordered requests. [Coq](KVResidency.v) develops this argument
independently. Both use induction on natural numbers, lists and derivations
in their respective type theories. Coq also uses binary naturals for large
byte counts. The audit records dependencies of each declaration on global
axioms. It does not eliminate the premises of conditional theorems.

## Capacity example

For ten QSA layers, two KV heads, dimension 256 and two-byte scales every
64 values, each page contains 4 × 2 × 2 × (256 + 4 × 2) = 4,224 bytes.
With 131,072 logical cells and 20,480 resident cells per layer,
`exampleBytes` gives 1,384,120,320 versus 216,268,800 device payload bytes.
The complete host copy, device tables, staging buffers, padding and other
model state have separate costs.

* `twoQueryCapacity` charges a page for every selected cell. Two rows of
  at most 2,051 cells need at most 4,102 pages.
* `eightQueryCapacity` assumes each row selects at most 512 complete pages
  and at most two other pages. Up to eight rows need at most 4,112 pages
  even when no pages overlap. Both bounds fit 5,120 slots.
* Width alone cannot justify the second result. Three disjoint rows
  selecting one cell from each of 2,051 different pages need 6,153 slots.

## Implementation obligations

The proofs require valid indices, arithmetic without wraparound, a legal
slot on each miss and synchronization before every consumer reads. They do
not establish termination of a particular CLOCK search, the CUDA memory
model, race freedom, or the shape of the selector output. A real kernel
must refine the completed operations, including a correct write on a
resident hit. Skipping a K or V scale on a transfer breaks the invariant.
Changing expert placement, reduction order, selected IDs or generation
policy can invalidate the common-input hypothesis. This is a conditional
preservation result, with no speed or minimum-traffic claim.

## Recheck

Run from this directory with Python 3.12, Lean 4.36.0 and Coq 8.16.1.

```sh
python -B -I run.py --lean /path/to/lean
```

With a locally built [Coq image](../../independent/coq-build/Dockerfile),
append `--coq-image photon-coq:local`. The runner copies the two files to a
fresh temporary directory, checks all 21 Lean axiom reports and 21 Coq
assumption reports and runs `coqchk`. The image mode uses no network.
