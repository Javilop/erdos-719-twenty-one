# A second check of the ten-row search

Javi Lopez · 28 December 2026 · [Erdős #719, u3qaa6](https://erdosproblemaday.com/submission/u3qaa6)

The [earlier guide](../VERIFICATION-GUIDE-u3qaa6.md) reported a second elimination program without its sources. This directory supplies the generator, eliminator, certificate reader, a translation into the original catalogue order and a standard-library version of the cut calculation. It also adds a bound on the possible size of a link after removing optional points.

The default question is deliberately narrow. **Does a separate program certify every packing class outside the 12,088 cases assigned to SAT?** The affirmative answer is useful because those were precisely the classes discharged without an LRAT trace. Here the checker reconstructs the constraints and investigates each certificate separately from the program choosing the search tree.

## Scope of the evidence

| Check | Result in the default calculation |
|---|---:|
| Unlabelled connected packings of ten triples | 2,950,247 |
| Assigned to SAT in the original [hint file](../hints.txt) | 12,088 |
| Outside that file | 2,938,159 |
| Outside that file and lacking a checked tree | **0** |

The earlier overlap count of 2,949,156 in the guide concerned longer runs on 24–25 December. The default here prioritizes the complement of the SAT list. It does not claim that historical count. The optional extended run attempts further trees for cases already in the list. Its overlap can vary with the search schedule. No result from that run is needed to check the table above.

The list labels inputs to the original [CNF generation](../src/cnf.cpp) and [LRAT replay](../ci/double.py). Membership alone never certifies a class. A proof using both checks still requires the soundness of the remaining CNF encodings, the preliminary reductions used for them and the corresponding LRAT checks. **This is external computational evidence for [FinalSearch](../formal/TenDependencies.lean#L1019-L1036).** The [Lean reduction](../formal/TenAudit.lean#L16-L21) also uses NineCheck, DeletionCheck, CutGraphCheck and K1Table. Their status is separate. This does not resolve unrestricted Erdős #719.

## Reproduction

Use a little-endian 64-bit Linux or macOS host with Python 3.10 or later and a C compiler supporting GNU C11. Run from the repository root. No package installation, network access or SAT solver is needed for this second check.

```sh
python3 -IBS alternative/cuts.py
python3 -uIBS alternative/run.py --jobs 2
```

Use `--jobs 1` for a lower memory peak. The worker count controls parallelism only. Five fixed residue classes partition each of the first two passes and three partition the last. Temporary files are in a fresh directory. Use `--catalog-only` to stop after the translation and controls. This short run does not examine the search trees. Use `--extra` for the additional passes with budgets 15,000 and 100,000 per class on the residual SAT indices.

The [public workflow](../.github/workflows/alternative.yml) uses `--save`. Its artifact contains a directory called `evidence`, with the binary trees, their checksums and the residual indices in the original numbering. To skip the eliminator, take that directory from the trusted run of the same commit, put it at the repository root and run

```sh
(cd evidence && sha256sum --check SHA256SUMS)
python3 -uIBS alternative/run.py --jobs 2 --replay
```

On macOS use `shasum -a 256 -c SHA256SUMS` for the first check inside the evidence directory. The replay still builds the catalogue, checks its translation, rebuilds every candidate set and verifies every required proof. The artifact includes no trusted acceptance bitmap. To regenerate it locally, use `--save` in a working directory without an existing evidence directory.

## Why the catalogue matches

Every connected packing can be grown by adding a row meeting an earlier row and repeating no pair. A leaf of a spanning tree of the row intersection graph can be removed in the reverse direction. [gen.c](gen.c) records the points of multiplicity at least two, the rows containing at least two such points, and the number of pendant rows at each repeated point. All other points occur once and can be restored. Individualization and refinement give a canonical representative of this data. The generator reconstructs the rows of every final class and checks connectivity, pair disjointness and idempotence. It also tests 20,000 relabellings.

The ten-row classes are initially in a different order from the original catalogue. [crosswalk.c](crosswalk.c) applies the row convention of Section 5 to every record. It rejects duplicate codes, checks the code used for tied exchanges against its own computation, recursively ranks parents and writes the rows in the original order. The resulting 2,950,247-line text must have SHA-256

`35ce7b72bb24dd43ded9e8cbb3c7a0f9d367244db390ac7ed8bf57e42723bfde`

as in [the original computation](../ci/triples.py). All 62 support counts after the initial row agree with [mass.txt](../mass.txt). The wrapper checks that the index map is a permutation and verifies each hinted support. Equal totals alone would not ensure that the two lists refer to the same packings.

## How to read a certificate

[elim.c](elim.c) proposes trees. [check.c](check.c) builds its own list of candidates, exchange conflicts and propagation data. The programs share the canonical tie-break routine [theircode.h](theircode.h), whose entire catalogue output is checked in the translation. A tree from the first pass does not use a rank test. The ranked passes all use the same Section 5 order, including for comparison with the SAT calculation. Thus no cyclic inference from changing the order between runs is required.

* Each record starts with a little-endian pair of 32-bit integers giving its catalogue index and byte count. A single K records the balanced cut for at most ten points. Otherwise an optional lowercase o requests the fixed rank test. A digit 0, 1 or 2 enables exchanges with up to one, two or three new triples.
* B and b split on a triple. P and p split on the presence of a pair in the shadow. Both children are checked. Case distinguishes which child comes first. The reader propagates implications from candidate completions, irreducibility, exchanges, possible link orders and shadow size. A larger packing, a loss of connectivity, insufficient energy or a strictly better tied packing violates the [exchange conditions](../formal/TenDependencies.lean#L989-L996).
* X needs a contradiction. C gives at most twenty pairs covering every possible remaining non-row triple. N supplies eleven pairwise pair-disjoint triples of the required family. A contradiction at an internal node makes its descendants unnecessary. A record containing U anywhere is treated as unfinished and never contributes an acceptance.
* Only accepted indices enter the union. The checker rejects malformed records, duplicate indices and failed proofs. The wrapper checks the number and location of accepted indices and sends every unproved non-hinted index to the next pass. It fails if even one remains. One positive and nine altered examples exercise the reader.

The rule-by-rule correspondence is in [Section 4.3 of the guide](../VERIFICATION-GUIDE-u3qaa6.md). There is one extra reduction on the ranked passes. Suppose the possible link has $q$ vertices and $g$ edges. Every actual link must retain each required vertex. If it has $q-s$ vertices, let $d_1,\ldots,d_s$ be the smallest degrees among the optional vertices of the possible link. Removing any $s$ optional vertices destroys at least

$$
\max\left(0,\sum_{i=1}^{s}d_i-\binom{s}{2}\right)
$$

edges, since an edge counted twice must have both ends removed. Subtract this from $g$ before testing the [link table](../formal/TEN-DEPENDENCIES.md). If a required vertex has at most three possible neighbours, it must have degree exactly three. This excludes orders five and six and invokes the stronger degree-three line through order ten. Conversely, if no surviving order permits degree three, every optional vertex with at most three possible neighbours is absent. If the order and edge count are both forced to their upper limits, all possible edges are required. The search uses sorted degrees. The checker uses a histogram.

## The cut computations

[cuts.py](cuts.py) tests [CutGraphCheck](../formal/FiniteGraph.lean#L26-L32) and [ShadowTwelve](../formal/Short21.lean#L20-L25) separately. It grows the missing graph on the active points, beginning with no missing edges. Restoring an edge of the original graph can only improve its minimum degree and all its internal cut counts. Thus a surviving missing graph would be reachable one edge at a time. Two additions related by swapping twins are equivalent. [canon.py](canon.py) deduplicates by relabelling the whole adjacency matrix.

For each cut store the number of further internal edges that may be removed. The buckets are bit sets. An internal missing edge moves the corresponding bit down one bucket. When a cut has zero allowance, no further edge internal to it may be removed. Cuts whose initial allowance already reaches the target depth can be skipped. At eleven points the unused twelfth point changes no internal count. The degree and full-cost inequalities are tested on every surviving level. The [four transcripts](cuts-expected.txt) give the counts including the empty graph and the first empty level.

The second implementation was developed with Claude for Javi Lopez. OpenAI Codex prepared the public version, strengthened the ranked link checks, added the full catalogue comparison and replay controls, and rewrote the cut calculation using integer bit sets. The repository licences apply.
