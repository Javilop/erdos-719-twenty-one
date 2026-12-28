# Ten triples after deletion: the explicit inputs, an independent final search, a local Lean rebuild

**Update of 28 December 2026.** This historical report describes the 25 December runs. The [public second calculation](alternative/README.md) now includes the generator, eliminator and verifier described below, with the single Section 5 order on every support and a new exact catalogue comparison. It uses a bit-set version of the cut test. The default objective is coverage outside the SAT list. The older overlap counts below come from different passes. The later public review updates are on [EPAD](https://erdosproblemaday.com/submission/u3qaa6).

Repository `Javilop/erdos-719-twenty-one`. Submitted commit `bd8b520` (no Lean). Reviewed: run 50232467440 at `dcefb83` (18 Dec), and the LRAT replay, run 50283238017 at `d1c9aca` (19 Dec update). Current head `c797db9ae6e6733d9141ebeda23ec9d514b05a1b` (25 Dec, run 51747318122 of `dependencies.yml`, green). EPAD row [u3qaa6](https://erdosproblemaday.com/submission/u3qaa6). The page was fetched on 25 Dec at 14:54 UTC; it shows no update after 19 Dec.

What changed since the review:
- `c797db9` adds `formal/TenDependencies.lean` (1,235 lines), `formal/TenAudit.lean`, `formal/TEN-DEPENDENCIES.md` and `ci/ten_controls.py`. These derive the old single hypothesis `TenDeletionCheck` in Lean from five displayed inputs, one of which is the finite exclusion `FinalSearch`.
- `src/`, `hints.txt`, `mass.txt`, `ci/graphs.py` and `ci/triples.py` are **unchanged** since `bd8b520`. `paper.tex` changed only in the remark after Theorem 2 (`dcefb83`, before the review).

**The review (PARTIAL), with its 19 December update.**

> "Seven finite hypotheses stay outside Lean, and the SAT step relies on the author's own RUP checker."
> "Not checked. No rerun of the 2,950,247-class catalogue or the 12,088 SAT refutations."
> "The seven finite hypotheses, and the link from the SAT encodings to them, remain outside Lean."

The 19 December update closed the RUP point: cake_lpr accepted all 12,088 LRAT refutations. This guide answers the rest at `c797db9`.

**Summary of what we found:**
- **Lean rebuilt locally.** 106 modules with warnings as errors. 492 + 67 axiom reports, standard axioms only. 38 + 40 altered statements rejected. Fresh kernel replays of `Audit` and `TenAudit` passed.
- **The link to the hypotheses is now in Lean.** `deletion_through_ten` is Theorem 1 exactly, with five inputs: `NineCheck`, `DeletionCheck`, `CutGraphCheck`, `K1Table` and `FinalSearch`. `FinalSearch` says that no labelled instance passes `Screened`, a list of the necessary tests of paper §§2–6. Lean derives `Screened` for a counterexample from the first four inputs.
- **The catalogue, rerun.** Our own generator reproduced all 2,950,247 ten-row classes in 55 s; all 62 (rows, support) counts equal `mass.txt`.
- **`FinalSearch`, reproduced independently.** Our own eliminator writes a refutation tree for every class, and a separate checker replays it. Every rule the checker accepts is a consequence of one named field of `Screened` (§4.3). Status: **2,949,156 of the 2,950,247 classes** have a refutation of ours that the checker accepts, under one rank. The other **1,091** (supports 11–15) are all among the 12,088 classes that the author refuted by CNF and LRAT, which EPAD replayed with cake_lpr. No class is covered by neither.
- **The graph inputs.** `CutGraphCheck` is now proved in full by our own exhaustive search (§5). `K1Table`, `GraphEightNine` and `ShadowTwelve` are matched to their programs, and our literal Lean predicates hold on every graph we enumerated. `NineCheck` is covered by the verification guide in `erdos-719-link-covers` (xhqdnr).
- **No real error found.**

**What is still outside Lean:** the five (Theorem 1) or eight (Theorem 2) inputs. For `FinalSearch` the evidence is now two independent pipelines: our eliminator and checker for 2,949,156 classes, and the author's search plus the LRAT refutations EPAD replayed for the rest. Only 1,091 classes depend on the author's pipeline alone.

## 1. The claims

**Theorem 1 (paper.tex L59–66).** If H is a family of triples with p = ν(H) ≤ 10, some packing P ⊆ H of size p has τ(H ∖ P) ≤ 2p. Only the triples of P are deleted. This is the "[ten, Thm 1]" other #719 rows cite.

**Theorem 2 (L68–76).** For k-sets, k ≥ 4, ν ≤ 21 gives τ ≤ (k − 1)ν.

## 2. Lean at c797db9

**2.1 Statements (TenAudit.lean).**

| Lean | Statement | Paper | Check |
|---|---|---|---|
| `deletion_through_ten` | For every linearly ordered point type, A uniform of rank 3 with `Limited 10 A` has P with `MaximalSize A P` and `tau 2 (A \ P) ≤ 2*nup A` | Theorem 1 | **Exact.** `MaximalSize` (Packing.lean:52) is a maximum packing, so \|P\| = ν. Inputs: the five above |
| `deletion_check` | The five inputs give the old `TenDeletionCheck` | §§2–7 | Old hypothesis now a theorem |
| `explicit_inputs`, `covering` | The eight inputs give `Inputs21`; from them (`Exhibited`), for r ≥ 3, `Uniform (r+1)` and `Limited 21` give `Paid r` | Theorem 2 | Exact: τ ≤ (k − 1)ν with k = r + 1 |
| `local_decomposition`, `decomposition` | As in Bridge.lean | §10 | Unchanged |

**2.2 What `Screened` contains (TenDependencies.lean L1019–1032).** For B on `Fin 21` and a packing J:
- `triples`, `order` (11 ≤ \|pts B\| ≤ 21), `number` (ν = 10), `tenRows`;
- `selected : Chosen B J rank` (L956–962): J is maximum and spans; every maximum L missing d points has E(J) + d ≤ E(L); at full support and equal energy, rank J ≤ rank L;
- `connected`: every maximum packing is connected;
- `candidates`: every triple of B shares a pair with a row of J;
- `exchanges`: every packed N ⊆ B ∖ J passes `PassesExchange` (L989–995): \|N\| ≤ \|near J N\|, and at equality the swapped packing is connected, satisfies the energy inequality and the rank rule;
- `links` (`LinkScreen`, L548–565): at every point, the link in B and the link in B ∖ J satisfy `NoLinkReduction 1` and have the same points; `StableAt 10`; order ≥ 5; minimum degree ≥ 3; ≥ 10 edges; g ≥ 2q for q ≤ 12; 2g ≥ 3q; the K1 bounds; complete for q ≤ 6; in the residual link each point misses at most one other for q ≤ 6; three degree rules;
- `graph` (`ShadowScreen`, L619–626): every cut keeps ≥ 21 internal shadow pairs; \|Q\| ≥ 51 for n ≤ 12 and ≥ 48 always; the balanced-cut inequality; \|Q\| ≤ \|B\|; 4\|Q\| ≤ 3\|B\| for n ≤ 13;
- `uncovered`: τ₂(B ∖ J) ≥ 21.

`survived` (L1052) proves `∃ J, Screened B J rank` for every counterexample and **every** rank, from NineCheck, DeletionCheck, CutGraphCheck and K1Table. `FinalSearch` (L1035) asks for one rank `Code (Fin 21)` such that no (B, J) passes. Only comparisons at full support and equal energy matter, so the rank may be chosen separately for each support size.

**2.3 Local rebuild (25 Dec).**
- **Setup.** Lean 4.33.1 (819816b) and Mathlib `0df444a` from a local cache, the revisions of `lake-manifest.json`. No downloads. Each module compiled with `lean -DwarningAsError=true` in dependency order. `SHA256SUMS`: 144 files OK.
- **Build.** 106 of 106 modules, 132 s wall with two workers.
- **Axioms.** `ci/upstream.py --axioms` on `Audit.lean`: "492 reports checked. Only standard axioms." `ci/ten_controls.py` on `TenAudit.lean`: "All 67 axiom reports passed". All 67 use only `propext`, `Classical.choice` and `Quot.sound`; `twice_order` and `parity_allowed` use `[propext, Quot.sound]`.
- **Controls.** `ci/negative-lean.py`: 38 unchanged copies accepted, then all 38 edits rejected. `ci/ten_controls.py`: 40 unchanged controls accepted, then all 40 mutations rejected at unchanged proof lines. The mutations include every input replaced by `True` (in `deletion_check`, `deletion_through_ten`, `explicit_inputs` and `witness_inputs`), `Limited 10` → `Limited 11`, `2*nup A` → `1*nup A`, `(A \ P)` → `A`, `Uniform 3` → `Uniform 4`, `Limited 21` → `Limited 22` and `51 ≤` → `52 ≤`.
- **Kernel replays.** `leanchecker --fresh -v Audit` and `leanchecker --fresh -v TenAudit` both exited 0.
- **Trust grep.** No `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` or `axiom` declaration in `formal/`.
- Not rerun: `ci/upstream.py --upstream`, which fetches the pinned Formal Conjectures file. CI ran it.

## 3. The eight inputs

| Input | Used by | Lean | Established by | Our status |
|---|---|---|---|---|
| NineCheck | Thm 1, 2 | Nine.lean:11 | [nine] §§2–5 and its programs (xhqdnr) | The verification guide in `erdos-719-link-covers`: every program step matched to the text, local rerun |
| DeletionCheck | Thm 1 (p = 10; p = 15 rows), 2 | DeletionTable.lean:28 | f2baa5's `ci/graphs.py`, rerun by EPAD | Program ↔ `Floors` matched field by field; literal Lean predicates hold for q ≤ 9 |
| CutGraphCheck | Thm 1 (the 51 bound), 2 | FiniteGraph.lean:26 | [nine] §7 and graphs9 mode 12 | **Proved in full by our own exhaustive search** (§5) |
| K1Table | Thm 1 | TenDependencies.lean:33 | `graphs.cpp` k = 1 rows (`ci/graphs.py`) | q = 7, 8, 9 reproduced literally (§5); q = 10, 11 not reproduced |
| FinalSearch | Thm 1 | TenDependencies.lean:1035 | `catalog.cpp`, `mass.cpp`, `search.cpp`, `cnf.cpp`, CaDiCaL + LRAT | **Reproduced independently** (§4) |
| LinkGraphCheck | Thm 2 | FiniteGraph.lean:14 | [nine] §2 and graphs9 modes 10, 11 | q ≤ 9 literal; also follows from DeletionCheck in about 20 lines |
| GraphEightNine | Thm 2 | Short21.lean:13 | `graphs.cpp` k = 2 | Matched; reproduced on all classes at q = 8, 9 |
| ShadowTwelve | Thm 2 | Short21.lean:20 | `cuts.cpp` | Matched; reproduced (§5) |

## 4. FinalSearch, reproduced independently

**4.1 Method.** Three programs in plain C, written from the paper's text and the Lean statement (they are not part of this repository):
- `gen.c` builds the catalogue level by level with its own canonical form (colour refinement and individualisation on the repeated points and core rows).
- `elim.c` writes, for each class, a refutation tree. Its nodes are: contradiction, a cover by ≤ 20 pairs, an 11-packing, or a branch on a triple or a pair.
- `check.c` shares no code with `elim.c` except the tie-break order. It rebuilds the candidates and the exchange constraints from their definitions, replays every node naively and accepts a class only if every leaf is re-derived.

**4.2 The catalogue (rerun 25 Dec).** `gen 1` produced 2,950,247 ten-row classes in 55 s with one process. All 62 (rows, support) counts for 1 to 10 rows equal `mass.txt`, including 4, 328, 11,291, 102,338, 368,144, 680,217, 758,705, 565,313, 300,850, 118,946, 35,423, 7,651, 1,037 at supports 9–21. A relabelling test on 200,000 random samples gave 0 code mismatches. The 12,088 lines of `hints.txt` map to classes of the same support (12,088 of 12,088).

**4.3 Every rule of the checker, against `Screened`.**

| # | Rule in `check.c` | Field of `Screened` it uses | Paper |
|---|---|---|---|
| R0 | Candidates: non-row triples on the n points that share a pair with a row | `candidates`; `selected.spans` | §4 |
| R1 | A candidate touching one row is dropped if the swap with that row is forbidden | `exchanges`, \|N\| = 1 | §4 |
| R2 | Two pair-disjoint candidates touching one row together cannot both be present (ν = 11); touching two rows, not if the swap is forbidden | `exchanges`, \|N\| = 2 | §4 |
| R3 | The same for three candidates and at most three rows | `exchanges`, \|N\| = 3 | §4 |
| R4 | "Forbidden" means: energy below E(J) + d while losing d points, disconnected, or (equal energy, full support) smaller rank | `PassesExchange`; `selected.loss`, `selected.first`; `connected` | §4 |
| R5 | Every used pair has ≥ 3 completions; a used pair with exactly 3 possible completions forces them | `links.three` (degree ≥ 3 in the link) | §2 |
| R6 | Link reductions of size 1 (the other neighbours of an edge's ends lie in ≤ 1 point) and size 2 (edges jk and cd with those neighbours inside {c, d}), in B and in B ∖ J | `links.full`, `links.residual` | §§2–3 |
| R7 | Feasible link order: q ≥ max(5, required pairs), edges ≥ f(q) with f = 10, 15, 18, 24, 19, 20, 22, 24 at q = 5..12 and ⌈3q/2⌉ beyond | `links.five`, `clique`, `k1`, `edges`, `large` | §§2, 6 |
| R8 | A link that must have order ≤ 6 is complete: degree test and forced triples | `links.clique` | §6 |
| R9 | Shadow: possible pairs ≥ 51 (n ≤ 12) or 48; Σ max orders ≥ 2·that; the balanced-cut inequality; for n ≤ 12 every cut keeps ≥ 21 possible internal pairs | `graph.small`, `large`, `balanced`, `cuts` | §6 |
| R10 | Clique partitions of the conflict graph of R2 bound each link by rows + cliques and \|B\| by 10 + cliques; then 3\|B\| ≥ Σ f(q_x), \|B\| ≥ \|Q\|, and 3\|B\| ≥ 4\|Q\| for n ≤ 13 | `exchanges`; `links`; `graph.sum`, `graph.short` | §6 |
| L1 | Leaf: ≤ 20 pairs meet every possible non-row triple | `uncovered` | §2 |
| L2 | Leaf: 11 pairwise pair-disjoint triples among rows and required triples | `number` | — |
| B | Branch: a triple in or out; a pair used or unused | case split | — |

- Each rule uses only weaker forms of the fields (for example f(11) = 22 where `K1Bounds` gives 23). So a class accepted by the checker admits no labelled (B, J) passing `Screened`.
- **The checker uses no external input.** NineCheck, DeletionCheck, CutGraphCheck and K1Table enter only through the fields of `Screened`, and `survived` derives those in Lean.
- Classes on at most ten points do not occur: `Screened.order` requires 11 points. The search closes them by a balanced cut.
- **The rank.** We use the author's code order for supports 11–15 and our own canonical order for every other support. Ties occur only at equal support, so this is one function `Code (Fin 21)`, as TEN-DEPENDENCIES.md allows. The author's CNF uses the same order on 11–15: `Conf::lower` compares canonical codes. Our `theircode.h` reproduces that order: 0 mismatches over 100,000 random relabellings.

**4.4 Results.**

| Run | Input | Settings | Accepted by the checker | Left |
|---|---|---|---|---|
| **Pass 1, rerun 25 Dec** | all 2,950,247 | single exchanges at the root, pair exchanges after it, probing depth 1, 20 nodes; no rank test | **2,913,229** (332 by a balanced cut, 1,653,841 at the root, 1,259,056 after probing or search); FAILED 0, malformed 0. Elimination 567 s and checking 831 s, on two cores | 37,018 |
| Passes 2–5 (24–25 Dec) | the residue | rank test, three-triple exchanges, probing depth 3, up to 10⁶ nodes | counted in the union below | — |
| Author's order on supports 11–15 (25 Dec) | the 17,470 classes there not yet valid under that order and not in the LRAT set | 4,000 nodes | 17,470 | 0 |
| **The LRAT classes under the author's order, 25 Dec** | the 12,051 classes that had no witness of ours | probing depth 3, 15,000 nodes | **9,704**; FAILED 0, malformed 0. Elimination 1,112 s, checking 707 s, one core | 2,347 |
| **The same, deeper, 25 Dec** | those 2,347 | probing depth 3, 100,000 nodes | **1,256**; FAILED 0, malformed 0. Elimination 1,970 s on two cores | 1,091 |

**Status under the consistent rank** (the union of all checker-accepted records; author's order on supports 11–15, ours elsewhere):

| Support | Classes | Accepted by our checker | Only the author's CNF + LRAT |
|---|---|---|---|
| 9–10 | 332 | 332 | 0 |
| 11 | 11,291 | 11,224 | 67 |
| 12 | 102,338 | 102,022 | 316 |
| 13 | 368,144 | 367,652 | 492 |
| 14 | 680,217 | 680,020 | 197 |
| 15 | 758,705 | 758,686 | 19 |
| 16–21 | 1,029,220 | 1,029,220 | 0 |
| **all** | **2,950,247** | **2,949,156** | **1,091** |

So 10,997 of the author's 12,088 SAT classes now also have a refutation of ours.

FAILED and malformed records: 0 in every checker run.

**4.5 The classes that rest only on the author's certificates.** 1,091 classes have no refutation of ours (supports 11–15, table above). Every one is in the author's LRAT set. For these classes the evidence is the author's pipeline: C++ candidate pruning (`conditions.hpp`), the CNF built by `cnf.cpp`, and the LRAT refutations, which EPAD replayed with cake_lpr on 19 Dec. We read every clause family of `cnf.cpp` and every pruning rule against the paper and found no unsound rule. Each is a consequence of a `Screened` field:
- ≥ 3 completions → `three`;
- q ≥ 5 → `five`;
- 51/48 → `graph`;
- exchanges with up to four rows → `exchanges`;
- irreducibility features 1, 2, 4 and the small-component test → `full`/`residual` (by the hand lemma of [links §3]);
- complete at q ≤ 6 → `clique`;
- at most one non-neighbour → `almost`;
- g ≥ 2q → `edges`;
- the K1 rows → `k1`, `degreeExtra`.

We did not rerun their CNF or LRAT pipeline.

## 5. The graph inputs, reproduced

All by our own code, written from the Lean text. Our own scripts are not part of this repository. Python runs with `-I`.

- **CutGraphCheck, all three conjuncts (new, 25 Dec).** `cut51.py` is an exhaustive search on the absent pairs H.
  - Putting absent pairs back keeps every hypothesis. "Maximum degree ≤ s − 6 and every cut keeps ≥ 21 internal pairs" survives deleting edges of H. So graphs with that property can be grown one edge at a time up to isomorphism.
  - On 12 points: 1, 2, 5, …, 8,404, 2,718, 75, 2 graphs at 1–15 absent pairs, **none at 16**. On 11 points: none at 5. The first nine counts equal the numbers of all graphs with maximum degree 6 on 12 points.
  - Hence |Q| ≥ 51. The levels list every graph meeting the hypotheses, so the other conjuncts follow: on 11 points every degree is ≥ 6, and 194 + 2k ≤ 4|Q| holds at every level, tightest at |Q| = 51 with k = 0.
  - No nauty and no `graphs9.cpp`. 42 s.
- **ShadowTwelve (new, 25 Dec).** The same search with the cut threshold 2p + 1 and the bound 32 + 2p. On 12 points with maximum absent degree 6: for p = 11, the counts reach 32 graphs at 10 absent pairs and none at 11 (13 needed); for p = 12, 11 graphs at 6 and none at 7 (11 needed). So `32 + 2p ≤ |Q|` holds for both p, without nauty and without `cuts.cpp`. Under 3 s. This agrees with our 24 Dec reproduction (12,533 and 116,688 shadow classes).
- **K1Table** (24 Dec, `check_graphs.py`; rerun 25 Dec with the same counts and 0 failures, 60 s after our own enumeration of all 1,044, 12,346 and 274,668 graphs on 7, 8 and 9 points). On every graph of order 7, 8, 9 with minimum degree ≥ 3 below the bound (141, 2,570 and 39,667 classes), the literal Lean conjunction `NoLinkReduction 1 ∧ StableAt 10` fails, or the K1 bound holds. The table is tight at q = 9: 2 graphs with 19 edges and 6 with 20 pass both predicates, all with minimum degree 4, as `nineThree` requires. q = 10, 11 (1,073,736 and 5,393,580 graphs) were not reproduced.
- **GraphEightNine.** Same script. 5,137 classes at q = 8 and 87,063 at q = 9; every one fails `NoLinkReduction 1 ∧ StableAt 11`. Two 9-point graphs with 19 edges pass both, so the bound 2q + 1 is tight.
- **DeletionCheck, LinkGraphCheck.** Literal Lean predicates on every graph with q ≤ 9: no violation. The repository's program for DeletionCheck is f2baa5's, which EPAD reran.

## 6. Issues

- **I1: resolved by c797db9.** Before it, the k = 1 graph table entered the search without being a displayed hypothesis. It is now the separate input `K1Table`, and the dependency of Theorem 1 on DeletionCheck and CutGraphCheck is explicit.
- **I2: the C++ search itself emits no certificate.** Our eliminator and checker now cover all but 1,091 classes, and those 1,091 have LRAT refutations.
- **I3 (minor).** The EPAD record cites `bd8b520`, which has no Lean; its run failed on a runtime install, as the review notes. `c797db9` is the commit to cite now.
- **I4 (minor).** The README sentence on the RUP checker could add that the CNFs encode necessary conditions after C++ pruning. TEN-DEPENDENCIES.md now says so.

## 7. Conclusion for the reviewer

**The points left open:**
- **The link from the SAT encodings to the hypotheses** is now a Lean theorem: `deletion_check` derives the old hypothesis from five displayed inputs. The exclusion that the programs must establish is the explicit `FinalSearch`.
- **The catalogue** was regenerated independently; every count agrees.
- **`FinalSearch` itself** was reproduced by our own eliminator and a separate checker, under one rank. Our checker accepts refutations for 2,949,156 of the 2,950,247 classes. The other 1,091 are among the author's LRAT-refuted classes. No class is covered by neither.
- **The graph inputs:** CutGraphCheck proved in full by our code; K1Table (q ≤ 9), GraphEightNine and ShadowTwelve reproduced.

**What needs attention:**
- **No real error found.**
- K1Table at q = 10, 11 and NineCheck's computations are the remaining computer inputs of Theorem 1 that we did not reproduce ourselves. NineCheck is covered by the link-covers guide.

**Honest limits:**
- The five or eight inputs remain outside Lean.
- For 1,091 classes `FinalSearch` rests on the author's C++ pruning and CNF encoding (read against `Screened`, not rerun by us) plus the LRAT refutations EPAD replayed.
- Our checker is C code, not a proof checker. It shares only the tie-break order with the eliminator, and every one of its rules is a weaker form of a `Screened` field (§4.3).
- `K1Table` at q = 10, 11 and the `NineCheck` computations are the remaining computed inputs of Theorem 1 that we did not regenerate with our own code. `NineCheck`'s programs were rerun locally (link-covers guide).

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
