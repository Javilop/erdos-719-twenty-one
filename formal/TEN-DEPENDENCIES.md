# Explicit inputs for ten triples after deletion

This note supplements [Sections 2–7 of the paper](../paper.tex) and the [original conditional bridge](Bridge.lean) at [d1c9acaa](https://github.com/Javilop/erdos-719-twenty-one/tree/d1c9acaa57a057d07856ca05bff1587b2617641f). The new modules import that bridge unchanged. All new names below lie in `Sauer.Links.Ten`.

**Theorem 1 still requires five external inputs. Theorem 2 requires eight.** The extra graph table at deletion threshold one is now a separate argument. The new proof derives the old `TenDeletionCheck` from the five inputs, including a finite exclusion stated after the mathematical tests. No program output is imported as an axiom.

## Statements

The short entry points are in [TenAudit.lean](TenAudit.lean). The proofs of the reductions are in [TenDependencies.lean](TenDependencies.lean).

* `deletion_check` gives the [old 21-point input](TenRemoval.lean). Then `deletion_through_ten` gives Theorem 1 on arbitrary linearly ordered point types. For a finite family of triples with maximum packing size $p\le 10$, some maximum packing $P$ satisfies $\tau_2(A\setminus P)\le 2p$. Only the triples in $P$ are deleted. The pairs need only cover the remaining triples.
* `explicit_inputs` constructs the old [Inputs21](Short21.lean) from eight explicit arguments. `covering` gives Theorem 2 with $k=r+1\ge 4$, packing number at most 21 and factor $r$.
* `local_decomposition` and `decomposition` retain the additional hypotheses of [Bridge](Bridge.lean). The former assumes `Mixed r 21 11` on the simplices. The latter bounds every packing of simplices by 21. The unrestricted Erdős–Sauer problem remains open in this development.

## External inputs

| Assumption | Role |
|---|---|
| [NineCheck](Nine.lean) | The ordinary pair-cover inequality for triples through packing number nine on `Fin 19`. The existing `nine_transfer` removes the alphabet bound. |
| [DeletionCheck](DeletionTable.lean) | The previous graph bounds on at most twelve active points. For Theorem 1 we use $p=10$ with stability and the unconditional rows at $p=15$ for residual graphs of order six. |
| [CutGraphCheck](FiniteGraph.lean) | Theorem 1 uses the 51-edge consequence for shadows on 11 or 12 points. The existing bridge also has access to the other conjuncts. |
| [K1Table](TenDependencies.lean#L23-L36) | The additional graph bounds at $k=p-9=1$ detailed below. |
| [FinalSearch](TenDependencies.lean#L1019-L1036) | Exclusion of every surviving labelled instance, with one consistent ranking. This includes the catalogue, search and propositional stages together. |
| [LinkGraphCheck](FiniteGraph.lean) | The earlier irreducibility and deletion bounds through order eleven. Required for the full bridge. |
| [GraphEightNine](Short21.lean) | At $p=11$, orders eight and nine require at least $2q+1$ edges. |
| [ShadowTwelve](Short21.lean) | At $p=11,12$, twelve active points with minimum degree five and at least $2p+1$ internal edges in every cut require $32+2p$ edges. |

The first five form `DeletionInputs`. Adding the last three gives `Exhibited`. Review of the search identified the need to display `K1Table` separately from the graph inputs already present in `Inputs21`.

## The graph table and its use

For `K1Table` the graph $G$ is a nonempty family of pairs on `Fin 21`, with `NoLinkReduction 1 G`, [StableAt 10 G](Stable.lean) and minimum degree at least three. Counts use its support. Write $q$ for its order and $g$ for its size.

| $q$ | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|
| Lower bound on $g$ | 18 | 24 | 19 | 20 | 23 |
| Lower bound if some degree is three | 18 | 24 | 21 | 23 | 23 |

Thus for $7\le q\le 10$, $g<2q+3$ forces minimum degree at least four. The proof `degree_floor` uses both degree-three entries. [K1Range](TenDependencies.lean#L1144-L1153) includes the narrow ranges $19\ldots20$ at order nine and $20\ldots22$ at order ten only when some vertex has degree three, matching the skip in [graphs.cpp](../src/graphs.cpp#L98-L145).

There is also a sufficient witness formulation, `witness_inputs`. It replaces three assumptions with `K1Witnesses`, `K2Witnesses` and `CutWitnesses`.

* [GraphWitness](TenDependencies.lean#L1086-L1095) expresses the two matchings and their vertex covers checked by [certificate.hpp](../src/certificate.hpp). An empty first matching gives a direct reduction. Otherwise the first matching $J$ is maximal, has size at least $k-1$, and its deletion leaves a graph coverable by $|J|+2$ vertices. Stability forces the extension to equal $J$. The second matching, of size at least $k$, contradicts the required rigidity there. Lean proves both graph-table implications and the minimum degree two needed at $k=2$.
* [CutWitnesses](TenDependencies.lean#L1205-L1210) asks only for cuts at 53 or 55 present pairs, respectively 13 or 11 absent pairs as in [cuts.cpp](../src/cuts.cpp). Lean pads any sparser counterexample to the required size while preserving minimum degree and the lower bounds for every cut.

The generation of all graphs and the correctness and coverage of the concrete witnesses in [the graph checks](../ci/graphs.py) remain external.

## Passing from a counterexample to a surviving instance

Assume a failure at ten. The proof `survived` derives [Screened](TenDependencies.lean#L1019-L1032) for some packing $J$ and **any fixed ranking**. It uses the first four inputs. In particular it establishes the following facts.

1. Every triple extends to a maximum packing. The graph links are irreducible both before and after deletion of any maximum packing. Every used pair has at least three completions and deletion preserves the shadow.
2. The support has 11 to 21 points. Every maximum packing is connected under intersection. Every candidate touches a selected row.
3. For each link, `screen_link` derives [LinkScreen](TenDependencies.lean#L548-L565). This includes stability, the extra table, order at least five, $g\ge 2q$ through order twelve and $2g\ge 3q$ in general. Links of order five or six are complete. In the corresponding residual link each vertex misses at most one other vertex.
4. Every cut of the shadow leaves at least 21 internal pairs. The proof `screen_shadow` gives the 51-edge bound through order twelve, the 48-edge bound in general, the integer balanced-cut inequality and the two bounds from summing link sizes. For orders 13 to 21, [long_shadow](TenDependencies.lean#L236-L281) uses a parity potential with the existing greedy cut lemma. A credit of at least $51/120$ per vertex gives $42+13\cdot 51/120>47$.
5. Write $E(M)=\sum_x\binom{d_M(x)}2$. Among maximum packings first minimize $E(M)+|\mathrm{pts}(M)|$, then $E(M)$. The alternating-path argument in `optimal_spans` proves that such an optimum spans. Minimize the rank among those optima. Every maximum packing $L$ missing $d$ active points now satisfies $E(J)+d\le E(L)$. At full support and equal energy the rank of $J$ is at most that of $L$. The proof `exchange_test` applies to any packing of new triples, including the exchanges through four rows used in the search.
6. The only residual price required in `Screened` is $\tau_2(B\setminus J)\ge 21$ for this selected packing. A failure of the deletion theorem would give that price for every maximum packing.

## What the final search must establish

`FinalSearch` asks for a single function from packings on `Fin 21` to `Fin 2950247` for which **no** labelled pair $(B,J)$ satisfies `Screened`. A catalogue ranked by canonical code provides the intended model for this function. Only comparisons at full support and equal energy matter. The order can depend on support size. Search and SAT steps that compare ranks must use a consistent order for all instances of that size. The Lean proof does not compute the canonical code or prove it invariant under relabelling.

[Catalogue generation](../src/catalog.cpp), the [mass calculation](../src/mass.cpp), [necessary tests](../src/conditions.hpp), [search](../src/search.cpp), [CNF generation](../src/cnf.cpp) and [proof checking](../ci/triples.py) remain external. In particular, the correctness of the implementation, the correspondence of its pruning rules and formula encodings to `Screened`, and exhaustive coverage of the isomorphism classes still need independent justification. The paper reports 2,950,247 classes, with 332 on at most ten points, 2,937,827 discharged by search and 12,088 reaching SAT. Checking the propositional refutations establishes unsatisfiability of the generated formulas for that last group. It does not by itself prove `FinalSearch`.

## Checking the extension

Use Lean and Mathlib v4.33.1 with the same dependencies as the original bridge. After building the project, from `formal/` run

```sh
lake env lean -j1 -DwarningAsError=true TenAudit.lean > ../ten-axioms.txt
lake env python3 -B ../ci/ten_controls.py . ../ten-axioms.txt
lake env leanchecker --fresh -v TenAudit
```

`TenAudit.lean` prints the axiom dependencies of all 67 new theorems. The [controls](../ci/ten_controls.py) first compile 40 unchanged applications and then require type mismatches at the same lines under 40 altered hypotheses or conclusions. The five and eight mathematical premises are ordinary arguments, so they must also be read in the statements. The axiom reports alone cannot certify any of the external inputs.

Javi Lopez directed the work and used OpenAI Codex in the mathematical development, implementation, checks and writing. The paper and the existing Lean files give the preceding arguments and credits, including the link reduction of C. Davis and contributors.
