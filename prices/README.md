# Covering through 21 with two fewer hypotheses

Javi Lopez · 29 December 2026 · [EPAD u3qaa6](https://erdosproblemaday.com/submission/u3qaa6)

The new [Lean proof](SharedPrices.lean) removes `LinkGraphCheck` and `GraphEightNine` from the eight inputs of [the earlier route](../formal/TenAudit.lean). [PriceAudit](PriceAudit.lean) spells out the six remaining hypotheses for each of the same three conclusions. The bound on packing number is still 21. The result on Erdős #719 still has the restrictions in the two decomposition statements.

| Input | Evidence outside the new reduction |
| --- | --- |
| `NineCheck` | [Covering through nine](https://erdosproblemaday.com/submission/xhqdnr) |
| `DeletionCheck` | [Graph floors](../formal/DeletionTable.lean) for link graphs in the deletion argument |
| `CutGraphCheck` | [Written proof](MATCHING-CUTS.md), also applicable to the earlier route through nine |
| `K1Table` | [Extra rows](../formal/TenDependencies.lean) for the ten-row search |
| `FinalSearch` | [Second search](../alternative/README.md) and [12,088 direct refutations](../direct/README.md) |
| `ShadowTwelve` | [Written proof](MATCHING-CUTS.md) for both orders of the packing parameter |

Theorem 1 (deletion) still uses the first five inputs. The change concerns Theorem 2 and its corollary. The previous implementations and papers are unchanged.

## Why the two hypotheses disappear

Choose a counterexample among families of four-sets with packing number **at most** 21, minimizing the number of members. Thus every subfamily of smaller packing number satisfies the conclusion. This gives exactly `FirstFailure`. We can apply the price argument immediately, without assuming the result through 20. This removes the use of `LinkGraphCheck` through the earlier theorem.

Write $L_v$ for a link, $p_v$ for its packing number, $t_v$ for its pair-covering number and $s_v$ for its support size. By deletion and the first-failure argument $p_v\ge11$ and $t_v\ge2p_v+1$. The order $n$ of the family is at least 12 and

$$
 23n\le\sum_v t_v\le 292+6(n-10).
$$

Thus $n\le13$. Each $s_v$ is 11 or 12. Score each link with

$$
 2|L_v|+t_v+2\mathbf{1}_{s_v=11}\ \ge\ 167.
$$

Here is the arithmetic behind [local_score](SharedPrices.lean). Write $e$ for the number of shadow edges and $q$ for a point's degree in that shadow. The graph-link orders sum to $2e$, their edge counts to $3|L_v|$.

* For $p_v=11$ the graph floors give $3|L_v|\ge4e$. The two support sizes give $e\ge53,54$ respectively. Hence $|L_v|\ge71,72$. This avoids the improved degree-eight and degree-nine rows in `GraphEightNine`.
* For $p_v=12$ on eleven points $e=55$ and the table gives $18|L_v|\ge26e-17\cdot11$, hence $|L_v|\ge70$. On twelve points $e\ge56$. Two vertices of degree five would leave at most $\binom{10}2+10=55$ edges. Thus the loss against $2q$ is at most one per vertex with at most one extra unit. Now $3|L_v|\ge224-13=211$, so $|L_v|\ge71$.
* For $p_v\ge13$, use [above_twelve](../formal/Floors21.lean) giving $|L_v|\ge70$.

In particular all links have size at least 70. At $n=12$ this contradicts the average over the packing of 51 blocks. At $n=13$ we use the following global restriction.

**At most six links have support eleven.** The missing vertex pairs of the four-set family form a matching since every vertex has at least eleven neighbours. For a link of order eleven, three missing pairs on its support would fit in the side of size six of a $5+6$ partition. The internal shadow edges would cover the link at cost at most $25-3=22$. Thus it has at most two missing pairs. All missing global pairs except the one at this vertex are missing inside that link. Consequently the global matching has at most three edges, giving the assertion.

Summing the scores now gives

$$
 8|\mathcal F|\ge 13\cdot167-310-2\cdot6=1849,
 \qquad 4|\mathcal F|\ge925 .
$$

But averaging the packing of 65 blocks on thirteen points gives $65|\mathcal F|\le21\binom{13}4$, hence $4|\mathcal F|\le924$. The induction on rank and ordered-link transfer are unchanged.

## Checks

The [workflow](../.github/workflows/prices.yml) tests the two routes separately.

1. With the pinned Lean and Mathlib 4.33.1 dependencies available, start in `formal/` in a clean checkout.

```bash
set -euo pipefail
lake build --wfail TenDependencies
cp ../prices/{SharedPrices,PriceAudit}.lean .
lake env lean -j1 -s65536 -DwarningAsError=true -o .lake/build/lib/lean/SharedPrices.olean SharedPrices.lean
lake env lean -j1 -s65536 -DwarningAsError=true -o .lake/build/lib/lean/PriceAudit.olean PriceAudit.lean | tee price-axioms.txt
lake env python3 -B ../prices/price_controls.py . price-axioms.txt
lake env leanchecker --fresh -v PriceAudit
```

The controls require all 18 axiom reports, compare all three conclusions with the original text, and require 28 unchanged applications to compile and 28 altered statements to fail at their proof lines.

2. Optionally stress-test the grouping argument from the repository root with C++20 and nauty. Use `geng` instead of `nauty-geng` where appropriate.

```bash
set -euo pipefail
c++ -O3 -std=c++20 prices/cuts.cpp -o test-cuts
for m in 11 13 16; do nauty-geng -q -D6 12 "$m:$m" | ./test-cuts "$m"; done
```

The program tests constructive choices of cuts on 12,533, 116,688 and 2,743,400 input graphs respectively. It counts present crossing pairs directly for every returned witness. These runs test the construction. The written proof is independent of the catalogues.

I directed this project. OpenAI Codex (Astra) developed and wrote this argument, the Lean proofs and the test code. No independent human verification is claimed.
