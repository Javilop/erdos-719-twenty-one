# A direct formula for each of the 12,088 cases

Javi Lopez · 28 December 2026 · [Erdős #719, u3qaa6](https://erdosproblemaday.com/submission/u3qaa6)

This is a second way to check the computational part of [FinalSearch](../formal/TenDependencies.lean#L1019-L1036). It takes the ten triples of a catalogue entry as its instance data. The original C++ search, preprocessing, SAT profiles and CNF generator are unnecessary for this route. The rank convention in [theircode.h](../alternative/theircode.h) is shared. Using one order across both parts of the calculation matters.

## Accounting for the entire catalogue

The [tree replay at 83cab78](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/52305611729) checked 2,938,163 distinct classes. Its 2,938,159 classes outside [hints.txt](../hints.txt) cover the complement of the list. Four more are on the list. Here we retain **all 12,088** listed indices, including the four overlaps. The disjoint count is therefore

$$2{,}938{,}159+12{,}088=2{,}950{,}247.$$

The second generator checks the original catalogue byte for byte after translation. The SHA-256 of the entire file is `35ce7b72bb24dd43ded9e8cbb3c7a0f9d367244db390ac7ed8bf57e42723bfde`. The selection uses zero-based line numbers. [verify.py](verify.py) checks this digest, the case list and the selected records. Within each row the ten masks occupy exactly the indicated support. No auxiliary pruning data enter the formula. Neither a count nor membership in the list is a refutation.

| Support | 11 | 12 | 13 | 14 | 15 | 16 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct formulas | 1,200 | 6,123 | 4,072 | 558 | 119 | 16 | 12,088 |

## Why a surviving family satisfies the formula

Fix a labelled instance of [Screened](../formal/TenDependencies.lean#L1019-L1032) and its selected packing $J$. Relabel its support as $0,\ldots,n-1$. The rows span the support by [Chosen](../formal/TenDependencies.lean#L956-L962). Rank connected ten-row packings by the lexicographic order of their canonical codes, giving each isomorphism class its position in that order. Extend the rank arbitrarily to other families. The cases where a rank comparison is made below are all connected packings of size ten. Thus the same rank works throughout. The following instructions correspond to [direct.cpp](direct.cpp).

1. Assign true to each of the ten rows. Introduce a variable for every other triple containing a pair of some row and set it according to membership in the family. All remaining triples are false by the candidate condition.
2. Consider a set $N$ of at most four pair-disjoint alternatives. Write $a$ for the number of rows sharing a pair with any of them and $b=|N|$. If $a<b$, taking all the alternatives produces a larger packing. If $a=b$, replace the touched rows by the alternatives to get $L$. This is a maximum packing, so it is connected. Let $d$ be the number of points lost. Its energy must be at least $E(J)+d$. In case of equal energy and no loss, its code cannot precede that of $J$. These are [the exchange conditions](../formal/TenDependencies.lean#L989-L1017). The program computes energy as the sum of intersection sizes over unordered pairs of rows. Each point in $r$ rows contributes $\binom r2$, as in [the definition](../formal/TenDependencies.lean#L671).
3. For each such violation add the clause forbidding simultaneous membership of the alternatives. Pruning a set that contains a forbidden singleton or pair only omits redundant clauses. A prefix touching more rows than the width being tested cannot return to equality or increase the packing at that width. The program discards any singleton forbidden in step 2 from subsequent link counts.
4. Assign a shadow variable to each pair. A present triple forces each of its pairs. Every used pair has at least three completing vertices by the minimum degree in [LinkScreen](../formal/TenDependencies.lean#L548-L565). The redundant clauses removing each possible pair of completions express the same lower bound. [ShadowScreen](../formal/TenDependencies.lean#L619-L626) gives 51 shadow pairs for $n\le12$ and at least 48 otherwise.
5. For each vertex, count its $q$ shadow neighbors and $m$ incident triples. These are precisely the order and edge count of its link. The lower bound on $q$ is five. For $q=5,\ldots,15$ use the respective lower bounds on $m$ in the following table.

| $q$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $m$ at least | 10 | 15 | 18 | 24 | 19 | 20 | 23 | 24 | 20 | 21 | 23 |

For orders five and six the link is a clique. This also gives minimum degree four. Orders seven through eleven use [K1Bounds](../formal/TenDependencies.lean#L23-L30). Order twelve uses $m\ge 2q$. Larger orders use $2m\ge 3q$. For $7\le q\le10$ and $m<2q+3$, the degree of every active link vertex must be at least four by `degreeExtra`. A pair degree is exactly that degree in the link.

All counters in the code have a satisfying extension. At a merge of two lists of indicators $A_i=[a\ge i]$, $B_j=[b\ge j]$, choose $R_k=[a+b\ge k]$. Slot zero is true and out-of-range slots are false. The two clause families say

$$
 A_i\land B_j\implies R_{i+j},
 \qquad R_{i+j+1}\implies A_{i+1}\lor B_{j+1}.
$$

Both follow from addition. The bottom lists are a single literal or the empty count. Induction therefore supplies all auxiliary variables. This proves the direction needed to use an UNSAT certificate. We omit the remaining screen conditions, including explicit tests for small covers.

## Replay

The local RUP run checked 12,069 refutations using exchanges of width at most three and 19 using width at most four. The width-four indices are listed in [verify.py](verify.py). Together they used 167,301,355 derived clauses in the local run. Each uses a fresh formula. The list selects the number of exchange tests only. A timeout, parse error or surviving model never counts as a refutation. The SHA-256 of the sorted formula ledger is `5968059d0d7cf2d8b6ba9bf665d432d744d9d597baf94cbacc8444e18de5e8a8`. Each line contains the original index, width, variable count, clause count and SHA-256 of the DIMACS bytes with one ASCII space between fields and one final line feed.

Use Python 3, C++20 and CaDiCaL 2.1.2. Run the following from the repository root in a clean working directory. Reuse an existing `work/level10.txt` of the checked digest by skipping the first command. The first command only builds the catalogue and checks labelled masses. The [second generator](../alternative/run.py) checks the identical file independently.

```bash
JOBS=2 python3 -B ci/triples.py --step catalog --work work --out out
python3 -IBS direct/verify.py --extract work/level10.txt --out rows.txt
bash ci/install-cake.sh cake
python3 -IBS direct/verify.py --rows rows.txt --case 35593 --cake cake/cake_lpr --out sample
```

The example is one of the width-four cases. Its formula has 4,835 variables and 81,797 clauses. Its SHA-256 is `36a9ff0c46867942e799cdd436d32b2f62d11e86559971705c1eb0e4f857c9bb`. The checker also accepts the positive control and rejects three invalid traces and an attempt on a satisfiable formula.

For a complete dual check use the next two commands. One worker is the default. The [public workflow](https://github.com/Javilop/erdos-719-twenty-one/actions/workflows/direct.yml) separates the sorted indices by position modulo four. Its jobs use both the local [RUP checker](../src/rup.cpp) and pinned [cake_lpr](../ci/install-cake.sh). The final job checks the exact set, ordering, depth and formula digests across all shards. The merge audits the ledgers. Rechecking an individual proof requires running the corresponding case.

```bash
python3 -uIBS direct/verify.py --rows rows.txt --cake cake/cake_lpr --out results
python3 -IBS direct/verify.py --merge --out results --dual
```

The LRAT checkers certify the propositional contradictions. The arguments about the catalogue, rank, tree rules and translation to clauses remain external. This route leaves the five hypotheses in the existing Lean reduction explicit. It does not settle the unrestricted Erdős problem.

The direct translation and its replay were prepared with OpenAI Codex. The common rank routine and earlier second search have the credits in the [alternative guide](../alternative/README.md).
