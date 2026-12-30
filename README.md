# Ten triples after deletion and twenty-one four-sets

**30 December 2026.** [Per-class exclusion from the definitions](FINAL-SEARCH.md) gives a self-contained mathematical specification, the proof of each pruning rule and two worked examples. Section 7 separates the ordinary nine-row input from the ten-row deletion calculation. The [diagnostic run](.github/workflows/diagnostics.yml) checks the examples and local source hashes. The exhaustive runs and Lean sources are unchanged.

**29 December 2026.** A [shorter route through 21](prices/README.md) removes two of the eight Lean hypotheses for Theorem 2. The [six-input proof](prices/PriceAudit.lean) preserves all three conclusions of the earlier route. Two of the six inputs now have [written proofs by grouping missing pairs](prices/MATCHING-CUTS.md), with an optional [public check](https://github.com/Javilop/erdos-719-twenty-one/actions/workflows/prices.yml). Theorem 1 still has five inputs.

**Reproduction note, 29 December 2026. Use CaDiCaL 2.1.2** with [the direct replay](direct/README.md#replay). The [public build](.github/workflows/direct.yml) uses the [pinned solver](ci/install-solver.sh). EPAD reports that on case 23128, CaDiCaL 3.0.1 produced a trace containing an already satisfied hint. The strict positive-hint reader in [rup.cpp](src/rup.cpp) rejects that step even though cake_lpr accepts the trace. The checker has been kept unchanged. With version 2.1.2 both checkers accepted the same trace in a fresh local replay of 23128 (4,901 variables, 39,661 clauses and 122,093 proof steps). After preparing the input and cake_lpr as in the direct replay, this case can be checked alone.

```bash
cadical --version
CADICAL="$(command -v cadical)" python3 -IBS direct/verify.py --rows rows.txt --case 23128 --cake cake/cake_lpr --out sample23128
```

The two search implementations use the **same canonical tie order**. See [the comparison code](alternative/theircode.h) and [the original catalogue](src/catalog.cpp). The computational checks leave the five hypotheses of the [Lean deletion theorem](formal/TenDependencies.lean#L1033-L1044) explicit.

**28 December 2026.** A [direct translation](direct/README.md) now checks the 12,088 cases assigned to SAT using the ten input triples, exchange conditions and local counts. Together with the [separate tree replay](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/52305611729) it gives an alternative check of the full search without the original preprocessing. The [dual replay](https://github.com/Javilop/erdos-719-twenty-one/actions/workflows/direct.yml) requires both proof checkers. This adds external evidence for the same conditional Lean result.

**28 December 2026.** A [second catalogue and certificate checker](alternative/README.md) now addresses the part of the ten-row search that did not emit LRAT proofs. It regenerates the entire original catalogue and checks trees for every index outside the SAT list. It also checks the two cut bounds. [Reproduction and downloadable certificates](https://github.com/Javilop/erdos-719-twenty-one/actions/workflows/alternative.yml). The Lean assumptions and the main verification paths are unchanged.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Reproduction code](ci) · [Finite checks](src) · [Lean statements](formal/Bridge.lean) · [Public workflow](https://github.com/Javilop/erdos-719-twenty-one/actions/workflows/verify.yml)

For a family of $k$-sets, a packing has no repeated $(k-1)$-set. Write $\nu$ for the maximum packing size and $\tau$ for the smallest number of $(k-1)$-sets covering every member by inclusion.

- **Triples.** If the packing number is ten, some maximum packing can be removed so that twenty pairs cover all remaining triples. Only the ten packed triples themselves are removed. The conclusion places no covering requirement on them.
- **Four-sets and higher ranks.** For $k\ge4$ and $\nu\le21$, the full family satisfies $\tau\le(k-1)\nu$ on any number of points. This extends the [bound twenty](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/paper.pdf).
- **Erdős and Sauer.** Section 10 gives a sufficient condition for [Erdős Problem 719](https://www.erdosproblems.com/719). It applies component by component after grouping simplices by their ordered prefixes. This is a partial result on the general problem.

## Update of 25 December 2026

[Explicit hypotheses](formal/TEN-DEPENDENCIES.md) · [Lean statements](formal/TenAudit.lean) · [Proof](formal/TenDependencies.lean) · [Public workflow](https://github.com/Javilop/erdos-719-twenty-one/actions/workflows/dependencies.yml)

The old bridge takes the entire ten-row exclusion as one hypothesis. The new proof derives it from five inputs, including the additional graph table at deletion threshold one. In particular `K1Table` is separate from the earlier deletion bounds. The proof passes from a putative counterexample to a labelled instance satisfying the graph, support, energy and exchange tests. It uses a single ranking in the final exclusion. Theorem 2 requires eight inputs in total in this expanded version.

These are **conditional reductions**. The graph enumerations, the exclusion of surviving instances by the original programs and the translations to and from the solver remain external. The new workflow reruns the graph checks, both Lean audits, the controls and fresh kernel replays. The [full computation](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/50224725333) and the [separate LRAT replay](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/50283238017) have separate records. The sources of the paper, the original bridge, all enumerators and all solver inputs are unchanged.

A [separate verification guide](VERIFICATION-GUIDE-u3qaa6.md) compares the explicit inputs with the paper and the programs. It records a local Lean rebuild, an independent regeneration of the catalogue, an independent search with a separate checker for `FinalSearch`, and direct checks of `CutGraphCheck` and `ShadowTwelve`.

## Reproduction

Use a 64-bit Linux or macOS system with Python 3.10+, a C++20 compiler supporting unsigned 128-bit integers, nauty's `geng` and CaDiCaL 2.1.2 with ASCII LRAT output. The Python scripts use the standard library. The solver bundled with Lean 4.33.1 is suitable.

```sh
python3 -B ci/graphs.py
python3 -B ci/triples.py
python3 -B ci/negative.py
```

Set `GENG` or `CADICAL` to the corresponding executable path if needed. The default is four workers. Set `JOBS=1` for a lower-memory sequential run. Temporary files include a regenerated catalogue and one proof per active SAT worker. Use a disk with several GB free. The local eight-worker check used less than 1 GiB of sampled process memory on Apple silicon.

### Reproducing one ten-row search shard

The Lean reduction uses **Lean 4.33.1** and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` ([toolchain](formal/lean-toolchain), [manifest](formal/lake-manifest.json)). The ten-row exclusion is an external computation. A Lean build alone leaves it as an input.

For the original [eight-way search](.github/workflows/verify.yml) on Ubuntu 24.04, put CaDiCaL 2.1.2 on `PATH` or set `CADICAL` to its executable. From a fresh checkout, use the same compiler, flags and four workers as the workflow.

```bash
export CXX=g++ CXXFLAGS='-O3 -march=native' JOBS=4
python3 -B ci/triples.py --step catalog --work work --out results
python3 -B ci/triples.py --step shard --work work --out results --parts 8 --part 0
```

Part 0 takes the 368,781 zero-based indices divisible by eight. Its search counts are 46 balanced cuts, 364,303 first-round exclusions, 2,948 second-round exclusions and 1,484 residual formulas. Check for `Success 0 out of 8` after verification of the proofs. The reference SHA-256 of `work/pre.txt` is `60eb3ed6ee3e20e65b5a05f1a8bc61d4e477722702e06631fab5ce93b9c971de` ([original ledger](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/50224725333)). A single shard covers only its own indices. To check all eight, repeat the second command with parts 1 through 7 in sequence, keeping the same results directory. Then run `python3 -B ci/triples.py --step merge --work work --out results --parts 8`. Concurrent shards need separate work directories.

A reviewer reported a crash with plain `-O3` and an 8 MiB stack. The [search](src/search.cpp) starts worker threads even with `JOBS=1`. The [table of marks](src/conditions.hpp) contains 2²¹ unsigned integers per worker, 8 MiB when each uses four bytes. The table now uses dynamically allocated storage. The worker still owns a separate zero-initialized array with the same indices and the same clearing rule on counter wraparound. This change removes the large static thread-local array. The workflow does not raise the stack limit. We have not established the cause of the original crash. A crash or interrupted run gives no certificate.

## What is checked

1. [Graph links](src/graphs.cpp) and [shadow cuts](src/cuts.cpp) use unlabelled graph lists from `geng`. A [second routine](src/certificate.hpp) validates the two matchings and their covers against each original graph when the proof calls for a reduction.
2. [Generation](src/catalog.cpp) is followed by an independent [labelled mass calculation](src/mass.cpp). The [expected counts](mass.txt) and SHA-256 of the row list are checked, including all 2,950,247 connected ten-row classes.
3. [Search](src/search.cpp) identifies 332 balanced cuts, excludes 2,914,575 classes in its first round and 23,252 in its second. A time or visit limit cannot close a case. The [common routines](src/conditions.hpp) implement the necessary packing, support and graph tests in Sections 4–7.
4. The remaining 12,088 cases receive a fresh [Boolean formula](src/cnf.cpp) and a proof. [Hints](hints.txt) select an encoding by zero-based row index and support size. Each proof must pass the independent [RUP checker](src/rup.cpp), which checks the hinted unit propagations through the empty clause. The large trace files are discarded after verification. The local run checked 305,216,759 derived clauses. Proof lengths can depend on the solver build.
5. The [workflow](.github/workflows/verify.yml) repeats the catalogue check, partitions the regenerated row list by index modulo eight, records the formulas' hashes and proof lengths, and verifies combined coverage. The [controls](ci/negative.py) include altered proofs, repeated catalogue classes and a truncated input.

The mathematical proof is in the article. Its finite components use C++ and Python with SAT certificates. See the [dependency notes](THIRD-PARTY-NOTICES.md) for the earlier theorems used here.

### Independent replay of the 12,088 SAT proofs

[Dual-check workflow](.github/workflows/lrat.yml) · [Code](ci/double.py) · [Original formula ledgers](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/50224725333)

The separate replay regenerates the catalogue and its labelled masses. It rebuilds the 12,088 residual formulas from the pinned catalogue and the hint indices. For each formula, CaDiCaL emits an ASCII LRAT proof. Both the local RUP verifier and [Yong Kiam Tan's cake_lpr](https://github.com/tanyongkiam/cake_lpr/tree/2f20b1486c7c22d9e78417c6e956004b3f0bf1f2) must accept the same file. The driver requires the explicit `s VERIFIED UNSAT` verdict and tests rejection on damaged derivations and a satisfiable control. It then discards the proof and records the index, profile, variable and clause counts, SHA-256 of the DIMACS file, number of derived clauses and SHA-256 of the proof.

The twelve disjoint index classes are combined by numeric index. The first five fields must agree with the original eight ledgers through the SHA-256 of their sorted lines. The proof sequence may vary. To compute that reference digest from the original `sat-*.txt` files in a directory with no other matches, run `LC_ALL=C sort -n -k1,1 sat-*.txt | cut -d' ' -f1-5 | sha256sum`.

On Linux x86-64 or macOS with Apple silicon, using Python 3, a C/C++20 toolchain and CaDiCaL 2.1.2 on the path, run the following commands for a single shard.

```bash
bash ci/install-cake.sh cake
python3 -B ci/triples.py --step catalog --work work --out out
JOBS=2 python3 -B ci/double.py --work work --out results
python3 -B ci/double.py --merge --out results
```

This checks the refutations of the stated CNFs. The reduction from the combinatorial problem to the formulas, the preprocessor and the Lean hypotheses have the scope described in this repository. The separate replay uses the original index set. The main workflow recomputes which rows need SAT.

## Formal scope

The [public calculation](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/50224725333) regenerated 2,950,247 classes. Its eight ledgers match the local formula hashes at all 12,088 SAT indices. The formalization treats the finite computations as **explicit hypotheses**. It does not import the solver or its verdict into Lean.

- [Theorem 1](formal/TenRemoval.lean) reduces deletion on an arbitrary ground set to the earlier `NineCheck` and the new `TenDeletionCheck` on 21 points. [Descent](formal/Descent.lean) and [alternating paths](formal/DescentTrails.lean) give the support bound without assuming that deleting one triple makes the family coverable.
- The original [Theorem 2](formal/TwentyOne.lean) interface uses [seven hypotheses](formal/Short21.lean). Four come from [the earlier reduction](formal/Twenty.lean). The new three are `TenDeletionCheck`, the order-eight and order-nine graph bounds `GraphEightNine`, and the cut bounds `ShadowTwelve`. Sections 2–9 of the paper explain how the finite results are obtained. The [missing-pair argument](formal/MissingPairs.lean), [link counts](formal/Floors21.lean), [cost bound](formal/Budget21.lean) and design averaging are in Lean.
- [Bridge](formal/Bridge.lean) gives the conclusions `ten_removed`, `cover_twenty_one`, `with_local_twenty_one` and `with_twenty_one`. The latter two have additional hypotheses compared with the full statement of #719. [The comparison script](ci/upstream.py) checks the five hypergraph definitions and the scope of the restricted conclusions against the pinned upstream source.

One useful check at order thirteen is that each link contributes at least 95 to the sum of its size and its covering number. The sum over all points would then be at least 1,235, while two independent upper bounds give at most 924 + 310 = 1,234.

With Lean and Mathlib v4.33.1 the formal checks can be run separately from the numerical ones. From the repository root, in a fresh checkout with `lake` available, run

```sh
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --upstream --axioms ../axioms.txt
python3 -B ../ci/negative-lean.py
lake env leanchecker --fresh -v Audit
```

The [negative controls](ci/negative-lean.py) first compile unchanged copies, then require a proof error at each of 38 edits. They test sensitivity to changes in the statements. Rejection of an edited proof says nothing on its own about the truth of the altered statement.

## Attribution and licensing

Javi Lopez directed the work and used OpenAI Codex extensively in the research, proof development, coding, testing and writing. The paper credits the link reduction of C. Davis and contributors. Code is [MIT](LICENSE). The article and original supporting data are [CC BY 4.0](LICENSE-DATA).
