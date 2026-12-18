# Ten triples after deletion and twenty-one four-sets

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Reproduction code](ci) · [Finite checks](src) · [Public workflow](https://github.com/Javilop/erdos-719-twenty-one/actions/workflows/verify.yml)

For a family of $k$-sets, a packing has no repeated $(k-1)$-set. Write $\nu$ for the maximum packing size and $\tau$ for the smallest number of $(k-1)$-sets covering every member by inclusion.

- **Triples.** If the packing number is ten, some maximum packing can be removed so that twenty pairs cover all remaining triples. Only the ten packed triples themselves are removed. The conclusion places no covering requirement on them.
- **Four-sets and higher ranks.** For $k\ge4$ and $\nu\le21$, the full family satisfies $\tau\le(k-1)\nu$ on any number of points. This extends the [bound twenty](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/paper.pdf).
- **Erdős and Sauer.** Section 10 gives a sufficient condition for [Erdős Problem 719](https://www.erdosproblems.com/719). It applies component by component after grouping simplices by their ordered prefixes. This is a partial result on the general problem.

## Reproduction

Use a 64-bit Linux or macOS system with Python 3.10+, a C++20 compiler supporting unsigned 128-bit integers, nauty's `geng` and CaDiCaL 2.1.2 with ASCII LRAT output. The Python scripts use the standard library. The solver bundled with Lean 4.33.1 is suitable.

```sh
python3 -B ci/graphs.py
python3 -B ci/triples.py
python3 -B ci/negative.py
```

Set `GENG` or `CADICAL` to the corresponding executable path if needed. The default is four workers. Set `JOBS=1` for a lower-memory sequential run. Temporary files include a regenerated catalogue and one proof per active SAT worker. Use a disk with several GB free. The local eight-worker check used less than 1 GiB of sampled process memory on Apple silicon.

## What is checked

1. [Graph links](src/graphs.cpp) and [shadow cuts](src/cuts.cpp) use unlabelled graph lists from `geng`. A [second routine](src/certificate.hpp) validates the two matchings and their covers against each original graph when the proof calls for a reduction.
2. [Generation](src/catalog.cpp) is followed by an independent [labelled mass calculation](src/mass.cpp). The [expected counts](mass.txt) and SHA-256 of the row list are checked, including all 2,950,247 connected ten-row classes.
3. [Search](src/search.cpp) identifies 332 balanced cuts, excludes 2,914,575 classes in its first round and 23,252 in its second. A time or visit limit cannot close a case. The [common routines](src/conditions.hpp) implement the necessary packing, support and graph tests in Sections 4–7.
4. The remaining 12,088 cases receive a fresh [Boolean formula](src/cnf.cpp) and a proof. [Hints](hints.txt) select an encoding by zero-based row index and support size. Each proof must pass the independent [RUP checker](src/rup.cpp), which checks the hinted unit propagations through the empty clause. The large trace files are discarded after verification. The local run checked 305,216,759 derived clauses. Proof lengths can depend on the solver build.
5. The [workflow](.github/workflows/verify.yml) repeats the catalogue check, partitions the regenerated row list by index modulo eight, records the formulas' hashes and proof lengths, and verifies combined coverage. The [controls](ci/negative.py) include altered proofs, repeated catalogue classes and a truncated input.

The mathematical proof is in the article. Its finite components use C++ and Python with SAT certificates. See the [dependency notes](THIRD-PARTY-NOTICES.md) for the earlier theorems used here.

## Attribution and licensing

Javi Lopez directed the work and used OpenAI Codex extensively in the research, proof development, coding, testing and writing. The paper credits the link reduction of C. Davis and contributors. Code is [MIT](LICENSE). The article and original supporting data are [CC BY 4.0](LICENSE-DATA).
