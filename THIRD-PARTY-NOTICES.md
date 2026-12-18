# Dependencies and attribution

The [paper](paper.pdf) draws on Aharoni and Zerbib, Erdős, the [link argument of C. Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md), and the earlier articles below.

- [Pair covers of triples and triple covers of four-sets](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/paper.pdf) supplies the expansion argument and small component test.
- [Packing eight triples and sixteen four-sets](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/eight.pdf) supplies the price bound.
- [Packing nine triples and nineteen four-sets](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.pdf) supplies the ordinary triple inequality through nine, small graph facts, the cut bound on eleven and twelve points and the packing designs.
- [The Erdős–Sauer bound through fourteen vertices in rank three](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/paper.pdf) supplies the covering bound through twenty, the deletion test for graph links and the earlier graph and density bounds.

The search, graph witness and trace checkers adapt MIT-licensed code from those earlier repositories by Javi Lopez. Code in this project is distributed under [MIT](LICENSE).

The verification scripts call [nauty geng](https://pallini.di.uniroma1.it/) and [CaDiCaL](https://github.com/arminbiere/cadical). GitHub Actions extracts the solver binary from the pinned [Lean 4.33.1 release](https://github.com/leanprover/lean4/releases/tag/v4.33.1). The external tools retain their own licences. No solver or graph generator is bundled in this repository.

The Lean source is adapted from [the previous project](https://github.com/Javilop/erdos-719-fourteen-vertices/tree/b7072efdcd9248149d115a23e9cab6c6e18857bc/formal). The original parts are MIT-licensed. The five definitions in [Statement.lean](formal/Statement.lean) come from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) under the [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The proof imports, namespacing and surrounding declarations were adapted to this project. The upstream definitions themselves are compared verbatim. Lean, Mathlib and their dependencies retain their respective licenses.
