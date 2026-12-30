# Excluding a single ten-row packing

Javi Lopez · 30 December 2026 · [Erdős #719, u3qaa6](https://erdosproblemaday.com/submission/u3qaa6)

This is the specification for an independent implementation of [FinalSearch](formal/TenDependencies.lean#L1019-L1036). It takes **only ten triples** as input. They may be in any order and use any point labels. A verifier can start from an independently enumerated catalogue and choose the order of the tests. Section 6 gives two test cases, one of which catches the use of catalogue indices in place of ranks.

**What must be shown.** Fix the single rank in §1. For each connected packing $J$ from the catalogue, every family $B$ satisfying `Screened B J rank` would satisfy the necessary conditions below. Refuting even a subset of those conditions suffices. Section 2 gives the small Boolean system used directly on the last 12,088 cases. Sections 3–4 explain every extra rule allowed in the tree part of the proof. Section 5 gives a way to implement the entire calculation without reproducing the trees. The numerical exhaustion remains external to Lean.

## 1. Domain and the one rank

This step uses `triples`, `order`, `upper`, `number`, `tenRows`, `selected.maximum`, `selected.spans`, `connected`, `candidates`.

A packing consists of triples with no common pair between distinct triples. Its intersection graph has one vertex per row and adjacency for a shared **point**. Connectivity is ordinary connectivity of this graph, exactly [ConnectedByPoints](formal/TenDependencies.lean#L951-L962). The graph for $J$ is connected because $J$ is a maximum packing. By spanning, $S=\bigcup J=\bigcup B$. Put $n=|S|$. Reject $n<11$ by `order` (332 catalogue classes). The upper bound is 21. Relabel $S$ as $0,\ldots,n-1$. There are no variables on the unused points of `Fin 21`.

Each row is present. For every other triple $t$ in $S$, let $H(t)$ be the set of rows meeting $t$ in two points. This is [Touch](formal/Packing.lean#L10-L11) for distinct triples. If $H(t)$ is empty, $t$ is absent. Otherwise introduce a Boolean $b_t$ for its presence. These are the candidates.

**Rank definition.** For any connected ten-row packing $P$, order its rows by nondecreasing degree in its intersection graph. Among all orders within ties and all bijections of its support to $0,\ldots,|\bigcup P|-1$, take the lexicographically least tuple of ten **integers**, each row $u$ represented by $\sum_{x\in u}2^x$. Call this tuple $c(P)$. Give the 2,950,247 distinct tuples their zero-based positions in increasing order and assign rank zero off this domain. This is one function to `Fin 2950247`. Equal tuples identify isomorphic packings by matching their displayed labels. Every relabelling yields the same set of options in the minimum. Only comparisons at equal support size are needed.

To compute the minimum, start with one block of all points occupying consecutive bit positions starting at the low end. Try each as-yet unused row of the next degree. In each block put its members before the other points. This minimizes its integer without disturbing earlier rows, since the current blocks consist of points with identical earlier incidences. Retain all rows tied for the smallest next integer, split each block into its members and nonmembers in that order, drop empty parts, and recurse on every tie. A larger prefix cannot win. For comparison with the published calculation, the sorting key $\sum_{v\in P}16^{|u\cap v|}$ equals $4096+9+15\deg(u)$ on a packing. Thus it orders rows by the same degree.

## 2. A small Boolean relaxation

### 2.1 Exchange clauses

This step uses [exchanges](formal/TenDependencies.lean#L985-L1017), with the same inequalities as `selected.loss`, `selected.first` and `connected`.

Take any $k$ distinct candidates $N$ with no shared pair among them. Set $R=\bigcup_{t\in N}H(t)$, $a=|R|$, $L=(J\setminus R)\cup N$. Define

$$
 E(P)=\sum_{x\in S}\binom{|\{u\in P:x\in u\}|}{2}
     =\sum_{\{u,v\}\subseteq P}|u\cap v|.
$$

The second expression counts the same incidences. If all $N$ are present, $L$ is a packing of size $10-a+k$. Insert the clause $\bigvee_{t\in N}\neg b_t$ precisely in the following cases.

* $a<k$, since a packing of size above ten is impossible.
* $a=k$ and $L$ is disconnected, or $a=k$ and $E(L)<E(J)+d$, where $d=n-|\bigcup L|$. This is a maximum packing, so the two tests are compulsory.
* $a=k$, $d=0$, $E(L)=E(J)$ and $c(L)<c(J)$ for connected $L$. This is the only rank comparison.

For $a>k$ this test gives no clause. Two alternatives sharing a pair are **not** forbidden merely for that reason. They cannot both belong to the proposed packing $N$, but may both belong to $B$.

Generate widths $k=1,2,3,4$ as needed. While constructing a set of fixed width $k$, skip a prefix already touching more than $k$ rows, since its touched set can only grow. Skip extensions of a forbidden set, since its clause already suffices. A forbidden singleton is absent in all later counts. Omitting whole widths, or omitting the rank test, weakens the test and cannot create a false refutation.

### 2.2 Pair and link counts

The counts use [links](formal/TenDependencies.lean#L548-L565) (`five`, `three`, `clique`, `edges`, `large`, [k1](formal/TenDependencies.lean#L23-L30), `short`, `degreeExtra`) and [graph](formal/TenDependencies.lean#L619-L626) (`small`, `large`).

For a pair $xy$, let $d_{xy}=\sum_{z\ne x,y}b_{xyz}$, with the constants for rows and absent triples from §1. Write $p_{xy}=[d_{xy}>0]$, $Q=\{xy:p_{xy}=1\}$, $q_x=\sum_{y\ne x}p_{xy}$ and $m_x=\sum_{t\ni x} b_t$. The link $G_x$ has edges $yz$ with $b_{xyz}=1$ and only their endpoints as vertices. Thus $q_x,m_x$ are its order and size, and $d_{xy}$ is the degree of $y$ when $p_{xy}=1$.

1. Require $d_{xy}=0$ or $d_{xy}\ge3$ by `three`. Require $|Q|\ge h$, where $h=51$ for $n\le12$ and $h=48$ otherwise.
2. Require $q_x\ge5$ and $m_x\ge f(q_x)$ at every point, using the following table.

| $q$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13–20 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $f(q)$ | 10 | 15 | 18 | 24 | 19 | 20 | 23 | 24 | $\lceil3q/2\rceil$ |

The first two entries follow from completeness, the next five from `k1`, then `edges` and `large`. The rank-free tree pass may use 22 at order eleven by `edges`. The table is not monotone. Test each possible order individually.

3. When $q_x\le6$, two distinct neighbours $y,z$ force $xyz$ by `clique`. Every neighbour then has degree at least four. For $7\le q_x\le10$ a neighbour of degree three forces $m_x\ge2q_x+3$ by `degreeExtra`.

These are all mathematical constraints needed by the direct formulas. For a Boolean encoding one can impose $b_{xyz}\Rightarrow p_{xy}$ for all completions and $p_{xy}\Rightarrow d_{xy}\ge3$. Consequently, deleting any two possible completions still leaves one whenever the pair is used. A unary sum counter merges two lists of thresholds by imposing $A_i\land B_j\Rightarrow R_{i+j}$ and $R_{i+j+1}\Rightarrow A_{i+1}\lor B_{j+1}$ for every pair of indices from zero through their lengths. Index zero is true, indices beyond the length are false. Taking each threshold to mean that the real count reaches the index satisfies both implications. Thus any genuine family extends to the auxiliary variables.

## 3. Propagation in a tree

Maintain a required family $F$ and a possible family $A$ with $J\subseteq F\subseteq B\subseteq A$. Initially $F=J$ and $A$ consists of the rows and all candidates except forbidden singletons. A pair is required if it occurs in $F$ or was required by a branch. A pair is possible if it occurs in $A$. Absence of a pair deletes all its completions. Recompute the following implications until stable. Requiring an impossible item or deleting a required one closes the node. Updates computed from the same old bounds remain valid together because each holds for every extension.

**Completions and conflicts.** Under §2, fewer than three possible completions delete the pair. Exactly three completions of a required pair force them all. An exchange clause with all but one member required deletes the last member, and an entirely required forbidden set closes the node. The tree passes use widths up to one, two or three. It is safe to generate higher-width clauses only on candidates surviving the earlier propagation.

**Two link tests.** Apply these separately to the full and residual links, using respectively `links.full` and `links.residual`. In the residual version remove all rows from both $F$ and $A$ first. For either actual graph $G$, [NoLinkReduction 1](formal/Near.lean#L27-L28) says that for each nonempty matching $M$ in $G$, the edges meeting its endpoints, with $M$ itself removed, need more than $|M|$ vertices to cover them. This is because [Packed](formal/Packing.lean#L51-L54) on pairs means a matching and a cover by singletons is a vertex cover.

For a possible edge $jk$ of the link at $x$, take the union $W$ of the possible neighbours of $j,k$, excluding $j,k$.

* If $|W|\le1$, delete $jk$ (the triple $xjk$). Otherwise the matching $\{jk\}$ would have all its other incident edges covered by $W$.
* If $W=\{c,d\}$, forbid the simultaneous edges $jk$ and $cd$. Those two disjoint edges form a matching. Every other edge at $j$ or $k$ ends at $c$ or $d$, and every edge at $c$ or $d$ already meets that cover. Thus two vertices would suffice. If one edge is required, delete the other. The rule only uses the current node's upper graph.

**Feasible orders.** At point $x$ let the possible link have $v$ vertices and $g$ edges, with $w$ required vertices. Try each $q$ from $\max(5,w)$ through $v$. Initially $g$ is an upper bound on the actual edge count. For a sharper bound, set $s=v-q$ and let $d_1,\ldots,d_s$ be the smallest degrees among optional vertices in the possible graph. Use

$$
 U(q)=g-\max\left(0,\sum_{i=1}^{s}d_i-\binom{s}{2}\right).
$$

Indeed $s$ optional vertices must be discarded. Their degree sum counts each lost edge at most once except for at most $\binom{s}{2}$ internal edges counted twice. The basic pass can simply use $U(q)=g$.

1. Discard $q$ if $U(q)<f(q)$. A required vertex with at most three possible neighbours must have exactly three by `three`. When such a vertex exists, also discard $q$ unless $q>10$ or both $7\le q\le10$ and $U(q)\ge2q+3$. This uses §2.2(3). If **no** surviving order can allow degree three, remove every optional vertex of possible degree at most three.
2. An empty list closes the node. Write $q^-,q^+$ for the least and greatest remaining orders. If $q^-=v$ and $g=f(v)$ every possible edge is forced, since the order is fixed and one missing edge would break its floor.
3. If $q^+\le6$, the actual graph must be complete. A vertex of possible degree below $q^{-}-1$ cannot occur. If $v=q^-$ or all $v$ vertices are required, require every edge of that clique, rejecting any missing edge.

Removing a link vertex $y$ at $x$ deletes all completions of $xy$. The weaker pass may ignore the tests for degree three. None of these deductions assumes that a feasible order is realized.

**Shadow and cuts.** Let $Q^+$ be all possible pairs and $Q_0=|Q^+|$. By `graph.small`, `graph.large` and $\sum q_x=2|Q|$, reject if $Q_0<h$ or $\sum q_x^+<2h$. By `graph.balanced` we also need

$$
 Q_0\lfloor(n-1)/2\rfloor\ \ge\ 21(n-[n\text{ is even}]).
$$

By `graph.cuts`, reject if a bipartition leaves at most twenty pairs of $Q^+$ internal to the sides. The actual shadow is a subset. For $n\le12$ one can test every cut, fixing one vertex on the first side by symmetry. Starting with all vertices on one side, a flip adds the number of neighbours on the opposite side and subtracts those on the old side. Skipping cut tests at larger orders is safe.

**Conflict cliques.** Form a graph on the possible non-rows with the width-two exchange bans as edges. Partition these vertices into cliques by any method, e.g. repeatedly start with the least remaining mask and append the least remaining common neighbour until none exists. At most one candidate per clique can be present. Hence $H=10+\#\{\text{cliques}\}$ bounds $|B|$ from above. Repeat on the candidates through each $x$ and add the number of rows through $x$ to get an upper bound $H_x$ on $m_x$. Isolated vertices give singleton cliques.

At most $Q_0-h$ possible pairs can be absent, so at $x$ one needs $q\ge v-(Q_0-h)$. Retain orders meeting this, the basic lower bound $\max(5,w)$, the upper bound $v$, and $f(q)\le\min(g,H_x)$. Rejection for an empty list or a sum of maxima below $2h$ works as before. Let $l_x$ be the minimum **value of** $f$ over this list. Reject if any applicable inequality fails.

$$
 3H\ge\sum_x l_x,\qquad H\ge h,\qquad
 3H\ge4h\quad(n\le13\text{ for the last inequality}).
$$

The first follows from $3|B|=\sum m_x$, the second from `graph.sum` and the last from `graph.short`. The list can be recomputed from scratch even if it is looser than before.

## 4. Branches and terminal certificates

* Split on membership of one optional triple, or on presence of a pair in the shadow. For a positive branch require that item. For a negative branch remove the triple or all completions of the pair. Both children must close. A one-sided probe is valid only when failure of one child is proved and the other child is then handled.
* A list of at most twenty pairs hitting every triple of $A\setminus J$ closes the node by `uncovered`, since it covers $B\setminus J$. No cover of the rows is required. If a cover misses just one possible non-row, that triple is forced. A cover with more misses forces at least one of them.
* Eleven pairwise pair-disjoint triples of $F$ contradict `number`. An explicit list suffices. For $n\le10$, a balanced partition has at most twenty internal pairs covering every triple, an alternative to `order`.
* A contradiction produced by §3 covers all descendants. A timeout, an unchecked branch or a failed attempt to find a cover or packing proves nothing. Branch order, caching, greedy searches and the order in which the checks run only affect speed.

Induct on the tree. Each implication preserves every genuine extension. Each split includes the branch of that extension and each accepted leaf rules it out. Therefore a fully closed tree excludes the given class.

## 5. One implementation without proof trees

There is a single sufficient specification for **every** class. This is a way to reimplement the computation starting from a different catalogue. The published exhaustive runs used the split described below.

Build §2 with exchanges through width four. Add the shadow inequalities from §3, using **actual** $Q$ and $|B|$ in place of upper bounds. The two sums of link counts are identities. Add the following finite constraints, either at once or when a proposed Boolean solution violates one.

1. For each cut, at least 21 internal pairs are present. For each set $C$ of at most twenty pairs, some present non-row avoids all pairs in $C$. A cover can be sought by choosing an uncovered present non-row and branching on its three pairs, to depth twenty.
2. For every set of eleven pair-disjoint triples, at least one is absent. One can find a violation by enumerating packings of present triples, adding only triples disjoint in pairs from the prefix.
3. In each full or residual link, take a matching $M$ of size one or two and a set $W$ of at most $|M|$ vertices. Require that some edge of $M$ is absent **or** some edge outside $M$ incident to a matching endpoint avoids $W$ and is present. This is exactly the part of `NoLinkReduction 1` needed in §3. Residual row edges are constant false. For separation it suffices to try matchings of present edges and search for covers of the other incident edges by branching on their endpoints.

A violation adds the indicated clause or cardinality constraint, valid for every genuine family, **not** a ban on the packing class. In particular a proposed cover $C$ produces a disjunction over **all** candidate non-rows missed by $C$, including those false in the proposal. Each such addition excludes the current assignment. The finite loop can be expressed as follows.

```text
for each representative J:
    reject directly if n < 11
    otherwise start with the counts and exchanges in §2
    repeat:
        if checked UNSAT, record this class as excluded and stop its loop
        if interrupted, record this class as unresolved and stop its loop
        inspect the proposed family for a violation of the remaining tests
        if none is found, keep the family for inspection and stop its loop
        add a violated necessary constraint
require every class excluded
```

**Why these tests suffice for this replay.** For any model satisfying that entire system, the inductions in Sections 3 and 4 still apply. The model obeys every condition used by the trees, including all their cover, matching and packing tests. It would survive along a branch of a closed tree. For a class handled directly, its assignment would extend to a model of the weaker refuted formula in §2. Hence the two existing computations together rule out models of this single system, subject to the catalogue and certificate checks. There is no need to test the unused `stable`, `support` or `almost` fields, or to deduce all of `Screened` from the relaxation.

**Practical order.** First try the inexpensive tests in §3, with exchanges through width two and without rank comparisons. Prune at a fixed point and try short branches. Enable the fixed rank and wider exchanges on survivors. Defer the cover and matching clauses until needed. A residual class can go directly to a solver at any time using §2 alone. If that relaxation has a model, return to the remaining tests.

**Checks on coverage.** The [tree run](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/52305611729) closed 2,913,226 classes without rank comparisons. Of the 37,021 left, 24,937 lay outside the direct list. The next two passes closed 24,923 and 14 of those. Four classes from the direct list already had trees. The [direct run](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/52319638406) covered all 12,088 listed classes, 12,069 through width three and 19 through width four. The disjoint total is

$$
 (2{,}913{,}226+24{,}923+14-4)+12{,}088=2{,}950{,}247.
$$

These counts describe the published runs. Independent implementations may partition the work differently. To combine results from different enumerations match canonical tuples, never local line numbers or just support totals. The unranked passes use a subset of the constraints for the same fixed rank. The [old guide](VERIFICATION-GUIDE-u3qaa6.md) describes an earlier calculation with different pass conventions. This note uses the single rank from §1 on **all** supports.

## 6. Two diagnostics for independent implementations

Point $i$ has bit $2^i$. Both packings have $n=11$, energy 27, and the tuples below are already their canonical codes. The labels on the left are zero-based line numbers from the published catalogue.

```text
23128    7 25 42 76 400 672 832 1216 1312 1552
35593    7 25 42 76 400 672 832 1216 1312 1537
```

* At 23128, mask 385 touches just 400. Replacing it leaves a connected packing of the same support and energy. Its canonical tuple is the one displayed for 35593. Since $1537<1552$, forbid 385. A comparison of the line numbers would reverse this decision.
* In the same packing, masks 22 and 37 have no common pair and together touch only row 7. Taking both would produce eleven rows. By contrast, a shared pair between alternatives is a reason to skip that proposed exchange.
* Count **all** candidates before exclusions. Enumerate unordered exchanges by increasing width. Omit those containing a forbidden singleton or forbidden pair, but do **not** skip width-four sets containing forbidden triples for this diagnostic. Use the fixed rank and no other pruning. Each forbidden set contributes one clause regardless of the number of reasons.

| Line | Candidates | Width 1 | Width 2 | Width 3 | Width 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 23128 | 151 | 6 | 159 | 1,029 | not used |
| 35593 | 147 | 4 | 115 | 935 | 42,997 |

Run `python3 -IBS diagnostics/exchanges.py` with Python 3.10 or later for a [standalone calculation](diagnostics/exchanges.py) of these counts. It needs no catalogue, solver or search code. They concern only the exchange clauses. The full published encodings have respectively 4,901 variables and 39,661 clauses, and 4,835 variables and 81,797 clauses. A different counter encoding will change the latter counts.

## 7. Separate input through nine

The [NineCheck definition](formal/Nine.lean#L11-L12) asks that each triple family on `Fin 19` with packing number at most nine has a packing $M$ and a pair cover of the entire family of size at most $2|M|$. This is a different input from `FinalSearch`. It is the conclusion of [ShortChain.ordinary](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/short/ShortChain.lean#L54-L79) in the [xhqdnr calculation](https://erdosproblemaday.com/submission/xhqdnr), conditional there on `BaseCases`, `RemainingEight`, `LowNine` and `HighNine`. The [48 local Lean files](diagnostics/nine.sha256) in the transitive source dependencies of `Nine.lean`, including that file, agree byte for byte between [this repository at ba9010c](https://github.com/Javilop/erdos-719-twenty-one/tree/ba9010c81c4ec8381dcfca5b0a0073199c76cc64/formal) and [link-covers at e22bfdf](https://github.com/Javilop/erdos-719-link-covers/tree/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/formal). The toolchain and Lake manifest also agree. Run `sha256sum -c /path/to/nine.sha256` inside each `formal` directory. The comparison identifies the same mathematical input. It does not by itself establish the four finite premises of `ordinary`.

### Reusing the same solver for the ordinary nine-row input

Here is a separate, exact separation test that can use the same incidence-graph catalogue generator and the same two searches for covers and packings as §5. It is an alternative specification for independent checking. The ten-row runs quoted above do not test it.

Let $B$ be an inclusion-minimal counterexample with packing number $p\le9$. Every proper subfamily is paid. [Spanning](formal/Support.lean#L67) gives a maximum packing on the whole support. Every maximum packing is connected. Indeed every triple meets some row in at least a pair and all the rows it meets in pairs are in a single component, since two pairs of a triple intersect. Assign each triple to that component. A packing from **one** assigned subfamily can be combined with all the original rows of the other components, since none of its triples meets those rows in a pair. Thus each subfamily has packing number equal to its component’s row count. If there are several components, minimality supplies covers whose union costs at most $2p$, a contradiction. This argument makes no assertion about combining arbitrary packings from two subfamilies.

Thus $n\le2p+1$ by adjoining the rows in connected order. For $p\le2$ a partition into parts of sizes at most $p,p+1$ has at most $p^2\le2p$ internal pairs covering all triples. For the other cases use the following ranges from [ShortChain](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/short/ShortChain.lean#L9-L20).

| Input | Rows | Points | Connected classes in the earlier runs |
| --- | --- | --- | ---: |
| BaseCases | 3–7 | at most $2p+1$ | 1,772 |
| BaseCases | 8 | at most 10 | 385 |
| RemainingEight | 8 | 11–17 | 14,458 |
| LowNine | 9 | at most 12 | 27,579 |
| HighNine | 9 | 13–19 | 160,428 |

**Exact core.** Generate each connected $p$-row packing $J$ and use the domain in §1. Require the rows. Forbid each packing of $p+1$ present triples. For each set of at most $2p$ pairs require at least one missed present triple in **all of $B$, including the rows**. A satisfying assignment already gives a counterexample, because its packing number is exactly $p$ and its cover number exceeds $2p$. Conversely the minimal failure above yields such an assignment in one of these classes. The two large sets of clauses can both be generated on demand as in §5. In particular a candidate 18-pair cover at nine rows must cover the nine rows too. A solution of only an initial subset is inconclusive.

**Safe accelerations for a minimal failure.** The following changes matter when reusing the ten-row engine.

1. Among spanning maximum packings minimize $(E(J),c(J))$ lexicographically, now with $p$ rows. Use the same exchange size and disconnection tests as in §2.1. Compare priorities **only for spanning replacements**. A connected replacement losing points imposes **no** energy test here.
2. Apply the matching clause of §5 to **full links only**, allowing any matching size $t>0$. Indeed a reduction would pay for the $t$ matching edges and the pairs joining the link centre to at most $t$ covering vertices. These pairs meet every triple touching one of the $t$ lifted triples in a pair. A packing of the remaining subfamily extends by all $t$ triples. By minimality the remaining subfamily costs at most $2(p-t)$, giving a contradiction.
3. The full links therefore have minimum degree at least **two**. An edge at a leaf with its other endpoint as cover gives a reduction. A nonempty link must have at least five vertices. On three points minimum degree two gives a triangle, reduced by one edge and its opposite vertex. On four points such a graph contains a perfect matching, and the other edges fit in a four-cycle covered by two vertices. Thus a used pair needs two completions, and the weak link floor $m_x\ge q_x$ always holds. Stronger floors, if used, can be obtained directly by enumerating graphs of minimum degree two and testing the matching clause on each graph.
4. An internal-pair cut on the full shadow covers every triple, so the cut threshold is $2p+1$. The same threshold works in the balanced expectation test. Drop the ten-row constants 48 and 51, the residual link tests and all ten-row edge and degree tables.

Only the exact core and the structural reduction to these supports are needed for logical completeness. The optional accelerations preserve a selected minimal counterexample if one exists. Their purpose is to reduce the number of solver calls.

OpenAI Codex (Astra) prepared the specification and diagnostic for Javi Lopez. The tree implementation and the direct formulas retain their original credits in the repository.
