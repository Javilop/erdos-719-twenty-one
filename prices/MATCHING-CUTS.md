# Two shadow bounds by grouping missing pairs

Javi Lopez · 29 December 2026 · supplement for Erdős #719

This is a proof of the graph statements [CutGraphCheck](../formal/FiniteGraph.lean) and [ShadowTwelve](../formal/Short21.lean) used in [u3qaa6](https://erdosproblemaday.com/submission/u3qaa6). The first is also used in [xhqdnr](https://erdosproblemaday.com/submission/xhqdnr). The argument replaces three graph enumerations for these bounds. It does not establish any link table or triple-family search.

## The cut lemma

Let $H$ have 12 vertices and maximum degree at most six. Write $Q=K_{12}\setminus H$. There is a cut of $Q$ as follows.

| Edges $m$ of $H$ | Crossing edges of $Q$, at least | Internal edges of $Q$, at most | $c$ |
| --- | --- | --- | --- |
| 16 | 30 | 20 | 6 |
| 13 | 31 | 22 | 5 |
| 11 | 31 | 24 | 5 |

For a side $A$, let $b(A)$ count the edges of $H$ across the cut. The target is precisely

$$
 b(A)+(6-|A|)^2\le c ,
$$

since there are $36-(6-|A|)^2$ possible crossing pairs. In particular, sides of size five can be useful.

**Grouping.** Split the vertices into six pairs containing at least $r$ edges of $H$ within pairs. Choose three whole pairs uniformly for one side. Each edge between different pairs crosses with probability $3/5$. Hence the expected number of internal edges of $H$ is at least $(2m+3r)/5$. For $m=16,13,11$ take $r=5,4,2$ respectively. The three means are at least $47/5,38/5,28/5$. Rounding up gives at least $10,8,6$ internal missing edges in some balanced cut, as needed.

Alternatively split the vertices into four triples containing at least six edges of $H$ within triples. Choosing two triples uniformly gives at least $(m+12)/3$ internal missing edges in expectation. This suffices for $m=16,13$.

Fix a maximum matching $M$ in $H$. Its unmatched vertices are independent. If $|M|\ge r$, extend $r$ of its edges to a partition into pairs and apply grouping. This disposes of $m=11$ because a family of pairwise intersecting edges is a star or is contained in a triangle, giving at most six edges here. Below, $m=16$ or $13$.

**Small support.** If the edges use at most eight vertices, pad the support to eight and choose six of these eight uniformly for one side. Each missing edge is internal with probability $(15+1)/28=4/7$. The means $64/7$ and $52/7$ suffice after rounding.

For $m=16$ even nine active vertices suffice. With exactly nine, there are two active vertices with at most five edges to the other seven. Indeed if the minimum positive degree is at most two, another degree is at most three by the degree sum 32. Otherwise some vertex has degree three, and it has a neighbour of degree at most four since at most two of the nine have degree at least five. This adjacent pair sends at most $3+4-2=5$ edges out. Put the pair with the three isolates for a side of size five.

**Attachments.** Say an unmatched vertex touches a matching edge if it is adjacent in $H$ to one of its ends. If two or more unmatched vertices touch the same matching edge, all their attachments there go to just one end. Otherwise two disjoint attachments replace one matched edge.

If $|M|=4$, necessarily $m=16$. If two distinct unmatched vertices can be assigned to different matching edges they touch, give these edges those vertices and distribute the remaining two vertices to the remaining edges. The four triples now contain at least six missing edges. Otherwise either at most one unmatched vertex is active (small support) or all attachments go to a single matching edge, hence to a single end $x$. Indeed, given two disjoint edges of the touch graph we are in the first case, and a bipartite graph with pairwise intersecting edges is a star. Put the four unmatched vertices and $x$ on one side. At least two of the at most six edges at $x$ stay inside and there is no other source of crossing edges of $H$ on this side.

It remains that $|M|\le3$. Choose any six unmatched vertices $W$. Consider the bipartite graph of touches between $W$ and $M$. A matching of three here gives three triples each containing two missing edges, with the remaining three vertices forming the last triple. Otherwise, by König's bipartite matching theorem, all touches are covered by at most two vertices of this bipartite graph.

* If at most two members of $W$ are active, use small support.
* If all but at most one member of $W$ touch only a single fixed matching edge, take five such vertices. We may assume at least two of these five are active. They attach only to a single end $x$ of that edge. Put the five with $x$ to get $b(A)\le6-2=4$.
* Otherwise the cover consists of two matching edges, each touched by at least two members of $W$. Thus the entire neighbourhood of $W$ consists of just two vertices $x,y$.

In the last case let $R,T\subset W$ be their respective neighbour sets in $W$, ordered so that $|R|\ge|T|$. Both have size at most five since $x,y$ have matching partners outside $W$. Choose $w\in W\setminus R$, preferring one in $T$ if possible. With $A=(W\setminus\{w\})\cup\{x\}$,

$$
 b(A)=d_H(x)-|R|+|T|-\mathbf{1}_{w\in T}\le 6.
$$

This finishes $m=16$. For $m=13$ we only need address equality, which forces $R=T$. If their common size is at most three, take five members of $W$ omitting one in $R$. At most four edges cross. Otherwise put $x,y$ and four common neighbours on one side. Each of $x,y$ sends at most two edges out, and the four neighbours send none. This proves the cut lemma. ∎

## Returning to the two Lean statements

Write $Q$ now for the graph in either hypothesis and $e$ for its size. A two-uniform family gives a simple graph on its support. In this interpretation the link size is degree, and both sides contribute to the internal count.

For twelve active vertices the minimum degree is at least five. If $e\le50,53,55$ respectively, select $16,13,11$ missing pairs respectively for $H$. Its maximum degree is at most six and $Q$ is contained in $K_{12}\setminus H$. The internal upper bounds $20,22,24$ contradict the respective hypotheses of at least $21,23,25$ internal edges on every cut. This proves the twelve-point edge bounds, including all of `ShadowTwelve`.

On eleven active vertices, any five missing pairs can all be made internal to a $5+6$ partition. Their connected components have total order minus number of components at most five. Merge components if needed until this difference is five. The nonsingleton sizes are then $6$, $5+2$, $4+3$, $4+2+2$, $3+3+2$, $3+2+2+2$ or five twos. Each fits, filling with singletons. This gives at most $25-5=20$ internal edges. Thus $e\ge51$ and every degree is at least $10-4=6$.

Finally let $k$ count the vertices of degree eleven. The last inequality in `CutGraphCheck` is $4e-2k\ge194$. For eleven vertices $k=0$. On twelve vertices, $e\ge55$ suffices since $k\le12$. For $52\le e\le54$ there are at least twelve missing pairs, on at least six vertices, so $k\le6$. For $e=51$ the fifteen missing pairs use at least seven vertices, since otherwise one side of size six contains all of them and at most fifteen present edges are internal. Thus $k\le5$. This proves the remaining assertion. ∎

The eleven-point and degree arguments are recalled from §§7 and 9 of the [nine-row paper](https://github.com/Javilop/erdos-719-link-covers/blob/e22bfdf6d8352aeb4a5b2ead9e3592de1578905b/nine.tex). Javi Lopez directed the project. OpenAI Codex (Astra) developed and wrote the grouping argument and the test. This is a written proof. The two propositions are still parameters of the original Lean development.
