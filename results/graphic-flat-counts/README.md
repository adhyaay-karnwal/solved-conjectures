# Rota's unimodality conjecture fails for graphs

Partition the vertices of a finite graph into connected blocks, and count these partitions by their number of blocks. Do the counts rise to a maximum and then fall?

**No. For every $`m`$ there is a finite simple bipartite graph for which the counts have at least $`m`$ separate peaks.**

The partitions into $`|V|-k`$ connected blocks are the flats of rank $`k`$ of the graph's cycle matroid. Rota conjectured in 1970 that the numbers $`W_k`$ of rank-$`k`$ flats are unimodal for every matroid. That was disproved in July 2026, with matroids that are not regular. Our examples are cycle matroids of graphs, so the conjecture fails for graphic and for regular matroids too.

A second theorem concerns representable matroids. Given positive reals $`c_1,\dots,c_m`$ and an error $`\varepsilon`$, some simple matroid, representable over any sufficiently large field, has $`m`$ consecutive numbers $`W_{N+1},\dots,W_{N+m}`$ proportional to $`c_1,\dots,c_m`$ up to $`\varepsilon`$.

## What was known

| When | Who | What |
| --- | --- | --- |
| 1970 | Rota (published 1971) | Conjectured that $`(W_k)`$ is unimodal for every matroid |
| 1972 | Mason | Conjectured the stronger log-concavity |
| 1975 | Stonesifer | Proved Mason's strongest inequality for $`k=2`$ and graphic matroids |
| 2020 | [Braden, Huh, Matherne, Proudfoot and Wang](https://arxiv.org/abs/2010.06088) | $`W_k`$ increases up to half the rank, and $`W_k\le W_{r-k}`$ for $`k\le r/2`$ |
| July 2026 | [Larson](https://arxiv.org/abs/2607.02208) | Log-concavity fails, already for theta graphs |
| July 2026 | [Divoux, Lowen and Wang](https://arxiv.org/abs/2607.22515) | **Unimodality fails** for some matroid |
| August 2026 | [Divoux, Larson, Lowen and Wang](https://arxiv.org/abs/2608.07342) | For every $`m`$ some matroid has exactly $`m`$ peaks |
| 29 December 2026 | This entry | At least $`m`$ peaks for cycle matroids of bipartite graphs, and prescribed ratios |

**What is new is the restriction to graphs, not the failure of the general conjecture.** The earlier counterexamples use Whittle's $`q`$-lift. A lift of a matroid with a circuit is never regular, so this method cannot give graphs. It does give binary matroids if the binary lift is repeated. We checked an example with 5695 elements, and we do not claim the binary case as new: see the [remarks](PROOF.md#5-remarks).

## The idea

Take an auxiliary graph $`F`$. Join a new vertex to all of $`V(F)`$, and replace every edge of $`F`$ by $`s`$ paths of length two. Each middle vertex of such a path has three choices: stay alone, or join one of its two neighbours. If the two neighbours are in the same block, two of these choices coincide, which costs a factor $`(2/3)^s`$. So almost all partitions keep the ends of every edge apart, and those correspond to the independent sets of $`F`$.

It remains to find $`F`$ whose independent sets come in $`m`$ equally large groups with well separated sizes. The star $`K_{1,3}`$ and the matching $`2K_2`$ both have nine independent sets, of average size $`13/9`$ and $`12/9`$. We build $`m`$ sides from different mixtures of the two and join the sides along the incidences between points and lines of a finite plane. This forces almost every independent set into a single side, and uses few enough edges that the noise from the middle vertices does not blur the peaks.

## Limits

- The graphs are enormous. Our estimates certify two, three and five peaks with $`p=2^{127}-1`$, where $`p`$ is the order of the plane. We know no small example.
- We do not know whether planar graphs, or graphs of bounded degree, satisfy the conjecture.

## Files

- [Proof](PROOF.md)
- [Lean formalization](FORMALIZATION.md)
- [Sources, search for earlier work and review](REVIEW.md)
- [Exact checks](check.py): `python3 check.py`, Python 3.10 or newer, standard library only, under a second

## Status

**Lean:** ✅ both theorems, stated for Mathlib matroids. **Peer review:** none.
