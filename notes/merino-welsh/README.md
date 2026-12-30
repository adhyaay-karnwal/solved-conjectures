# Notes on an unsuccessful attempt at the Merino–Welsh conjecture

**The conjecture is still open. Nothing here settles it.** These notes record what was tried on 29 December 2026 under [claim 5](https://github.com/adhyaay-karnwal/solved-conjectures/issues/5), what was found and what stopped the attempt.

**Target.** For every loopless bridgeless multigraph $`G`$, $`T_G(2,0)\,T_G(0,2)\ge T_G(1,1)^2`$ (Conde and Merino, 2009). It implies the conjecture of Merino and Welsh (1999). Write $`\rho(G)`$ for the ratio of the two sides, so the claim is $`\rho\ge1`$.

**What was known.** The inequality is false for matroids ([arXiv:2311.01932](https://arxiv.org/abs/2311.01932)). Two recent preprints claim proofs for graphs of minimum degree at least three ([arXiv:2612.32558](https://arxiv.org/abs/2612.32558)) and for simple graphs ([arXiv:2612.39953](https://arxiv.org/abs/2612.39953)). We did not check them. If they are right, what remains is the case of graphs that have both parallel edges and vertices of degree two.

## Proved

[WEIGHTED.md](WEIGHTED.md): the 1999 conjecture is equivalent to $`T_G(2,0)^\theta\,T_G(0,2)^{1-\theta}\ge T_G(1,1)`$ for one fixed $`\theta`$, and $`\theta`$ must lie in $`(0.4838,0.5211)`$. The 2009 conjecture is the case $`\theta=1/2`$. `check.py` checks the constants.

## Computed, not proved

Everything in this section comes from floating-point optimization. It is evidence and may guide a proof. It is not one.

By Noble and Royle ([arXiv:1303.6416](https://arxiv.org/abs/1303.6416)) and later work, in a minimal counterexample every edge lies in a parallel or series class of size two. Edges in series may be moved next to each other without changing the Tutte polynomial. So one may contract the graph to a core whose edges are gadgets: `d` (two parallel edges), `s` (two edges in series), `q` (two `d` in series), `p` (two `s` in parallel). A piece with $`k`$ terminals is called *reducible* if, for every exterior, a weighted Cauchy–Schwarz combination of other pieces with at most as many edges excludes it. For a fixed electrical response of the exterior this is a second-order cone problem. Below, "reducible" always means that the optimizer found no exterior against it.

1. **Gadgets.** Among all series and parallel combinations of two of them, only `d`, `s`, `q`, `p` survive. The probability that a uniform spanning tree of the whole graph connects the two ends *inside* the gadget must lie in about [.635, .772], [.228, .365], [.490, .547] and [.453, .510] respectively.
2. **Cubic vertices.** Of the 20 types only `ddd`, `dds`, `ddq`, `dqq` survive.
3. **Vertices of degree four.** Of the 35 types only `ddds`, `ddss`, `dssq` survive. Degree five was not settled.
4. **Adjacent vertices.** These are reducible: `dds` and `dds` joined by `d` or by `s`; `dqq` joined to any surviving cubic type by `d`; any two surviving cubic types joined by `q`; `dssq` joined to a cubic vertex by `d` (`dds`, `ddq`, `dqq`), by `s` (`dds`) or by `q` (`ddq`, `dqq`); `ddds` joined to `dds` by `s` or to `dqq` by `d`.
5. **Large girth.** Take cores of large girth and replace each edge by a series-parallel graph with at most six edges. The smallest value found of $`\log\rho`$ per edge of the resulting graph is 0.00228. It occurs for cubic cores where a perfect matching becomes `q` and all other edges become `d`. The two preprints do not cover this family, so a proof has very little room.
6. **Lifts.** Let $`\rho_{\rm tree}(G)`$ be a Bethe estimate of $`\lim_k\rho(G_k)^{1/k}`$, where $`G_k`$ are $`k`$-sheeted lifts of the core of $`G`$ whose girth tends to infinity, with the same gadgets on the lifted edges. In 51,832 random cores built from surviving vertex types, $`\rho(G)\ge\rho_{\rm tree}(G)`$ held every time, and $`\log\rho_{\rm tree}`$ was at least 0.0087 per core vertex. A proof of $`\rho\ge\rho_{\rm tree}\ge1`$ for all cores that a complete reduction leaves over would prove the conjecture. The inequality $`\rho\ge\rho_{\rm tree}`$ is false for general graphs, for example for three `s` gadgets between two vertices.

The survivor lists assume that the terminals of a piece are pairwise nonadjacent and that the exterior has no bridge. Those extra cases were not analysed, so the lists are not a complete reduction even numerically.

## What stopped the proof

- **Discharging.** The tree probabilities over the core sum to $`|V|-1`$, so it would suffice to give every vertex a share of at least 1. With equal splitting, `ddd` always has at least 1.026, but `dds` can have as little as 0.859, `dqq` 0.879, `dssq` 0.924, `ddq` 0.946 and `ddss` 0.984.
  - *Cubic cores.* Here item 4 is enough. An `s` edge would join two `dds`, a `q` edge would join two of `ddq`, `dqq`, and both are reducible. Only `ddd` is left, and its share exceeds 1. So, up to the unanalysed cases above, the numerics exclude counterexamples with a cubic core.
  - *Vertices of degree four.* This is where the method stops. We tried transfers along edges that depend linearly on the edge probability, with constraints on single vertices and all pairs of item 4 excluded. No such scheme gives every vertex more than 0.93. One obstruction is a core made of `dssq` vertices only, another is a mixture of `dds` and `ddss`. Larger pieces containing two vertices of degree four were not analysed. Vertices of degree five and more are open as well.
- **Certification.** The reducible pairs would have to be certified over families of exteriors with 6 to 15 parameters that are not convex. The second method stops as soon as the optimal value passes about 1.001, so we know that a margin of about $`10^{-3}`$ was reached numerically, but not how large the true margins are. We do not know how to turn these computations into a rigorous proof of reasonable size. The preprints on partial cases average over the symmetry of a vertex whose edges are all alike. Most of our mixed pieces have less symmetry.
- **Lifts.** The direct inequality $`\rho(G')\le\rho(G)^2`$ for 2-lifts $`G'`$ is false. The 6-cycle is a 2-lift of the triangle, and $`\rho(C_6)=31/9>16/9=\rho(C_3)^2`$. We found no proof of the limiting version in item 6.

## Errors we made on the way

Three versions of the optimizer reported far too many pieces as reducible: a sign error for identified terminals, a search that ran off to infinite conductances, and a penalty too small for thin feasible regions. Each was caught by comparing with an independent computation. The referee found two more errors: the large-girth formula counted all local orientations as acyclic, which is too many when the core has vertices of degree four or more, and the optimizers searched windows slightly narrower than those in item 1. We corrected both and ran items 1–6 again. The lists and the minimum in item 5 did not change.

The 30 vertices, pairs and triples compared with a second method (direct descent on the optimal value) agreed. Both methods share the same cone model and windows. In the final run the first method ran out of time on `dqq`–`dqq` joined by `d` and on `dssq` joined by `d` to `ddq` or `dqq`; the second method found these reducible, and the first had found the last two reducible in an earlier run with the narrower windows. In 112,036 random gluings the floating-point contractions, after rounding, equalled the exact counts by deletion–contraction.

## Review

The referee was an AI agent of a different model family (OpenAI GPT) from the author (Anthropic Claude). It was given the notes and asked to break them. No human has reviewed this.

- **Theorem and corollary:** found sound. It corrected the attribution of the spanning-tree limit (Lyons, not McKay), asked for the existence reference, and supplied the sharper bound 0.4846.
- **Numerical parts:** it found the two errors described above and several overstatements. All are corrected here. The corrected numerical runs were not reviewed again.
- **Earlier work:** neither the author nor the referee found the equivalence in WEIGHTED.md in the literature. The closest statement is in Beke, Csáji, Csikvári and Pituk ([arXiv:2311.01932](https://arxiv.org/abs/2311.01932)), who derive the equivalence of the matroid versions from the matroid $`M\oplus M^*`$. The search was brief and does not establish priority.

## Code

`code/` holds the scripts as they were used. They need Python with NumPy and SciPy and a C++ compiler. Build with `c++ -O3 -march=native -std=c++17 -shared -fPIC fast.cpp -o fast.so`, create the folder `st5`, and run from inside `code/`. `two.py` gives item 1, `r3.py` items 2, 3 and the cubic pairs of item 4, `r45b.py` the cubic–quartic pairs, `rest.py` longer runs for cases that timed out, `cross.py` and `cross2.py` the second method, `discharge.py` the transfer schemes, and `validate.py` the gluing test (after `r3.py`). `lift.cpp` gives item 5, `cls.py` item 6, `theta.cpp` the numerical interval for $`\theta`$, and `limits.cpp` compares the large-girth formula with the known limits. The searches are random and limited by time, so the exact sample counts will differ from run to run.
