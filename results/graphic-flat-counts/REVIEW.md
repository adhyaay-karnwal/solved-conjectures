# Sources, prior art and review

## Exact statements

From the introduction of [arXiv:2608.07342v1](https://arxiv.org/abs/2608.07342) (Divoux, Larson, Lowen and Wang, 7 August 2026; [Advances in Mathematics](https://doi.org/10.1016/j.aim.2026.111471), December 2026), which cites Rota's article for the 1970 International Congress:

> **Conjecture 1.1.** For any matroid $`M`$ of rank $`r`$, the sequence $`(W_0,W_1,\ldots,W_r)`$ is unimodal.

> **Theorem 1.2.** For each positive integer $`m`$, there is a matroid whose sequence of Whitney numbers of the second kind has exactly $`m`$ peaks.

So the conjecture itself was settled before we began. We did not find the restriction to graphic or regular matroids stated as a separate conjecture. It is the original conjecture on classes that these counterexamples do not reach: they come from Whittle's $`q`$-lift, and a lift of a matroid with a circuit is not regular.

## Earlier work

| Source | What it proves |
| --- | --- |
| Stonesifer, *Logarithmic concavity for edge lattices of graphs*, J. Combin. Theory Ser. A 18 (1975) | Mason's strongest inequality at $`k=2`$ for graphic matroids |
| Seymour 1982 | The same if every flat of rank 2 has at most four elements, so for all simple binary matroids |
| Alavi, Malde, Schwenk, Erdős, [*The vertex independence sequence of a graph is not constrained*](https://www.renyi.hu/~p_erdos/1987-33.pdf) (1987) | Joins of unions of cliques realize every ordering of the independence numbers. We use this construction for Theorem 2 |
| Bhattacharyya, Kahn, [arXiv:1301.1752](https://arxiv.org/abs/1301.1752) | Bipartite graphs whose independence sequence is not unimodal, by coexistence of two kinds of independent sets |
| Braden, Huh, Matherne, Proudfoot, Wang, [arXiv:2010.06088](https://arxiv.org/abs/2010.06088) | Top-heaviness for all matroids. Our examples are consistent with it |
| Larson, [arXiv:2607.02208](https://arxiv.org/abs/2607.02208) | Cycle matroids of theta graphs violate log-concavity. Unimodality is not refuted there |
| Divoux, Lowen, Wang, [arXiv:2607.22515](https://arxiv.org/abs/2607.22515) | A matroid whose flat counts are not unimodal |
| Divoux, Larson, Lowen, Wang, [arXiv:2608.07342](https://arxiv.org/abs/2608.07342) | Exactly $`m`$ peaks for every $`m`$ |
| Dong, Liu, Mao, [arXiv:2610.29893](https://arxiv.org/abs/2610.29893) | A sharp inequality at $`k=2`$ for all loopless matroids |
| Kofron, [arXiv:2611.39409](https://arxiv.org/abs/2611.39409) | Many peaks for counts of matroid quotients, a different sequence |
| [Zenodo 24596027](https://doi.org/10.5281/zenodo.24596027) | $`h`$-polynomials of order complexes of geometric lattices, a different sequence |

None of these contains Theorem 1 for graphic or regular matroids, or Theorem 2.

**Binary matroids.** The method of Divoux, Larson, Lowen and Wang gives binary counterexamples to unimodality once their lift is repeated over $`\mathbb F_2`$. They do not state this, but it takes little beyond their lemmas, so the binary case is not claimed as new. An earlier draft of these pages did claim it. We noticed the mistake in the last search before merging.

## Search on 29 December 2026

Done before the claim and repeated before publication, on

- **arXiv** by abstract: Whitney numbers, flats, unimodality, graphic matroids, connected partitions
- **OpenAlex** and **DataCite**, including the papers that cite the three papers of July and August 2026 and the journal version
- **GitHub** as a whole: repositories, code, issues and pull requests, including mentions of the numbers 2607.02208, 2607.22515 and 2608.07342. This finds a [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/7186) of the counterexample of Divoux, Lowen and Wang and a [formal statement](https://github.com/google-deepmind/formal-conjectures/pull/11267) of Rota's conjecture, nothing on graphs
- **Web search** for the graphic, regular and binary cases

A third search before merging repeated the arXiv queries that had timed out, compared the authors' own copy of the paper with four authors with the arXiv version, and searched the mathematical files on GitHub that cite it for graphic, regular and binary matroids. It also covered [arXiv:2608.18519](https://arxiv.org/abs/2608.18519) and [arXiv:2611.40575](https://arxiv.org/abs/2611.40575), whose graphic counterexamples concern a different conjecture. Nothing on unimodality of flat counts of graphs turned up.

**Limits.** Four Zenodo records could not be opened, and we read only the abstract of the journal version of the paper with four authors.

## Review of the written proof

GPT-6.3 Astra, a model from a different family than the one that wrote the proof, received the proof and the sources and was asked to refute them on 29 December 2026. No person has refereed the proof.

| Item | Finding |
| --- | --- |
| Theorems 1 and 2 | **Correct, no gap** |
| Own tests | Lemma 1 on 163 graphs with 485,507 flats. Lemma 2 for all subsets with $`p=2,3`$. Lemma 3 by enumerating sets of sites for $`(p,m)=(2,2),(2,3),(2,4),(3,2)`$. Lemma 4 on 494 vector matroids over $`\mathbb F_2,\dots,\mathbb F_5`$. The joins of Section 4 on 56 graphs. The final inequalities in exact arithmetic for $`p=2^{127}-1`$ and $`p=2^{521}-1`$ |
| Controls | Leaving out the set $`J`$ in Lemma 1(b) fails, as it should. For $`p=2`$, $`m=3`$ the bound of Lemma 3 fails, so "sufficiently large" is needed |
| Earlier work | No earlier proof of either theorem found |
| Significance | A substantial strengthening of the known counterexample |

**Changes made.** Credit to Alavi, Malde, Schwenk and Erdős for the joins. The convention for counting peaks with plateaus is explained. The statement of Theorem 2 no longer mentions objects of its proof. The standard deviation in Section 1 is stated precisely. The remark on binary matroids was rewritten after both reviews, and only its example has been checked, by computation.

## Review of the Lean statements

A second GPT-6.3 Astra agent, which did not see the first review, was asked whether the Lean statements say what the written theorems say.

| Item | Finding |
| --- | --- |
| Both theorems, and the identification of flats with partitions | **Faithful**, not vacuous |
| Own tests in Lean | Flat counts of the graph with one edge, the convention for peaks, finiteness, the range of ranks, simplicity |
| Own tests in Python | Partition and closure counts agree on all 1,099 labelled graphs with at most five vertices. The exact totals in the check of Lemma 3 and all vector matroids recomputed by other methods |
| Outside Lean | That cycle matroids are regular |

**Changes made.** The check script now asserts that the bound of Lemma 3 fails for $`p=2`$, $`m=3`$, says which radius it uses, and names the Python version it needs. The formalization page lists the differences found in the auxiliary graphs and the convention above the rank.

