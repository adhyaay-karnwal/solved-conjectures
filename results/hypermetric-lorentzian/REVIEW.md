# Sources, prior art and review

## Exact statement

[arXiv:2612.38194v1](https://arxiv.org/abs/2612.38194v1) (Tang and Wang, 23 December 2026, the only version on 29 December 2026):

> **Conjecture 1.6.** For every integer $`n\ge3`$ and every $`h\in\mathbb Z^n`$ satisfying $`\sum_ih_i=1`$ and $`d(h)>0`$, we have $`R_h(P)\le2^{d(h)}`$ for every $`P\in\mathcal L_n^+`$.

Here $`\mathcal L_n^+`$ is the set of symmetric matrices with positive entries and at most one positive eigenvalue. By their Proposition 1.7 the conjecture is equivalent to $`C(u_s)=2^s`$ for all $`s`$. The case $`s=3`$ is the first one that was open. **This entry settles the cases of negative mass at most three. It does not settle the conjecture.**

## Earlier work

| Source | What it proves |
| --- | --- |
| Huang, Huh, Soskin, Wang, [arXiv:2510.25030](https://arxiv.org/abs/2510.25030) | $`C(u_2)=4`$; bounded ratios described by cut inequalities; Conjecture 1.10, from which the hypermetric conjecture descends |
| Baldi, Kummer, [arXiv:2609.03934](https://arxiv.org/abs/2609.03934); Zhou, [Zenodo 22030976](https://doi.org/10.5281/zenodo.22030976) | Conjecture 1.10 fails for a ratio of order 7 that is not hypermetric |
| Tang, Wang, [arXiv:2612.38194](https://arxiv.org/abs/2612.38194) | $`2^s\le C(u_s)\lt(4\sqrt3)^s`$; sharp constants for $`(m-2,1,1,(-1)^{m-1})`$ and $`(-(m-2),-1,1^m)`$; Euclidean form of the problem (Proposition 4.3) |
| Schubr, [Zenodo 25643847](https://doi.org/10.5281/zenodo.25643847), 25 December 2026 | $`u_3`$ reduces to hyperbolic 3-space; $`R_{u_3}\lt8`$ near the extremal configurations; asks whether the reduction holds for $`s\ge4`$. Our Lemma 4 answers this. For $`s=3`$ the reduction is Schubr's |
| Stone, [equal-height theorem](https://github.com/blakestone-x/math/tree/e0bf97efcc8cfc81db4b9085628145a8b0a39471/Algebra/Tang-Wang-Lorentzian-Hypermetric-Equal-Height-Spread-20261224), 24 December 2026 | The bound $`2^s`$ for every $`s`$ when all $`p_{jj}/p_{ij}^2`$ agree for one positive $`i`$, and a bound with a loss otherwise |
| JuryBu, [Result 92](https://github.com/JuryBu/swarm_math/tree/3c2c6fcbb097dcdb9c48eee7aeef47a461501f79/results/92_tang_wang_2612_38194_lorentzian_hypermetric_families), 24 December 2026 | The weights $`(-s,1^{s+1})`$; the bound $`2^s`$ when $`a_i=b_i`$, and when all negative indices coincide |
| Vaseghi, [Zenodo 24346395](https://doi.org/10.5281/zenodo.24346395); Jung, [Zenodo 25617232](https://doi.org/10.5281/zenodo.25617232) | Matrices of rank two; a clique-web ratio |
| [desenyon/SolvedMath](https://github.com/desenyon/SolvedMath/tree/2b9ac3e01aa9541e026450f1dff450dff9538410/papers/39-lorentzian-ratios), [mihai14feb](https://github.com/mihai14feb/lorentzian-ratios-no-universal-bound) | No universal constant for all normalized reduced bounded ratios |

None of these contains $`C(u_3)=8`$, Theorem 2, Theorem 3 or Proposition 5. One of our agents also found the equal-height theorem before we knew of Stone's. It is Stone's, and we do not claim it.

## Search on 29 December 2026

Before the claim and again before publication: arXiv, DataCite and Zenodo by abstract, GitHub as a whole (repositories, code, issues, commits, and the files that its code search lists for 2612.38194), and web searches for the seven-index constant and for determinants of products of Hermitian forms. The referee below searched independently.

**Limits.** OpenAlex and its list of citing papers refused our requests on this day. The source is six days old and several groups are working on it, so an unseen parallel proof is possible. Theorem 3 and Proposition 5 are statements of classical invariant theory and may be known under other names.

## Review of the written proof

GPT-6.3 Astra, a model from a different family than the one that wrote the proof, received the proof and the sources and was asked to refute them. No person has refereed the proof.

| Item | Finding |
| --- | --- |
| Theorem 1, Lemma 4, Theorem 3, Proposition 5, Section 5 | **Correct** |
| Theorem 2 | **Vacuous for $`s\ge4`$ as first written**, correct after the change below |
| Own tests, from scratch | Proposition 5 expanded symbolically for generic entries. Theorem 3 on 396 tuples up to $`s=9`$ in exact arithmetic. The null-cone formula on 48 derivatives. Lemma 4 on 3,000 configurations up to $`s=12`$. The seven-index bound on 3,000 matrices, with a near-extremal value of $`8-4\cdot10^{-15}`$. The Question of Section 6 on 1,500 samples up to $`s=7`$, $`d=6`$ |
| Controls | Theorem 3 fails with an extra factor $`1.001`$, and for $`s=4`$ if the matrices are not definite. Lemma 4 fails without the diagonal terms |
| Earlier work | The equal-height theorem and Result 92 above, which we had missed. No earlier proof of the results here |
| Significance | Worth a short research paper, subject to another check of priority |

**Changes made.** Theorem 2 first assumed positive diagonal entries. Then the block of the positive indices always has rank $`s+1`$ once its diagonal is replaced by $`0`$, so the condition "rank at most $`4`$" is never met for $`s\ge4`$. The theorem is now stated for ideal points, $`p_{ii}=0`$, which is what the proof shows. The pages now also say that this covers only a part of the boundary for $`s\ge4`$. The coordinates in Section 5 are explicit, the estimate behind strictness is displayed, and a sentence in Section 6 and the normalization in the README were corrected.

## Review of the Lean statements

A third GPT-6.3 Astra agent, which was not told of the first review's findings beyond this page, was asked whether the Lean statements say what the written theorem says.

| Item | Finding |
| --- | --- |
| Definitions and the three main theorems | **Faithful**, not vacuous, and together all of Theorem 1 |
| Own tests in Lean | Degree, negative mass and ratio of concrete weights; a matrix that satisfies the hypothesis and one that fails it; exactly one positive eigenvalue; the bound in the form $`C(h)\le2^s\le2^{d(h)}`$ with the supremum |
| Axioms | Only the three standard ones, after compiling all files afresh |
| Pages | The result is clearly marked as partial. Several descriptions were imprecise |

**Changes made.** The table of correspondences now says which special cases of Lemma 4 and Theorem 2 are in Lean. The extremal family is described exactly. In the proof, the limit in Section 5 and two sentences in Section 6 were made precise.

## Attempts at the general case

A second GPT-6.3 Astra agent tried to prove or refute the Question of Section 6 and the conjecture for $`s\ge4`$. It found neither a proof nor a counterexample. The trace argument that gives the equal-height theorem cannot work scale by scale, as the example in Section 6 shows.
