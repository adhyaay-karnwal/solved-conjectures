# Catalogue

## Results

### Matroid theory and graph theory

| Result | Exact scope | Lean | Evidence |
| --- | --- | --- | --- |
| [Rota's unimodality conjecture fails for graphs](results/graphic-flat-counts/) | For every $`m`$ some finite simple bipartite graph has a cycle matroid whose numbers of flats by rank have at least $`m`$ peaks. Hence unimodality fails for graphic and regular matroids. Also: over every sufficiently large field, $`m`$ consecutive Whitney numbers of a simple representable matroid can be proportional to any positive reals up to a given error. The conjecture for all matroids was disproved earlier in [arXiv:2607.22515](https://arxiv.org/abs/2607.22515), and arbitrarily many peaks for matroids that are not regular are in [arXiv:2608.07342](https://arxiv.org/abs/2608.07342). | ✅ Complete | [Proof](results/graphic-flat-counts/PROOF.md) · [Lean](results/graphic-flat-counts/FORMALIZATION.md) · [Review](results/graphic-flat-counts/REVIEW.md) · [Checks](results/graphic-flat-counts/check.py) |

### Matrix inequalities and convex geometry

| Result | Exact scope | Lean | Evidence |
| --- | --- | --- | --- |
| [Sharp hypermetric bounds for Lorentzian matrices](results/hypermetric-lorentzian/) | **Partial result.** Conjecture 1.6 of [arXiv:2612.38194](https://arxiv.org/abs/2612.38194) says $`\prod p_{ii}^{h_i(h_i-1)/2}\prod_{i\lt j}p_{ij}^{h_ih_j}\le2^{d(h)}`$ for symmetric positive matrices with one positive eigenvalue and integer $`h`$ with $`\sum h_i=1`$. Proved for every $`h`$ whose negative entries sum to at least $`-3`$, in every order. The sharp constant for $`(1,1,1,1,-1,-1,-1)`$ is $`8`$. For every $`s`$ also: the bound $`2^s`$ for $`(1^{s+1},(-1)^s)`$ in hyperbolic 3-space with ideal positive points, a reduction to hyperbolic $`s`$-space, and a lower bound for the determinant of a product of positive binary Hermitian forms. Open: negative mass at least $`4`$. | 🟡 First two statements | [Proof](results/hypermetric-lorentzian/PROOF.md) · [Lean](results/hypermetric-lorentzian/FORMALIZATION.md) · [Review](results/hypermetric-lorentzian/REVIEW.md) · [Checks](results/hypermetric-lorentzian/check.py) |

## Settled earlier by others

### Real algebraic geometry

| Result | Exact scope | Lean | Evidence |
| --- | --- | --- | --- |
| [Riener–Shapiro: discriminants of all derivatives are sums of squares](results/derivative-discriminants-sos/) | For every $`n`$ and $`0\le k\lt n`$, the Hermite matrix of the $`k`$-th derivative of $`\prod(T-x_i)`$ is $`A^{\mathsf T}A`$ over $`\mathbb R[x_1,\ldots,x_n]`$, and its discriminant is a sum of squares of polynomials in the $`x_i-x_j`$. Proved earlier in [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md) (27 November 2026) and [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/7e549b99204e2b9b9a29848f92532100d54fa055/problems/derivative-hermite-sos/im-results/all-derivatives-agent16.md) (1 December 2026); this is a later independent proof. It covers Conjecture 1.1 and the Hermite-matrix SOS conjecture of [arXiv:2605.25743v3](https://arxiv.org/abs/2605.25743v3). | ✅ Complete | [Proof](results/derivative-discriminants-sos/PROOF.md) · [Lean](results/derivative-discriminants-sos/FORMALIZATION.md) · [Review](results/derivative-discriminants-sos/REVIEW.md) · [Checks](results/derivative-discriminants-sos/check.py) |
