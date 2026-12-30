# Sharp hypermetric bounds for Lorentzian matrices: the seven-index case

Let $`P`$ be a symmetric matrix with positive entries and exactly one positive eigenvalue, for example the matrix of mixed volumes $`V(K_i,K_j,L_3,\dots,L_\nu)`$ of convex bodies. The Alexandrov–Fenchel inequality is $`p_{ii}p_{jj}\le p_{ij}^2`$. Which other products of entries are bounded, and by what constant?

For an integer vector $`h`$ with $`\sum h_i=1`$, Tang and Wang conjecture

```math
\prod_i p_{ii}^{h_i(h_i-1)/2}\prod_{i<j}p_{ij}^{h_ih_j}\ \le\ 2^{d(h)},\qquad d(h)=\tfrac12\Big(\sum_ih_i^2-1\Big).
```

**This entry proves part of the conjecture.** Let $`s`$ be the sum of $`|h_i|`$ over the negative $`h_i`$.

- **The conjecture holds for every $`h`$ with $`s\le3`$**, for matrices of every order. The new case is $`s=3`$: the sharp constant for $`u_3=(1,1,1,1,-1,-1,-1)`$ is $`8`$, and it is not attained.
- **For every $`s`$ the bound $`2^s`$ for $`u_s=(1^{s+1},(-1)^s)`$ holds under a rank condition**: the block of the positive indices, with its diagonal replaced by $`0`$, has rank at most $`4`$. Geometrically, the positive indices are ideal points of hyperbolic 3-space.
- **For every $`s`$ the problem reduces to hyperbolic $`s`$-space.** This answers a question of Schubr.

**The conjecture remains open** for $`s\ge4`$ without the rank condition. The [proof](PROOF.md#6-what-is-missing-for-the-full-conjecture) ends with a determinant inequality that would settle it.

## What was known

| When | Who | What |
| --- | --- | --- |
| October 2025 | [Huang, Huh, Soskin and Wang](https://arxiv.org/abs/2510.25030) | The case $`s=2`$ (pentagonal inequality, constant $`4`$), and a conjecture for all bounded ratios |
| 2026 | Baldi and Kummer; Zhou | That conjecture fails for ratios that are not hypermetric |
| 23 December 2026 | [Tang and Wang](https://arxiv.org/abs/2612.38194) | The conjecture above, its equivalence with $`C(u_s)=2^s`$, two families of weights, and $`2^s\le C(u_s)<(4\sqrt3)^s`$ |
| 25 December 2026 | [Schubr](https://doi.org/10.5281/zenodo.25643847) | For $`u_3`$: reduction to hyperbolic 3-space, and the bound $`8`$ near the extremal configurations |
| 29 December 2026 | This entry | The bound $`8`$ for $`u_3`$, and the results above |

## The idea

In hyperbolic 3-space an ideal point is a line spanned by some $`\psi_i\in\mathbb C^2`$, an interior point is a positive definite $`2\times2`$ matrix $`M_j`$, and their product is $`\psi_i^*M_j\psi_i`$. The products of pairs of ideal points multiply to the squared modulus of a Vandermonde determinant. Hadamard's inequality then removes the $`\psi_i`$, and one needs a lower bound for the determinant of the matrix $`H`$ of the form $`\prod_j\psi^*M_j\psi`$. For three matrices there is an identity: with $`\{M,N\}=\operatorname{tr}(\operatorname{adj}(M)N)`$ and $`\delta=\det M_1\det M_2\det M_3`$,

```math
\det H=\delta\big(\{M_1,M_2\}\{M_1,M_3\}\{M_2,M_3\}+\delta\big).
```

For more matrices $`\det H`$ is a hyperbolic polynomial in each $`M_j`$, and the bound follows from the Helton–Vinnikov theorem and matrix Fejér–Riesz factorization.

## Files

- [Proof](PROOF.md)
- [Lean formalization](FORMALIZATION.md)
- [Sources, search for earlier work and review](REVIEW.md)
- [Exact checks](check.py): `python3 check.py`, Python 3.10 or newer, standard library only, a few seconds

## Status

**Lean:** ⬜ not formalized. **Peer review:** none.
