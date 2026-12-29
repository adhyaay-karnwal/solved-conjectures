# Riener–Shapiro: discriminants of all derivatives are sums of squares

> **Not the first proof.** [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md) proved both conjectures on 27 November 2026, and [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/7e549b99204e2b9b9a29848f92532100d54fa055/problems/derivative-hermite-sos/im-results/all-derivatives-agent16.md) did so again on 1 December. We found both proofs only after publishing. What follows was obtained independently.

Take a polynomial with real roots $`x_1,\ldots,x_n`$. By Rolle's theorem each of its derivatives has only real roots, so each derivative has a nonnegative discriminant. Is there an algebraic reason, visible in the roots?

**Yes, for every degree and every derivative.** The discriminant of $`P^{(k)}`$, where $`P=\prod(T-x_i)`$, is a sum of squares of polynomials in the differences $`x_i-x_j`$. The Hermite matrix of $`P^{(k)}`$ factors as $`A^{\mathsf T}A`$ with polynomial entries. The proof gives both certificates explicitly, with positive rational weights.

## The question

| When | Who | What |
| --- | --- | --- |
| 2010 | Sottile and Mukhin | Asked for $`k=1`$ at an AIM workshop |
| 2011 | [Alexandersson and Shapiro](https://arxiv.org/abs/1104.0589) | Conjectured a stronger square-graph formula for every $`k`$ |
| 2011 | [Sanyal, Sturmfels and Vinzant](https://arxiv.org/abs/1108.2925) | Proved the case $`k=1`$ |
| 2026 | [Riener and Shapiro](https://arxiv.org/abs/2605.25743v3) | Disproved the square-graph formula, proved $`k\ge n-4`$, and conjectured the sum of squares and the Hermite factorization for all $`k`$ |
| 27 November 2026 | [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md) | Proved both conjectures for all $`k`$ |
| 1 December 2026 | [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/7e549b99204e2b9b9a29848f92532100d54fa055/problems/derivative-hermite-sos/im-results/all-derivatives-agent16.md) | Second proof, extended to symmetric matrices |
| 29 December 2026 | This entry | Later independent proof, with a Lean formalization |

The first pair $`(n,k)`$ left open was $`(7,2)`$.

## The idea

Let $`m=n-k`$. Write $`f_a(T)`$ for the sum of $`\prod_{i\in A}(T-x_i)`$ over all $`A`$ with $`|A|=a`$, and $`F_J(T)`$ for the part of $`f_{m-1}(T)`$ that avoids the set $`J`$. Then

```math
\frac{f_m(s)f_{m-1}(t)-f_{m-1}(s)f_m(t)}{s-t}
=\sum_{1\le|J|\le k+1}\binom{k+1}{|J|}^{-1}F_J(s)\,F_J(t).
```

The left side is, up to a positive constant, the Bézoutian of $`P^{(k)}`$ and its derivative. The right side is visibly a sum of squares. Its diagonal case $`s=t`$ is an identity of [Gao and Wagner](https://arxiv.org/abs/1411.7735) from 2014. The conjectures need both variables. Multiplying by $`s-t=(s-x_i)-(t-x_i)`$ and counting pairs of sets proves the identity in a few lines. An invertible change of basis turns the Bézoutian into the Hermite matrix, and Cauchy–Binet gives the discriminant.

## Files

- [Proof](PROOF.md)
- [Lean formalization](FORMALIZATION.md)
- [Sources, prior-art search and review](REVIEW.md)
- [Exact checks](check.py): `python3 check.py`, standard library only, about one second

## Status

**Lean:** ✅ both conjectures, for every $`k\lt n`$. **Not in Lean:** the explicit constants in (6) and the consequences in Section 6 of the proof. **Peer review:** none.
