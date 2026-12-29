# Target screen, 29 December 2026

> The chosen problem had already been solved on 27 November 2026. See the [correction](../HISTORY.md).

## Search

We queried arXiv for abstracts in eight subject classes containing "we conjecture", "we pose", "open problem" or "conclude with a conjecture". This gave 1,417 abstracts, 1,310 of them with a sentence that states a conjecture or question. We read the 475 most recent entries.

We looked for a statement that covers all cases of its problem, has a history of earlier work, and admits a concrete line of attack. Records, single small cases and single dimensions were out.

## Candidates considered

| Source | Statement | Decision |
| --- | --- | --- |
| [2605.25743](https://arxiv.org/abs/2605.25743) | Discriminants of all derivatives of a real-rooted polynomial are sums of squares, and their Hermite matrices are SOS matrices | **Chosen** |
| [2606.19742](https://arxiv.org/abs/2606.19742) | The largest eigenvalue of the up-Laplacian of a complex does not increase with dimension | Direct averaging loses a factor $`(k+1)/(k+2)`$ |
| [2612.02542](https://arxiv.org/abs/2612.02542) | A finite cover never delays the first Lee–Yang zero | Correlation inequalities break down near the first zero |
| [2512.20494](https://arxiv.org/abs/2512.20494) | Link-irregular tournaments exist for every order at least 6 | Lower significance |

## Why this target

- **Significance.** The question for the first derivative goes back to Sottile and Mukhin in 2010 and to reality problems in Schubert calculus. Alexandersson and Shapiro extended it to all derivatives in 2011. The Hermite-matrix version concerns elementary symmetric polynomials, a standard test case in hyperbolic programming.
- **Obstacle in earlier work.** The known certificates were found one degree at a time. They exist for $`m=n-k\le4`$ and for $`k\le1`$.
- **Idea.** Use the Bézoutian instead of the Hermite matrix. It is bilinear in products over subsets of the roots, so an $`S_n`$-invariant certificate is a function of $`\lvert A\cap B\rvert`$. Multiplying by $`s-t`$ determines this function, and an expansion in binomial coefficients shows that it is positive semidefinite.

## Tools

We looked at [cops](https://github.com/1337isnot1337/cops), a set of shell shortcuts that reduce token use in long coding sessions. It has no mathematical content, and we did not use it.
