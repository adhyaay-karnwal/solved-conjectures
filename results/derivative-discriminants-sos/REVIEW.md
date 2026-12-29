# Sources, prior art and review

## Exact statements

From the TeX source of [arXiv:2605.25743v3](https://arxiv.org/abs/2605.25743v3) (Cordian Riener and Boris Shapiro, version of 21 October 2026), which was the latest version on 29 December 2026:

> **Conjecture (sum-of-squares question).** For every $`n\ge2`$ and every $`0\le k\le n-2`$, the polynomial $`\mathcal D_k^{(n)}`$ is a sum of squares of polynomials in the differences $`x_i-x_j`$.

> **Conjecture (Hermite-matrix SOS conjecture).** For every $`n\ge2`$ and $`0\le k\le n-2`$, the ordinary Hermite matrix of $`P^{(k)}/\mathop{\mathrm{lc}}(P^{(k)})`$ is an SOS matrix over $`\mathbb R[x_1,\ldots,x_n]`$.

Here $`\mathcal D_k^{(n)}=\mathop{\mathrm{disc}}(P^{(k)})`$ with the usual leading-coefficient normalization. The paper says that the second conjecture "remains open for general derivatives" and that the remaining cases are $`2\le k\le n-5`$, beginning with $`(7,2)`$.

## Earlier work

| Source | What it proves |
| --- | --- |
| Sanyal, Sturmfels, Vinzant, [arXiv:1108.2925](https://arxiv.org/abs/1108.2925) | The scalar statement for $`k=1`$ |
| Netzer, Plaumann, Thom, [arXiv:1108.4380](https://arxiv.org/abs/1108.4380) | The Hermite matrix is an SOS matrix if some power of the polynomial has a definite determinantal representation |
| Kummer, Plaumann, Vinzant, [arXiv:1212.6696](https://arxiv.org/abs/1212.6696) | Among elementary symmetric polynomials only $`e_1`$, $`e_{n-1}`$ and $`e_n`$ have a definite determinantal representation |
| Gao, Wagner, [arXiv:1411.7735](https://arxiv.org/abs/1411.7735) | Equation (2.2) is the diagonal case $`s=t`$ of Theorem 1, with the same weights. It makes the Wronskian a sum of squares and does not give the matrix statement |
| Brändén, [arXiv:1204.2997](https://arxiv.org/abs/1204.2997) | Hyperbolicity cones of elementary symmetric polynomials are spectrahedral. This concerns a multiple of $`e_m`$, not a power |
| Saunderson, [arXiv:1904.00491](https://arxiv.org/abs/1904.00491) | Defines SOS-hyperbolicity through the Bézoutian and gives hyperbolic polynomials without it |
| Blekherman, Lindberg, Shu, [arXiv:2308.09653](https://arxiv.org/abs/2308.09653) | Studies symmetric hyperbolic polynomials and cites the spectrahedral results for $`e_k`$. No statement on the Hermite matrix of $`e_k`$ |
| Riener, Shapiro, [arXiv:2605.25743](https://arxiv.org/abs/2605.25743) | Both statements for $`k\in\{0,1\}`$ and $`k\ge n-4`$. The square-graph version fails |
| Cao, Wang, [arXiv:2611.20456](https://arxiv.org/abs/2611.20456) | Hyperbolic cubics in five variables are SOS-hyperbolic |

| **[kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md), 27 November 2026** | **Both conjectures for all $`k`$** |
| **[FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/7e549b99204e2b9b9a29848f92532100d54fa055/problems/derivative-hermite-sos/im-results/all-derivatives-agent16.md), 1 December 2026** | **Both conjectures for all $`k`$** |

Apart from the last two, none of these implies either conjecture for all $`k`$.

## Search on 29 December 2026

- **arXiv** by title, author, "Hermite matrix", "SOS-hyperbolic", Bézoutian and elementary symmetric polynomials
- **Web search** for the conjecture under the names of Sottile, Mukhin, Alexandersson, Riener and Shapiro
- **DataCite** (Zenodo and figshare) with seven queries on the same terms, reading the first 12 titles of each
- **OpenAlex** by title. **Semantic Scholar** listed no citing paper. Its citation list for the 2011 paper was unavailable (rate limit)
- **GitHub** issues and pull requests of `1337isnot1337/solved-conjectures`, `the-omega-institute/trureturing`, `PrincipiaMathOrg/math-solutions` and `aadrianvv/kiwi-math-slopdrop`

This search found no earlier resolution, and that was wrong. A search of all GitHub issues later the same day found the [review thread](https://github.com/FlareZ123/sniper/issues/3879) for the proof in FlareZ123/sniper. A search of GitHub code for the source's arXiv number then found the earlier one in kolinhuang0427/open-math-results.

**Dates.** The proof in open-math-results was [committed](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md) on 27 November 2026, and GitHub's activity log shows the push at 18:17 UTC that day. The one in sniper was [committed](https://github.com/FlareZ123/sniper/blob/7e549b99204e2b9b9a29848f92532100d54fa055/problems/derivative-hermite-sos/im-results/all-derivatives-agent16.md) on 1 December 2026. Comments of 4 December in the review thread quote its Git blob hash, `ed0a705a56537afb8a46e71c41e9308085470e7d`, so the full text existed by then.

**Scope.** We read both proofs and found them correct and complete. The first expands the Bézoutian exactly as we do and proves the coefficient matrix positive definite in a different way. The second gives the Hermite factorization for every derivative, and the discriminant statement in the differences after centring the roots. It uses positive weights on squares of $`e_{r-1}(T-x_i:i\in S)`$ over subsets $`S`$, obtained from a deletion recurrence, where our Theorem 1 uses sets $`J`$ to be avoided. We found no Lean formalization of this result in either project.

## Review

A separate Claude Opus 5.6 agent, which received the files and the source paper but none of the working notes, was asked to refute the claim on 29 December 2026. It is the same model that wrote the proof, so this is an internal check. No person has refereed the proof.

| Item | Finding |
| --- | --- |
| Written proof | Correct. Every step derived again by hand, including the edge cases $`k=0`$, $`m=1`$ and $`m=n`$ |
| Own tests | $`H=A^{\mathsf T}A`$ as a symbolic identity for $`(7,2)`$ and nine smaller pairs. Discriminants against SymPy for seven pairs up to $`(9,4)`$, with multiple roots. A control with wrong weights failed as it should |
| Match with the source | Exact, including normalization and quantifiers |
| Lean statements | Faithful and not vacuous. `Polynomial.discr` has the source's normalization |
| Prior art | No earlier proof found, which was wrong (see above). **Missing citation of Gao and Wagner** |

**Changes made.** Credit to Gao and Wagner in the proof, the landing page and the table above, after reading their proof and testing their formula exactly for $`n\le7`$. Two corrections to the wording of Section 6. A narrower description of arXiv:2308.09653.
