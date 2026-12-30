# History

## 29 December 2026 — Lorentzian matrices: the seven-index case

[The conjecture of Tang and Wang](results/hypermetric-lorentzian/) on sharp constants for hypermetric ratios holds whenever the negative weights sum to at least $`-3`$. The first open constant, for seven indices, is $`8`$. Lean verifies both. The proof rests on an identity for the determinant of a product of three binary Hermitian forms, and for more forms the identity becomes an inequality. The conjecture stays open for larger negative weights.

## 29 December 2026 — Rota's unimodality conjecture for graphs

[The numbers of flats of a graph, counted by rank, need not be unimodal](results/graphic-flat-counts/), and can have any number of peaks. The conjecture for all matroids had been disproved in July 2026 by matroids that are not regular. This entry extends the failure to graphic and regular matroids. Lean verifies it, together with a theorem that prescribes the ratios of consecutive Whitney numbers.

Four other targets were dropped before this one because the search showed that they were already settled: unimodality of the independence numbers of trees, Rota's conjecture for all matroids, unimodality of domination polynomials, and the hot spots conjecture for simply connected planar domains.

## 29 December 2026 — Correction: the derivative-discriminant conjectures were already proved

Two projects published complete proofs of both Riener–Shapiro conjectures before us: [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md) on 27 November 2026 and [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/7e549b99204e2b9b9a29848f92532100d54fa055/problems/derivative-hermite-sos/im-results/all-derivatives-agent16.md) on 1 December 2026. We had searched four named collections on GitHub but not GitHub as a whole, and missed both. The earlier proof we know of is the one of 27 November. Our entry stays as an independent proof with a Lean formalization and no longer counts as a ranked result. `scripts/prior_art.py` now searches all of GitHub, including code that mentions the source's arXiv number, which is how the November proof was found.

## 29 December 2026 — Discriminants of all derivatives

[Both sum-of-squares conjectures of Riener and Shapiro](results/derivative-discriminants-sos/) hold for every derivative. The proof is a single identity for the Bézoutian of an elementary symmetric polynomial. Its diagonal case is due to Gao and Wagner (2014). Lean verifies both conjectures.
