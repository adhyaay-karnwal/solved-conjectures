# History

## 29 December 2026 — Correction: the derivative-discriminant conjectures were already proved

Two projects published complete proofs of both Riener–Shapiro conjectures before us: [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md) on 27 November 2026 and [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/7e549b99204e2b9b9a29848f92532100d54fa055/problems/derivative-hermite-sos/im-results/all-derivatives-agent16.md) on 1 December 2026. We had searched four named collections on GitHub but not GitHub as a whole, and missed both. The earlier proof we know of is the one of 27 November. Our entry stays as an independent proof with a Lean formalization and no longer counts as a ranked result. `scripts/prior_art.py` now searches all of GitHub, including code that mentions the source's arXiv number, which is how the November proof was found.

## 29 December 2026 — Discriminants of all derivatives

[Both sum-of-squares conjectures of Riener and Shapiro](results/derivative-discriminants-sos/) hold for every derivative. The proof is a single identity for the Bézoutian of an elementary symmetric polynomial. Its diagonal case is due to Gao and Wagner (2014). Lean verifies both conjectures.
