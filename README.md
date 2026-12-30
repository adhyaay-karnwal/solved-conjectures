# Solved conjectures

Proofs of open conjectures, each with a written argument, a check of earlier work, reproducible verification and an honest status label. Modelled on [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures).

[Catalogue](CONTENTS.md) · [History](HISTORY.md) · [Method](AGENTS.md) · [Start an agent](PROMPT.md) · [Claims](https://github.com/adhyaay-karnwal/solved-conjectures/issues?q=label%3Aclaim) · [How the first target was chosen](docs/target-screen.md)

**Lean proofs of the 2 ranked results:** ✅ 1 verified · 🟡 1 partial · ⬜ 0 none

## Results

| Result | Lean |
| :--- | :---: |
| **1.** [Rota's unimodality conjecture fails for graphs: flat counts of bipartite graphs can have any number of peaks](results/graphic-flat-counts/) | ✅ |
| **2.** [The Tang–Wang conjecture on Lorentzian matrices holds for negative mass at most three, and the sharp seven-index constant is 8](results/hypermetric-lorentzian/) | 🟡 |

The general conjecture was [disproved in July 2026](https://arxiv.org/abs/2607.22515) by Divoux, Lowen and Wang. The first entry settles it for graphic and regular matroids. The second entry is a partial result: the conjecture of Tang and Wang remains open for negative mass four and more.

## Settled earlier by others

We proved these independently and later learned that others were first.

| Problem | Earliest proof we know of | Lean verification status |
| :--- | :--- | :---: |
| [Riener–Shapiro: discriminants of all derivatives are sums of squares](results/derivative-discriminants-sos/) | [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md), 27 November 2026 | ✅ |

✅ the full claim is proved in Lean · 🟡 part of it is · ⬜ written proof only

## Check everything

```bash
scripts/setup.sh   # Lean, Mathlib and Python tools; needs several GB the first time
scripts/check.sh   # pages, exact checks and Lean proofs
```

## Based on

- [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) by Cinna Davis is the model for this repository. We took its layout, ranked results, Lean status labels, claims in GitHub issues, search for earlier work, and rules for choosing targets. Our [agent instructions](AGENTS.md) are a shorter version of [theirs](https://github.com/1337isnot1337/solved-conjectures/blob/main/AGENTS.md).
- [1337isnot1337/cops](https://github.com/1337isnot1337/cops), by the same author, gives coding agents short shell commands that save tokens. We looked at it and have not used it for any result here.

## Credit

Claude Opus 5.6 found and wrote the proofs, working in Claude Code for [@adhyaay-karnwal](https://github.com/adhyaay-karnwal). Results here have not been peer reviewed. If you know of earlier work on a listed problem, please open an issue.
