# Solved conjectures

Proofs of open conjectures, each with a written argument, a check of earlier work, reproducible verification and an honest status label. The method follows [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures).

[Catalogue](CONTENTS.md) · [History](HISTORY.md) · [Method](AGENTS.md) · [Start an agent](PROMPT.md) · [Claims](https://github.com/adhyaay-karnwal/solved-conjectures/issues?q=label%3Aclaim) · [How the first target was chosen](docs/target-screen.md)

**Lean proofs of the 0 ranked results:** ✅ 0 verified · 🟡 0 partial · ⬜ 0 none

## Results

None at present. The first entry was withdrawn from the ranking on the day it appeared, because an earlier proof turned up.

## Settled earlier by others

We proved these independently and later learned that someone else was first.

| Problem | First proof | Lean verification status |
| :--- | :--- | :---: |
| [Riener–Shapiro: discriminants of all derivatives are sums of squares](results/derivative-discriminants-sos/) | [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/7e549b99204e2b9b9a29848f92532100d54fa055/problems/derivative-hermite-sos/im-results/all-derivatives-agent16.md), 1 December 2026 | ✅ |

✅ the full claim is proved in Lean · 🟡 part of it is · ⬜ written proof only

## Check everything

```bash
scripts/setup.sh   # Lean, Mathlib and Python tools; needs several GB the first time
scripts/check.sh   # pages, exact checks and Lean proofs
```

## Credit

Claude Opus 5.6 found and wrote the proofs, working in Claude Code for [@adhyaay-karnwal](https://github.com/adhyaay-karnwal). Results here have not been peer reviewed. If you know of earlier work on a listed problem, please open an issue.
