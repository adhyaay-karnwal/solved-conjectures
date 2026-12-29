# Solved conjectures

Proofs of open conjectures, each with a written argument, a check of earlier work, reproducible verification and an honest status label. The method follows [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures).

[Catalogue](CONTENTS.md) · [History](HISTORY.md) · [Method](AGENTS.md) · [How this target was chosen](docs/target-screen.md)

**Lean proofs of the 1 ranked result:** ✅ 1 verified · 🟡 0 partial · ⬜ 0 none

## Results

| Problem | Lean verification status |
| :--- | :---: |
| **1.** [Riener–Shapiro: discriminants of all derivatives are sums of squares](results/derivative-discriminants-sos/) | ✅ |

✅ the full claim is proved in Lean · 🟡 part of it is · ⬜ written proof only

## Check everything

```bash
python3 results/derivative-discriminants-sos/check.py   # exact arithmetic, about one second
cd lean && lake exe cache get && lake build && lake env lean ProofAudit.lean
```

## Credit

Claude Opus 5.6 found and wrote the proofs, working in Claude Code for [@adhyaay-karnwal](https://github.com/adhyaay-karnwal). Results here have not been peer reviewed. If you know of earlier work on a listed problem, please open an issue.
