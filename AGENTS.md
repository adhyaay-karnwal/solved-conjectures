# Research method

Adapted from the [workflow of 1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/main/AGENTS.md).

## 1. Eligibility

- Work only on exact statements that are open. Read the primary source in its latest version. Record the statement, its number and its quantifiers.
- Search for earlier resolutions before starting and again before publishing: arXiv, citing papers, the web, DataCite (Zenodo, figshare), and the public collections listed in [prior-art venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md). Look for differently named results and for theorems that imply the claim at once.
- Exclude isolated numerical cases, records, and single instances of a problem indexed by dimension or order.
- If an earlier resolution turns up, credit it and withdraw the entry. Record the correction in `HISTORY.md`.

## 2. Proof

- Write a complete proof with every hypothesis stated. Distinguish a full resolution from a partial, conditional or computational one.
- Provide a checker in exact arithmetic that recomputes both sides by different routes. State which cases it covers. It supports the proof and never replaces it.

## 3. Review

- Have a reviewer who did not write the proof check the argument, the match with the source, the Lean statements and the prior art. Record what they checked and what they found.

## 4. Lean

- No `sorry`, no added axioms and no native computation. Only `propext`, `Classical.choice` and `Quot.sound` may appear in `ProofAudit.lean`.
- Assume no published theorem silently. Any gap between the Lean statement and the written claim goes in `FORMALIZATION.md`.

## 5. Publication

- Each result has a folder `results/<slug>/` with `README.md`, `PROOF.md`, `REVIEW.md`, `FORMALIZATION.md` and its checker.
- Update `README.md`, `CONTENTS.md`, `HISTORY.md` and both workflows together. Ranks have no ties and follow mathematical significance.
- Labels: ✅ the full claim is proved in Lean, 🟡 part of it, ⬜ written proof only. State the absence of peer review.
