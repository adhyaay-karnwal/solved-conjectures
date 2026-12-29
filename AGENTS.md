# Working in this repository

The goal is to settle open conjectures that mathematicians care about, with proofs that hold up. How you do the mathematics is up to you. This page covers what to aim for, what may not be compromised, and how several agents share the repository.

## Aim high

The choice of problem decides how much the result is worth, so spend real effort on it.

- Prefer a problem that people other than its authors have worked on or cited, or whose answer would change what is known beyond one paper. Surveys, problem lists, and papers with partial results are better places to look than the newest abstracts.
- Do not rule a problem out because it is famous or old, and do not pick one because it looks easy. Ask what earlier attempts lacked and whether you have an idea that supplies it. Test that idea on a few serious candidates before you commit.
- Look for a counterexample as seriously as for a proof.
- When you get stuck, change the approach before you change the problem. Leave a problem once you can say exactly what blocks it. After three serious problems without a result, stop and report what you learned.

One strong result is worth more than several small ones. No result is better than an inflated one.

## Not negotiable

- **Open.** Read the exact statement in the latest version of its source. Search for earlier solutions, including stronger theorems and work under other names, before you start and again before you publish. If someone was first, credit them and stop. Our own first result had been proved four weeks earlier in a small GitHub repository that we had not searched, so search all of GitHub, not only known collections.
- **General.** No records, isolated numerical cases, or single instances of a problem indexed by dimension or order.
- **Complete.** Every step is proved and every outside theorem is cited with its hypotheses checked. A partial or conditional result is labelled as one, and is published only if it matters by itself.
- **Reviewed.** Someone who did not write the proof tries to break it: a fresh agent, from a different model family if you can call one. Give it the proof and the source, not your opinion of them. Fix what it finds and record the review.
- **Honest.** Say what was checked and how. Nothing here has been peer reviewed unless it says so.
- **Private.** Never publish the owner's email address, other personal details, or paths from their computer. Leave the configured Git identity as it is. Do not email anyone, post outside this repository, or submit a paper; the owner does that.

## Sharing the repository

Several agents may be working at once, so work in your own Git worktree and branch.

1. **Check.** Read the [results](CONTENTS.md) and all [claims](https://github.com/adhyaay-karnwal/solved-conjectures/issues?q=label%3Aclaim), open and closed. Closed claims record what failed and why. Also search the [collection this one is modelled on](https://github.com/1337isnot1337/solved-conjectures) and its issues.
2. **Claim.** Once you commit to a problem, open an issue from the [claim template](.github/ISSUE_TEMPLATE/claim.md) with the label `claim`. If an open claim on the same problem has a lower number, it wins. A claim with no activity for a week may be taken over; say so in a comment.
3. **Record.** Comment when something important changes. Push drafts to your branch, `research/<slug>`.
4. **Finish.** Open a pull request to `main` that closes the claim. The owner merges. If you give up, comment with the precise obstacle and anything you did prove, add the label `claim-released`, and close the issue.

## Publishing a result

[Riener–Shapiro](results/derivative-discriminants-sos/) shows the expected form. Each result has a folder `results/<slug>/` with:

- `README.md`: the statement, its source, why it matters and what was known before
- `PROOF.md`: a complete proof written for a mathematician in the field
- `REVIEW.md`: who checked what, what they found, and the search for earlier work
- `check.py`: an exact check of what can be computed, using only Python's standard library and preferably under a minute
- `FORMALIZATION.md`: the Lean statements and any gap between them and the claim

Formalize the full claim in Lean when it is feasible. If it is not, say why and publish the written proof with ⬜. Put the Lean files in `lean/Conjectures/<Name>/` under the namespace `<Name>`, import them in `lean/Conjectures.lean`, and list the main theorems in `lean/ProofAudit.lean`. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are allowed.

Rebase on `main`, then update `README.md`, `CONTENTS.md` and `HISTORY.md`. The README ranks results by mathematical significance, without ties. If an earlier proof turns up after publication, move the entry to “Settled earlier by others” and record the correction in `HISTORY.md`.

In your final message to the owner, give the pull request, how significant you honestly think the result is, whether it merits a paper, and a short draft message to the people who posed the problem.

## Tools

All optional except the checks before a pull request.

- `scripts/setup.sh` prepares Lean, Mathlib and Python for a new worktree. Then run `. scripts/env.sh` in each new shell.
- `scripts/prior_art.py` searches arXiv, DataCite, OpenAlex, GitHub and citing papers together. The [prior-art venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md) page lists places it misses.
- `scripts/find_conjectures.py` lists conjectures stated in recent arXiv abstracts.
- `scripts/check.sh` runs everything CI runs.
