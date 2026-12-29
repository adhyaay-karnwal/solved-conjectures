#!/usr/bin/env python3
"""Check that the pages agree with each other, links resolve, and nothing private is published.

With --axioms FILE, check the output of ProofAudit.lean instead.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STATUS = "✅🟡⬜"
errors = []


def check_axioms(path):
    wanted = re.findall(r"^#print axioms (\S+)", (ROOT / "lean/ProofAudit.lean").read_text(), re.M)
    text = Path(path).read_text()
    for name in wanted:
        quoted = "'" + re.escape(name) + "'"
        if re.search(quoted + r" does not depend on any axioms", text):
            continue
        found = re.search(quoted + r" depends on axioms:\s*\[([^\]]*)\]", text)
        if not found:
            errors.append(f"no axiom report for {name}")
        elif extra := {a.strip() for a in found[1].split(",")} - ALLOWED:
            errors.append(f"{name} uses {sorted(extra)}")
    imports = (ROOT / "lean/Conjectures.lean").read_text()
    for folder in sorted((ROOT / "lean/Conjectures").iterdir()):
        if folder.is_dir():
            if f"import Conjectures.{folder.name}." not in imports:
                errors.append(f"lean/Conjectures.lean does not import {folder.name}")
            if not any(name.startswith(folder.name + ".") for name in wanted):
                errors.append(f"ProofAudit.lean does not cover {folder.name}")
    if not wanted:
        errors.append("ProofAudit.lean lists no theorems")


def check_results():
    readme = (ROOT / "README.md").read_text()
    contents = (ROOT / "CONTENTS.md").read_text()
    rows = re.findall(rf"^\| \*\*(\d+)\.\*\* \[.*\]\(results/([^/)]+)/\) \| ([{STATUS}]) \|$", readme, re.M)
    if [int(rank) for rank, _, _ in rows] != list(range(1, len(rows) + 1)):
        errors.append("README ranks are not 1, 2, 3, ...")
    earlier = re.findall(rf"^\| \[.*?\]\(results/([^/)]+)/\) \| .+ \| ([{STATUS}]) \|$", readme, re.M)
    folders = sorted(p.name for p in (ROOT / "results").iterdir() if p.is_dir())
    if sorted([slug for _, slug, _ in rows] + [slug for slug, _ in earlier]) != folders:
        errors.append("README tables and results/ folders differ")
    for slug, mark in [row[1:] for row in rows] + earlier:
        need = ["README.md", "PROOF.md", "REVIEW.md", "check.py"] + ["FORMALIZATION.md"] * (mark != "⬜")
        errors.extend(f"results/{slug}/{f} is missing" for f in need if not (ROOT / "results" / slug / f).exists())
        entry = [line for line in contents.splitlines() if line.startswith("|") and f"(results/{slug}/)" in line]
        if len(entry) != 1 or mark not in entry[0]:
            errors.append(f"CONTENTS.md needs one entry for {slug} with status {mark}")
    marks = [mark for _, _, mark in rows]
    counts = re.search(r"of the (\d+) ranked results?:\*\* ✅ (\d+) verified · 🟡 (\d+) partial · ⬜ (\d+) none", readme)
    if not counts or [int(c) for c in counts.groups()] != [len(marks)] + [marks.count(m) for m in STATUS]:
        errors.append("README status totals do not match the table")


def check_files():
    listed = subprocess.run(["git", "ls-files", "-co", "--exclude-standard"], cwd=ROOT, text=True, capture_output=True, check=True)
    for name in listed.stdout.splitlines():
        path = ROOT / name
        if not path.is_file():
            continue
        try:
            text = path.read_text()
        except UnicodeDecodeError:
            continue
        for email in re.findall(r"[\w.+-]+@[\w-]+(?:\.[\w-]+)*\.[A-Za-z]{2,}\b", text):
            if not email.endswith(("users.noreply.github.com", "@anthropic.com")):
                errors.append(f"{name}: email address {email}")
        if re.search(r"/(?:Users|home)/[A-Za-z]\w*/", text):
            errors.append(f"{name}: path from a personal computer")
        if path.suffix == ".md":
            for link in re.findall(r"\]\(([^)\s]+)\)", re.sub(r"```.*?```", "", text, flags=re.S)):
                target = link.split("#")[0]
                if target and not re.match(r"[a-z]+:", target) and not (path.parent / target).exists():
                    errors.append(f"{name}: broken link {link}")


def check_identity():
    run = subprocess.run(["git", "config", "user.email"], cwd=ROOT, text=True, capture_output=True)
    if run.stdout.strip() and not run.stdout.strip().endswith("users.noreply.github.com"):
        errors.append("commits would publish a private email address; set user.email to your GitHub noreply address")


if sys.argv[1:2] == ["--axioms"]:
    check_axioms(sys.argv[2])
else:
    check_results()
    check_files()
    check_identity()
for error in errors:
    print("error:", error)
if errors:
    sys.exit(1)
print("ok")
