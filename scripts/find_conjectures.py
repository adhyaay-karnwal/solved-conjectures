#!/usr/bin/env python3
"""List sentences from recent arXiv abstracts that state a conjecture or open problem.

  python3 scripts/find_conjectures.py math.CO math.AG --pages 3

One source of ideas among many. It favours new and narrow questions; for older and better known
ones use surveys, problem lists and the introductions of papers that made partial progress.
"""
import argparse
import re
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

ATOM = {"a": "http://www.w3.org/2005/Atom"}
SIGNS = r"\bwe (also |then |further )?(conjecture|pose|ask)\b|conclude with|open (problem|question)s?\b|remains open"

parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("categories", nargs="+", help="arXiv classes such as math.CO")
parser.add_argument("--pages", type=int, default=1, help="pages of 100 abstracts per class (default 1)")
args = parser.parse_args()

seen = set()
for category in args.categories:
    for page in range(args.pages):
        query = f'cat:{category} AND (abs:"we conjecture" OR abs:"we ask" OR abs:"open problem" OR abs:"open question" OR abs:"remains open")'
        url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode(dict(
            search_query=query, start=100 * page, max_results=100, sortBy="submittedDate", sortOrder="descending"))
        feed = ET.fromstring(urllib.request.urlopen(url, timeout=60).read())
        for entry in feed.findall("a:entry", ATOM):
            paper = entry.find("a:id", ATOM).text.split("/abs/")[-1]
            if paper in seen:
                continue
            seen.add(paper)
            title, abstract = (" ".join(entry.find(f"a:{f}", ATOM).text.split()) for f in ("title", "summary"))
            hits = [s for s in re.split(r"(?<=[.?!])\s+", abstract) if re.search(SIGNS, s, re.I)]
            if hits:
                print(f"[{paper}] {title}\n    {' '.join(hits)[:500]}")
        time.sleep(3)
