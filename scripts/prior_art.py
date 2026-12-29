#!/usr/bin/env python3
"""Search several places at once for earlier work on a problem.

  python3 scripts/prior_art.py --source 2605.25743 "discriminant derivative sum of squares" "Riener Shapiro"

Each quoted argument is one search. --source also lists papers citing that arXiv paper and
GitHub files, issues and pull requests that mention its number.
Finding nothing here does not show that a problem is open: read the web, citing papers and surveys too.
"""
import argparse
import json
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor

ATOM = {"a": "http://www.w3.org/2005/Atom"}


def get(url, **params):
    url += "?" + urllib.parse.urlencode(params)
    for attempt in range(4):
        try:
            request = urllib.request.Request(url, headers={"User-Agent": "prior-art-search/1.0"})
            return urllib.request.urlopen(request, timeout=30).read()
        except urllib.error.HTTPError as error:
            if error.code not in (429, 500, 502, 503) or attempt == 3:
                raise
            time.sleep(4 * (attempt + 1))


def arxiv(queries):
    for query in queries:
        words = " AND ".join(f"all:{word}" for word in query.split())
        feed = ET.fromstring(get("https://export.arxiv.org/api/query", search_query=words, max_results=15,
                                 sortBy="submittedDate", sortOrder="descending"))
        for entry in feed.findall("a:entry", ATOM):
            title = " ".join(entry.find("a:title", ATOM).text.split())
            yield entry.find("a:published", ATOM).text[:10], title, entry.find("a:id", ATOM).text
        time.sleep(3)


def datacite(queries):
    for query in queries:
        words = " AND ".join(query.split())
        found = json.loads(get("https://api.datacite.org/dois", query=words, sort="relevance", **{"page[size]": 15}))
        for item in found["data"]:
            fields = item["attributes"]
            title = (fields.get("titles") or [{}])[0].get("title") or "(untitled)"
            yield fields["created"][:10], title, "https://doi.org/" + fields["doi"]


def openalex(queries):
    for query in queries:
        found = json.loads(get("https://api.openalex.org/works", search=query, per_page=15))
        for work in found["results"]:
            yield work.get("publication_date") or "?", work.get("title") or "(untitled)", work.get("doi") or work["id"]


def github(queries):
    for query in queries:
        for kind, fields in (("issues", "createdAt,title,url"), ("prs", "createdAt,title,url"),
                             ("repos", "createdAt,fullName,url")):
            run = subprocess.run(["gh", "search", kind, *query.split(), "--limit", "10", "--json", fields],
                                 capture_output=True, text=True)
            if run.returncode:
                raise RuntimeError(run.stderr.strip())
            for item in json.loads(run.stdout):
                yield item["createdAt"][:10], item.get("title") or item["fullName"], item["url"]


def mentions(source):
    number = source.split("v")[0]
    for kind, fields in (("issues", "repository,title,url"), ("prs", "repository,title,url"), ("code", "repository,path,url")):
        for attempt in range(3):  # code search often fails for a moment
            run = subprocess.run(["gh", "search", kind, number, "--limit", "30", "--json", fields], capture_output=True, text=True)
            if run.returncode == 0:
                break
            time.sleep(5 * attempt)
        if run.returncode:
            raise RuntimeError(run.stderr.strip())
        for item in json.loads(run.stdout):
            name = item["repository"]["nameWithOwner"]
            yield kind, f"{name}: {item.get('path') or item['title']}", item["url"]


def citing(source):
    paper = "doi:10.48550/arxiv." + source.split("v")[0]
    work = json.loads(get("https://api.openalex.org/works/" + paper))
    found = json.loads(get("https://api.openalex.org/works", filter="cites:" + work["id"].split("/")[-1],
                           sort="publication_date:desc", per_page=100))
    for item in found["results"]:
        yield item.get("publication_date") or "?", item.get("title") or "(untitled)", item.get("doi") or item["id"]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("queries", nargs="*")
    parser.add_argument("--source", help="arXiv id of the paper that states the problem")
    args = parser.parse_args()
    if not args.queries and not args.source:
        parser.error("give a search or --source")
    jobs = {f.__name__: (f, args.queries) for f in (arxiv, datacite, openalex, github) if args.queries}
    if args.source:
        jobs["citing papers"] = (citing, args.source)
        jobs["GitHub mentions of the source"] = (mentions, args.source)

    def run(job):
        rows, failure = {}, None
        try:
            for date, title, url in job[0](job[1]):
                rows[url] = (date, title)
        except Exception as error:
            failure = error
        return rows, failure

    with ThreadPoolExecutor() as pool:
        for name, (rows, failure) in zip(jobs, pool.map(run, jobs.values())):
            print(f"\n== {name}: {len(rows)} found" + (f"; SEARCH INCOMPLETE: {failure}" if failure else ""))
            for url, (date, title) in sorted(rows.items(), key=lambda row: row[1][0], reverse=True):
                print(f"{date}  {title[:110]}  {url}")


main()
