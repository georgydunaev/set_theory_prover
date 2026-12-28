#!/usr/bin/env python3
"""The page costs/index.html of the site: what the development costs, in five tables of at most ten rows.

    python3 tools/cost_page.py SITE [--days N]     # N = 14: how far back the runs and commits are counted

Nothing is measured for the page. The gate and the export write one line for each operation (tools/step_memory.py), the
site's git history has one commit for each published render, PDF build and certificate, and the shares of tokens and
credits are in docs/reference/token_shares.tsv. The figures are rough: the page is for finding what to make cheaper.
"""
from collections import defaultdict
from datetime import datetime, timedelta, timezone
import html
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import step_memory

REPO = Path(__file__).resolve().parents[1]
SHARES = REPO / "docs/reference/token_shares.tsv"
ROWS = 10
WORTH = 60    # seconds: an operation that took less in all is no row of the most repeated ones
# The first lines of the commits that the scripts make in the site repository, and the operation each stands for.
COMMITS = [(r"Regenerate site from", "site run: commit of the remaining files"),
           (r"Regenerate (\w+) from", r"publish the pages of \1"),
           (r"PDFs rebuilt: ?(\w+)", r"publish PDFs: \1"),
           (r"Pedestal pass certificate", "publish the pass certificate")]


def git(folder, *arguments):
    return subprocess.run(["git", "-C", str(folder), *arguments], capture_output=True, text=True, check=True).stdout


def size(count):
    return f"{count / 1e6:.0f} MB" if count >= 9.5e6 else f"{count / 1e6:.1f} MB"


def duration(seconds):
    return f"{seconds / 60:.0f} min" if seconds >= 570 else f"{seconds / 60:.1f} min" if seconds >= 60 else f"{seconds:.0f} s"


def history(repository):
    """The bytes of the git history; of a shallow clone (a cloud thread has one) what GitHub says of the repository."""
    if git(repository, "rev-parse", "--is-shallow-repository").strip() == "true":
        name = re.search(r"[^/:]+/[^/]+?(?=(\.git)?/?$)", git(repository, "remote", "get-url", "origin").strip()).group()
        asked = subprocess.run(["gh", "api", f"repos/{name}", "--jq", ".size"], capture_output=True, text=True)
        if asked.returncode == 0:
            return 1024 * int(asked.stdout)
    packed = dict(line.split(": ") for line in git(repository, "count-objects", "-v").splitlines())
    return 1024 * (int(packed["size"]) + int(packed["size-pack"]))


def disk(site):
    """The tracked files of each repository by their first folder, and what git keeps of the history."""
    sizes = defaultdict(int)
    for repository in (REPO, REPO.parent / "foundations", site):
        if not (repository / ".git").exists():
            continue
        name = "site" if repository == site else repository.name
        for line in git(repository, "ls-tree", "-r", "-l", "HEAD").splitlines():
            facts, path = line.split("\t", 1)
            count = facts.split()[3]
            if count != "-":
                top = path.split("/")[0]
                sizes[f"{name}: {top}/" if "/" in path else f"{name}: files outside folders"] += int(count)
        sizes[f"{name}: git history"] += history(repository)
    return [(name, size(count)) for name, count in sorted(sizes.items(), key=lambda item: -item[1])[:ROWS]]


def operations(since):
    """(date, mode, name, seconds) of each operation that ran since then."""
    found = []
    for file in sorted(step_memory.operations_folder().glob("*.tsv")):
        for line in file.read_text(encoding="utf-8").splitlines():
            date, _, mode, name, seconds, result = line.split("\t")
            # [WHY] Steps 5j and 7 are the sums of the test files, which have lines of their own.
            if datetime.fromisoformat(date) >= since and result != "SKIP" and not name.startswith(("5j. ", "7. ")):
                found.append((date, mode, re.sub(r" \([^()]*#\d+[^()]*\)$", "", name), float(seconds)))
    return found


def slowest(ran):
    times = defaultdict(list)
    for _, _, name, seconds in ran:
        times[name].append(seconds)
    order = sorted(times.items(), key=lambda item: -sum(item[1]))[:ROWS]
    return [(name, duration(sum(all_)), str(len(all_)), duration(sum(all_) / len(all_))) for name, all_ in order]


def repeated(ran, site, since):
    counts, times = defaultdict(int), defaultdict(float)
    for _, _, name, seconds in ran:
        counts[name] += 1
        times[name] += seconds
    # [WHY] The quickest steps run every time and would fill the table, but there is nothing to save in them.
    counts = defaultdict(int, {name: count for name, count in counts.items() if times[name] >= WORTH})
    for subject in git(site, "log", f"--since={since.isoformat()}", "--format=%s").splitlines():
        for pattern, name in COMMITS:
            match = re.match(pattern, subject)
            if match:
                counts[match.expand(name)] += 1
                break
    return [(name, str(count)) for name, count in sorted(counts.items(), key=lambda item: (-item[1], item[0]))[:ROWS]]


def shares():
    """The date of the figures, and the rows of the kinds "tokens" and "credits"."""
    rows, date = {"tokens": [], "credits": []}, ""
    for line in SHARES.read_text(encoding="utf-8").splitlines():
        if line.startswith("# date: "):
            date = line[len("# date: "):]
        elif line and not line.startswith("#"):
            kind, name, percent = line.split("\t")
            rows[kind].append((name, float(percent)))
    top = {kind: [(name, f"{percent:.1f} %") for name, percent in sorted(all_, key=lambda row: -row[1])[:ROWS]]
           for kind, all_ in rows.items()}
    return date, top


def full_runs(ran):
    """The reasons of the full runs, each once for its run."""
    return sorted({(date[:10], mode[mode.index("(") + 1:-1]) for date, mode, _, _ in ran if mode.startswith("--full (")})


def table(title, note, heads, rows):
    cell = lambda tag, i, text: f'<{tag}{" class=number" if i else ""}>{html.escape(text)}</{tag}>'
    lines = [f'  <div class="card"><h2>{html.escape(title)}</h2>', f"    <p>{note}</p>"]
    if rows:
        lines += ["    <table>", "      <tr>" + "".join(cell("th", i, h) for i, h in enumerate(heads)) + "</tr>"]
        lines += ["      <tr>" + "".join(cell("td", i, c) for i, c in enumerate(row)) + "</tr>" for row in rows]
        lines += ["    </table>"]
    else:
        lines += ["    <p>Nothing was recorded in this time.</p>"]
    return "\n".join(lines) + "</div>"


def page(site, days, now):
    since = now - timedelta(days=days)
    ran = operations(since)
    counted, top = shares()
    span = f"{since:%Y-%m-%d} to {now:%Y-%m-%d}"
    tables = [
        table("Space on disk", "The published files by folder, and the history that git keeps.", ("Folder", "Size"), disk(site)),
        table("Time taken", f"Check steps, test files and page renders, {span}, by their total time.",
              ("Operation", "Total", "Runs", "Per run"), slowest(ran)),
        table("Most repeated operations", f"The publications, and the operations that took a minute or more in all, {span}.", ("Operation", "Times"),
              repeated(ran, site, since)),
        table("Tokens", f"Share of the estimated cost of all finished threads by kind of use, {counted}.",
              ("Thread and kind of use", "Share"), top["tokens"]),
        table("Cloud credits", f"The same shares by thread, {counted}. The cloud machines have no price of their own; credits "
              "are spent on tokens.", ("Thread", "Share"), top["credits"])]
    runs = "".join(f"<li>{day}: {html.escape(reason)}</li>" for day, reason in full_runs(ran))
    if runs:
        tables.append(f'  <div class="card"><h2>Full runs</h2>\n    <p>Why each full check of these days ran.</p>\n    <ul>{runs}</ul></div>')
    body = "\n".join(tables)
    return f"""<!DOCTYPE html>
<!-- Generated by set_theory_prover/tools/cost_page.py; do not edit. Regenerate: python3 tools/cost_page.py SITE -->
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>Costs of the development — Obelisk Proof Assistant</title>
  <meta name="description" content="What the development of Obelisk costs: space on disk, time, repeated operations, tokens and cloud credits.">
  <link rel="canonical" href="https://obeliskproofassistant.github.io/costs/index.html">
  <link rel="icon" type="image/x-icon" href="../myfavicon.ico">
  <link rel="stylesheet" href="../css/section_pages.css">
</head>
<body>
<main>
  <nav><a href="../index.html">Obelisk home</a></nav>
  <h1>Costs of the development</h1>
  <p class="lead">Written on {now:%Y-%m-%d}. The figures are rough. Each table has at most {ROWS} rows, the largest first.</p>
{body}
</main>
</body>
</html>
"""


def main():
    arguments = sys.argv[1:]
    days = 14
    if "--days" in arguments:
        at = arguments.index("--days")
        days = int(arguments[at + 1])
        del arguments[at:at + 2]
    if len(arguments) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    site = Path(arguments[0]).resolve()
    step_memory.write(site / "costs/index.html", page(site, days, datetime.now(timezone.utc)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
