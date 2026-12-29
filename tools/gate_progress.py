#!/usr/bin/env python3
"""Progress page of the pedestal gate: open build/gate_progress.html in a browser.

  python3 tools/gate_progress.py LOG PID    # started by tools/verify_pedestals.sh; ends with process PID

LOG has the lines of the gate: "TITLE" when a step begins, "TITLE<tab>SECONDS<tab>PASS|FAIL" when it ends,
or only "TITLE<tab>0<tab>SKIP" (tools/step_memory.py).

[WHY] The page shows the state of the last second and keeps the text that is selected
in the browser. So it is not reloaded: it reads build/gate_progress.js every second (a script, because a
page opened as a file may not fetch other files) and changes only the parts that differ.
"""
import json
import os
import re
import sys
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILD = os.path.join(REPO, "build")
TIMES = os.path.join(BUILD, "gate_times.json")      # seconds of each step in the last complete run

PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Pedestal gate</title>
<style>
body { background: #0b0f19; color: #e5e7eb; font-family: system-ui, sans-serif; margin: 1.5rem 2rem; }
#frame { background: #1e293b; border-radius: 6px; height: 1.4rem; max-width: 50rem; overflow: hidden; }
#bar { background: #4ade80; height: 100%; width: 0; }
#bar.bad { background: #f87171; }
table { border-collapse: collapse; font-size: .9rem; margin-top: 1rem; }
td { padding: .15rem .8rem .15rem 0; }
td:nth-child(2) { text-align: right; }
.PASS td:last-child { color: #4ade80; } .FAIL td { color: #f87171; } .running td { color: #fbbf24; }
</style>
</head>
<body>
<h1 id="head">Pedestal gate</h1>
<div id="frame"><div id="bar"></div></div>
<p id="note"></p>
<table><tbody id="rows"></tbody></table>
<script>
const $ = id => document.getElementById(id);
const put = (node, text) => { if (node.textContent !== text) node.textContent = text; };
const clock = s => Math.floor(s / 60) + ":" + String(Math.floor(s % 60)).padStart(2, "0");
let ended = false;
function show(d) {
  ended = d.state !== "running";
  const now = ended ? d.written : Date.now() / 1000;
  put($("head"), "Pedestal gate: " + (ended ? d.state : d.percent + "%"));
  put(document.querySelector("title"), (ended ? d.state : d.percent + "%") + " pedestal gate");
  $("bar").style.width = d.percent + "%";
  $("bar").className = d.failed ? "bad" : "";
  put($("note"), d.done + " of " + d.total + " steps done, " + d.failed + " failed, " + clock(now - d.start) + " elapsed" +
    (ended ? "" : d.left === null ? "" : ", about " + clock(d.left) + " left") + ". " + d.basis);
  const rows = $("rows");
  d.steps.forEach((s, i) => {
    let row = rows.children[rows.children.length - 1 - i];      // newest first
    if (!row) { row = rows.insertRow(0); for (let k = 0; k < 3; k++) row.insertCell(); }
    if (row.className !== s.result) row.className = s.result;
    put(row.cells[0], s.title);
    put(row.cells[1], s.result === "running" ? clock(now - s.begin) : s.seconds + " s");
    put(row.cells[2], s.result);
  });
  while (rows.children.length > d.steps.length) rows.deleteRow(0);
}
function read() {
  const s = document.createElement("script");
  s.src = "gate_progress.js?" + Date.now();
  s.onload = s.onerror = () => s.remove();
  document.body.append(s);
}
read();
// after the end it looks less often, for the next run
let tick = 0;
setInterval(() => { if (!ended || ++tick % 5 === 0) read(); }, 1000);
</script>
</body>
</html>
"""


def write(path, text):
    with open(path + ".tmp", "w", encoding="utf-8") as f:
        f.write(text)
    os.replace(path + ".tmp", path)


def alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def main(log, pid):
    start = time.time()
    with open(os.path.join(REPO, "tools", "verify_pedestals.sh"), encoding="utf-8") as f:
        script = f.read()
    # the steps after these lines do not run in every mode
    if "--full" not in sys.argv:
        script = script.split('\nif [ "${MODE}" = "--full" ]')[0]
        if "--changed" not in sys.argv:
            script = script.split('\nif [ "${MODE}" != fast ]')[0]
    titles = re.findall(r'^\s*(?:slice|step(?:_always)?) "([^"]*)"', script, re.M)
    try:
        with open(TIMES, encoding="utf-8") as f:
            times = json.load(f)
    except (OSError, ValueError):
        times = {}
    begins = {}
    write(os.path.join(BUILD, "gate_progress.html"), PAGE)
    while True:
        running = alive(pid)
        now = time.time()
        steps = []
        with open(log, encoding="utf-8", errors="replace") as f:
            for line in f.read().splitlines():
                title, *rest = line.split("\t")
                if rest and rest[1] == "SKIP":      # it never began
                    steps.append({"title": title, "begin": now, "seconds": 0, "result": "SKIP"})
                elif rest:
                    # not always the last one: slices run several at a time
                    next(s for s in reversed(steps) if s["title"] == title).update(seconds=int(rest[0]), result=rest[1])
                else:
                    steps.append({"title": title, "begin": begins.setdefault(title, now), "seconds": 0,
                                  "result": "running" if running else "stopped"})
        ended = [s for s in steps if s["result"] in ("PASS", "FAIL", "SKIP")]
        failed = sum(s["result"] == "FAIL" for s in ended)
        seen = {s["title"] for s in steps}
        rest = [t for t in titles if t not in seen]
        complete = len(ended) == len(steps) and not rest
        known = {t: times.get(t, 5) for t in titles}
        current = [s for s in steps if s["result"] == "running"]
        left = sum(known[t] for t in rest) + sum(max(1, known.get(s["title"], 5) - (now - s["begin"])) for s in current)
        spent = now - start
        percent = min(99, int(100 * spent / (spent + left))) if running else 100 if complete else 100 * len(ended) // max(1, len(titles))
        state = "running" if running else "stopped" if not complete else "FAILED" if failed else "PASSED"
        write(os.path.join(BUILD, "gate_progress.js"), "show(" + json.dumps({
            "state": state, "percent": percent, "done": len(ended), "total": len(seen) + len(rest), "failed": failed,
            "start": start, "written": now, "left": left if times else None, "steps": steps,
            "basis": "The bar uses the step times of the last complete run." if times
                     else "No earlier run was timed, so the bar is a rough guess."}) + ");\n")
        if not running:
            if complete:
                write(TIMES, json.dumps(times | {s["title"]: s["seconds"] for s in steps if s["result"] != "SKIP"}, indent=1))
            return
        time.sleep(1)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))
