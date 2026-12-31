#!/usr/bin/env python3
"""set_theory_prover/tools/run_progress.py -- progress page of a detached site run.

    python3 tools/run_progress.py RUN_DIR          # render RUN_DIR/progress.{html,txt,json}
    python3 tools/run_progress.py --latest         # the run named in testing/runs/LATEST
    python3 tools/run_progress.py --index          # only testing/runs.html (list of all runs)
    python3 tools/run_progress.py --gate-failure RUN_DIR   # print the failed steps of the gate, or why it failed without one

Reads RUN_DIR/status.txt, log.txt and gate.log (written by tools/regen_site_detached.sh) and writes
  RUN_DIR/progress.html  (refreshes itself every 5 s; bars, steps, last log lines)
  RUN_DIR/progress.txt   (one line: percent, phase, ETA; shown by --status)
  RUN_DIR/progress.json  (first time each step was seen, for durations)
and copies the page to testing/progress.html (always the newest rendered run).
Every page has a selector of all runs (newest first), and testing/runs.html lists them all;
a finished run's page lists only the runs known when it was rendered, runs.html is current.

[WHY] A run takes 20-35 min; status.txt alone does not show whether it
progresses or hangs. The worker calls this every 5 s (a few ms each); no Poly/ML involved.
Percent: steps finished / steps of the newest earlier passing run of the same mode (its
progress.json, when present, weights the steps by their durations and gives an ETA).
"""
import html
import json
import os
import re
import sys
import time

try:
    from workspace_paths import run_workspace
    WS = run_workspace()
except ImportError:    # the copy in the folder of a run; its worker sets OBELISK_WS
    WS = os.environ.get("OBELISK_WS", "/botworkspace")
RUNS = os.path.join(WS, "testing", "runs")
PHASES = ["sync", "export", "checks", "commit", "gate", "links"]   # site run (publish first)
PDF_PHASES = ["sync", "build", "commit"]                   # PDF lane (*-pdf runs)
STEP_RE = re.compile(r"^(\d+[a-z0-9]*)\. (.*?)\s*(?:\b\d+s\s+)?(PASS|FAIL)\s*$")   # "  23s PASS" since 2026-12-05


def read(path, default=""):
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            return f.read()
    except OSError:
        return default


def steps_of(log):
    """[(id, title, result or None)] in order; a step line without result is running."""
    out = []
    for line in log.splitlines():
        m = STEP_RE.match(line.rstrip("\n"))
        if m:
            out.append((m.group(1), m.group(2).strip(), m.group(3)))
        elif re.match(r"^\d+[a-z0-9]*\. \S", line) and not line.startswith(" "):
            sid = line.split(".", 1)[0]
            out.append((sid, line.split(". ", 1)[1].strip(), None))
    return out


def gate_log(run):
    """What the gate printed. [WHY] It has a file of its own: a step prints its name first and its result later, and in
    one file with the export, which runs beside it, other lines came between them and the name was lost (#8529)."""
    path = os.path.join(run, "gate.log")
    return read(path if os.path.exists(path) else os.path.join(run, "log.txt"))   # runs before gate.log


def gate_failure(run):
    """The failed steps ("5j 7"), or the reason when no step failed."""
    log = gate_log(run)
    failed = [sid for sid, _, result in steps_of(log) if result == "FAIL"]
    if failed:
        return " ".join(failed)
    lines = [line.strip() for line in log.splitlines() if line.strip()]
    reasons = [line for line in lines if line.startswith("Pedestal gate: ")]
    return "no step failed; " + (reasons or lines or ["the gate printed nothing"])[-1]


def phase_of(status, phases):
    s = status.lower()
    if s.startswith(("pass", "fail", "skip", "cancel", "published", "died")):
        return "done"
    if s.startswith("running gate"):
        return "gate" if "gate" in phases else "build"
    for p in phases:
        if p in s:
            return p
    return "waiting"


def mode_of(run):
    if run.rstrip("/").endswith("-pdf"):
        return "pdf"
    log = read(os.path.join(run, "log.txt"))
    if "--full" in read(os.path.join(run, "status.txt")) or "(--full)" in log:
        return "--full"
    return "fast"


def reference(run, mode):
    """The newest earlier passing run of the same mode (directory), or None."""
    best = None
    for line in read(os.path.join(RUNS, "history.log")).splitlines():
        parts = line.split()
        if len(parts) >= 5 and parts[2] == mode and parts[3] == "PASS":
            d = parts[-1]
            if os.path.isdir(d) and os.path.basename(d) < os.path.basename(run):
                best = d
    return best


RUN_RE = re.compile(r"^(\d{8})-(\d{6})(-pdf)?$")


def all_runs():
    """[(name, kind, status)] of every run directory, newest first.
    [WHY] The progress page showed only the newest run; earlier runs
    (a failed gate, a stopped export) must stay one click away."""
    out = []
    try:
        names = os.listdir(RUNS)
    except OSError:
        names = []
    for n in names:
        m = RUN_RE.match(n)
        if m and os.path.isdir(os.path.join(RUNS, n)):
            st = read(os.path.join(RUNS, n, "status.txt")).strip().splitlines()
            out.append((n, "pdf" if m.group(3) else "site", st[0] if st else "?"))
    out.sort(key=lambda r: r[0], reverse=True)
    return out


def run_label(name, kind, status):
    m = RUN_RE.match(name)
    when = "%s-%s %s:%s" % (m.group(1)[4:6], m.group(1)[6:8], m.group(2)[0:2], m.group(2)[2:4])
    short = status if len(status) <= 90 else status[:87] + "..."
    return "%s  %-4s  %s" % (when, kind, short)


def status_class(status):
    s = status.lower()
    if "fail" in s or s.startswith(("died", "cancel")):
        return "fail"
    if s.startswith(("pass", "skip")):
        return "pass"
    if s.startswith("published"):
        return "pass"
    return "run"


def nav_html(current, prefix, newest_href, index_href):
    """Run selector. prefix: path from the page to testing/runs/ ("runs/" or "../")."""
    opts = ['<option value="%s">newest run (this page follows it)</option>' % html.escape(newest_href)]
    for name, kind, status in all_runs():
        opts.append('<option value="%s"%s>%s</option>' % (
            html.escape(prefix + name + "/progress.html"),
            " selected" if name == current else "",
            html.escape(run_label(name, kind, status))))
    return ('<div class="runs">Run: <select onchange="location.href=this.value">%s</select> '
            '<a href="%s">all runs</a></div>' % ("".join(opts), html.escape(index_href)))


def write_index():
    """testing/runs.html: every run, newest first, with its status and page."""
    rows = []
    for name, kind, status in all_runs():
        rows.append('<tr class="%s"><td><a href="runs/%s/progress.html">%s</a></td><td>%s</td><td>%s</td></tr>' % (
            status_class(status), html.escape(name), html.escape(name), kind, html.escape(status)))
    page = """<!DOCTYPE html><html lang="en"><head><meta charset="utf-8">
<meta http-equiv="refresh" content="15"><title>Detached runs</title><style>
body{background:#0b0f19;color:#e5e7eb;font-family:system-ui,sans-serif;margin:1.2rem 2rem}
h1{font-size:1.3rem} a{color:#38bdf8} table{border-collapse:collapse;font-size:.85rem}
td{padding:.15rem .6rem;border-bottom:1px solid #1e293b;vertical-align:top}
tr.fail td:nth-child(3){color:#f87171} tr.pass td:nth-child(3){color:#4ade80} tr.run td:nth-child(3){color:#fbbf24}
</style></head><body><h1>Detached runs (newest first)</h1>
<p><a href="progress.html">newest site run</a> &middot; <a href="progress_pdf.html">newest PDF run</a> &middot; rendered %s</p>
<table><tr><th>run</th><th>kind</th><th>status</th></tr>%s</table></body></html>
""" % (time.strftime("%H:%M:%S"), "".join(rows))
    out = os.path.join(WS, "testing", "runs.html")
    with open(out + ".tmp", "w", encoding="utf-8") as f:
        f.write(page)
    os.replace(out + ".tmp", out)


def bar(pct, cls=""):
    pct = max(0, min(100, pct))
    return ('<div class="bar %s"><div style="width:%.1f%%"></div><span>%.0f%%</span></div>'
            % (cls, pct, pct))


def render(run):
    now = time.time()
    status = read(os.path.join(run, "status.txt")).strip() or "?"
    log = read(os.path.join(run, "log.txt"))
    mode = mode_of(run)
    phases = PDF_PHASES if mode == "pdf" else PHASES
    phase = phase_of(status, phases)
    gate = gate_log(run)
    steps = steps_of(gate)
    pj = os.path.join(run, "progress.json")
    state = json.loads(read(pj, "{}") or "{}")
    if "start" not in state:
        try:   # worker.sh is copied into the run directory once, at the start
            state["start"] = os.path.getmtime(os.path.join(run, "worker.sh"))
        except OSError:
            state["start"] = now
    if "seen" not in state and phase == "done":
        state["post_hoc"] = True   # rendered after the end: no real step times
    seen = state.setdefault("seen", {})
    phases_seen = state.setdefault("phases", {})
    for sid, _, _ in steps:
        seen.setdefault(sid, now)
    phases_seen.setdefault(phase, now)
    if phase == "done":
        state.setdefault("end", now)
    with open(pj + ".tmp", "w") as f:
        json.dump(state, f)
    os.replace(pj + ".tmp", pj)

    # durations of this run's steps (time until the next step was first seen)
    order = [s[0] for s in steps]

    def durations(st, ids, end):
        d = {}
        for i, sid in enumerate(ids):
            t0 = st.get("seen", {}).get(sid)
            if t0 is None:
                continue
            t1 = st.get("seen", {}).get(ids[i + 1]) if i + 1 < len(ids) else end
            if t1:
                d[sid] = max(0.0, t1 - t0)
        return d

    ref = reference(run, mode)
    ref_ids, ref_dur, ref_title = [], {}, {}
    if ref:
        # [WHY] Parse the reference log once: it can be tens of MB, and parsing it again for
        # every step not yet reached made one render take ~30 s and hung --status (2026-12-16).
        ref_steps = steps_of(gate_log(ref))
        ref_ids = [s[0] for s in ref_steps]
        ref_title = {i: t for i, t, _ in reversed(ref_steps)}
        rst = json.loads(read(os.path.join(ref, "progress.json"), "{}") or "{}")
        # the gate ended at the export (old order), or at the check of the links or the end of the run (publish first)
        last_seen = max(rst.get("seen", {}).values() or [0])
        ref_end = rst.get("phases", {}).get("export")
        if not ref_end or ref_end < last_seen:
            ref_end = rst.get("phases", {}).get("links") or rst.get("end")
        if rst and not rst.get("post_hoc"):
            ref_dur = durations(rst, ref_ids, ref_end)
            if sum(ref_dur.values()) < 60:
                ref_dur = {}
    total_ids = ref_ids or order
    done_ids = {sid for sid, _, r in steps if r}
    if ref_dur and len(ref_dur) >= len(ref_ids) // 2:
        w = {sid: ref_dur.get(sid, 1.0) for sid in total_ids}
        tot = sum(w.values()) or 1.0
        gate_pct = 100.0 * sum(w[s] for s in total_ids if s in done_ids) / tot
        remaining = sum(w[s] for s in total_ids if s not in done_ids)
    else:
        gate_pct = 100.0 * len(done_ids & set(total_ids)) / max(1, len(total_ids))
        remaining = None
    phase_idx = {"waiting": -1, "done": len(phases)}
    phase_idx.update({p: i for i, p in enumerate(phases)})
    k = phase_idx[phase]
    # overall: site run export 25 %, checks 3 %, commit 2 %, gate 65 %, links 5 %; PDF lane 5/85/10 %
    weights = {"sync": 0, "export": 25, "checks": 3, "commit": 2, "gate": 65, "links": 5, "build": 85}
    if mode == "pdf":
        weights.update(sync=5, commit=10)
    overall = float(sum(weights[p] for p in phases[:max(k, 0)]))
    if phase == "gate":
        overall += weights["gate"] * gate_pct / 100.0
    if phase == "done":
        overall = 100.0
    elapsed = (state.get("end") or now) - state["start"]
    eta = ""
    if remaining is not None and phase == "gate":
        eta = " ETA gate %d min" % round(remaining / 60)
    fails = [(sid, t) for sid, t, r in steps if r == "FAIL"]
    running = [(sid, t) for sid, t, r in steps if r is None]
    line = "%3.0f%%  %s  elapsed %d min%s%s" % (
        overall, status, elapsed // 60, eta,
        ("  FAIL: " + ", ".join(s for s, _ in fails)) if fails else "")
    with open(os.path.join(run, "progress.txt"), "w") as f:
        f.write(line + "\n")

    rows = []
    mydur = durations(state, order, None)
    present = {s[0]: s for s in steps}
    for sid in (total_ids + [s for s in order if s not in total_ids]):
        _, title, res = present.get(sid, (sid, "", None))
        if sid not in present:
            title = ref_title.get(sid, "")
            cls, txt = "todo", ""
        elif res == "PASS":
            cls, txt = "pass", "PASS"
        elif res == "FAIL":
            cls, txt = "fail", "FAIL"
        else:
            cls, txt = "run", "running"
        d = mydur.get(sid)
        if cls == "run":
            d = now - seen.get(sid, now)
        rd = ref_dur.get(sid)
        pct = 100.0 if cls in ("pass", "fail") else (min(99.0, 100.0 * d / rd) if (cls == "run" and rd) else 0.0)
        rows.append('<tr class="%s"><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>' % (
            cls, html.escape(sid), html.escape(title), txt,
            ("%d s" % d) if d is not None else "", bar(pct, "small")))
    tail = log.splitlines()[-150:]
    if gate != log:
        tail += ["", "== gate.log"] + gate.splitlines()[-150:]
    tail_html = "\n".join(('<span class="f">%s</span>' if "FAIL" in l else "%s") % html.escape(l) for l in tail)
    refresh = '' if phase == "done" else '<meta http-equiv="refresh" content="5">'
    page = """<!DOCTYPE html><html lang="en"><head><meta charset="utf-8">%s
<title>%.0f%% %s</title><style>
body{background:#0b0f19;color:#e5e7eb;font-family:system-ui,sans-serif;margin:1.2rem 2rem}
h1{font-size:1.3rem;margin:0 0 .4rem} .meta{color:#94a3b8;font-size:.9rem;margin-bottom:1rem}
.bar{position:relative;background:#1e293b;border-radius:6px;height:22px;margin:.3rem 0 1rem}
.bar div{background:linear-gradient(90deg,#2563eb,#22c55e);height:100%%;border-radius:6px}
.bar span{position:absolute;left:50%%;top:2px;transform:translateX(-50%%);font-size:.8rem}
.bar.small{height:10px;width:140px;margin:0} .bar.small span{display:none}
.phases span{display:inline-block;padding:.2rem .6rem;margin-right:.3rem;border-radius:4px;background:#1e293b;color:#64748b}
.phases span.done{background:#14532d;color:#bbf7d0} .phases span.cur{background:#1d4ed8;color:#fff}
table{border-collapse:collapse;font-size:.85rem} td{padding:.15rem .6rem;border-bottom:1px solid #1e293b}
tr.pass td:nth-child(3){color:#4ade80} tr.fail td{color:#f87171;font-weight:700}
tr.run td{color:#fbbf24} tr.todo td{color:#64748b}
pre{background:#000;color:#d4d4d4;padding:.8rem;border-radius:6px;font-size:.78rem;white-space:pre-wrap}
pre .f{color:#f87171;font-weight:700}
.runs{margin-bottom:.8rem;font-size:.85rem} .runs select{background:#1e293b;color:#e5e7eb;border:1px solid #334155;font-family:monospace;max-width:100%%}
.runs a{color:#38bdf8;margin-left:.6rem}
</style></head><body>
<!--RUNNAV-->
<h1>Detached run %s (%s)</h1>
<div class="meta">%s &middot; elapsed %d min%s &middot; reference: %s &middot; rendered %s</div>
%s<div class="phases">%s</div><h2 style="font-size:1rem">Gate steps</h2>%s
<table>%s</table><h2 style="font-size:1rem">Log and gate log (last 150 lines of each)</h2><pre>%s</pre></body></html>
""" % (refresh, overall, html.escape(status), html.escape(os.path.basename(run)), mode,
       html.escape(status) + ("" if mode == "pdf" else (" &middot; <b>published</b>" if ("published" in status.lower() or status.startswith("PASS")) else "")), elapsed // 60, html.escape(eta), html.escape(os.path.basename(ref) if ref else "none"),
       time.strftime("%H:%M:%S"), bar(overall),
       "".join('<span class="%s">%s</span>' % ("done" if phase_idx[p] < k else ("cur" if phase_idx[p] == k else ""), p)
               for p in phases),
       bar(gate_pct), "".join(rows), tail_html)
    name = os.path.basename(run.rstrip("/"))
    latest_name = "progress_pdf.html" if mode == "pdf" else "progress.html"
    own = page.replace("<!--RUNNAV-->", nav_html(name, "../", "../../" + latest_name, "../../runs.html"), 1)
    top = page.replace("<!--RUNNAV-->", nav_html(name, "runs/", latest_name, "runs.html"), 1)
    out = os.path.join(run, "progress.html")
    with open(out + ".tmp", "w", encoding="utf-8") as f:
        f.write(own)
    os.replace(out + ".tmp", out)
    # [WHY] Only the newest run of its kind owns testing/progress*.html; re-rendering an older
    # run (marked DIED by regen_site_detached.sh) must not replace it.
    newest = read(os.path.join(RUNS, "LATEST_PDF" if mode == "pdf" else "LATEST")).strip()
    if not newest or os.path.basename(newest.rstrip("/")) == name:
        latest = os.path.join(WS, "testing", latest_name)
        with open(latest + ".tmp", "w", encoding="utf-8") as f:
            f.write(top)
        os.replace(latest + ".tmp", latest)
    write_index()
    return line


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--gate-failure":
        print(gate_failure(sys.argv[2]))
        return 0
    if len(sys.argv) != 2:
        print(__doc__.strip().splitlines()[2])
        return 2
    run = sys.argv[1]
    if run == "--index":
        write_index()
        print(os.path.join(WS, "testing", "runs.html"))
        return 0
    if run == "--latest":
        run = read(os.path.join(RUNS, "LATEST")).strip()
    if not os.path.isdir(run):
        print("no such run: %s" % run)
        return 1
    print(render(run))
    return 0


if __name__ == "__main__":
    sys.exit(main())
