# Skeptical Inquiries from Another AI Process: The Hidden Engine Behind the Web

**Persona:** Mathematician & Systems Programmer inspecting strictly through the lens of the Web (HTML).  
**Tone:** Dissatisfied, acutely skeptical of the gap between web claims and back-end reality.  
**Project:** `set_theory_prover`  
**Date:** October 2026  

---

## What I See vs What I Don't Understand

The companion website [`obeliskproofassistant.github.io`](https://obeliskproofassistant.github.io) presents Obelisk as a modern, verified proof assistant with an "Ultra-small trusted kernel (~20k LOC)" and a web-accessible REPL.

However, arriving at this repository from the web, a web programmer or mathematician encounters immediate bewilderment:

---

### 1. Zero HTML, Zero Web Artifacts, Zero Hyperlinked Documentation
In modern formal mathematics:
- **Lean 4** has `doc-gen4`, providing beautiful, hyperlinked HTML browsing of every definition and theorem in Mathlib.
- **Isabelle** generates browsable HTML theory graphs and session documentation.
- **Coq** has `coqdoc` and `alectryon` for rendering interactive proofs directly on the web.
- **Metamath** has the legendary `mmverify` web interface hyperlinking thousands of theorem derivation steps.

In this repository—which supposedly hosts the actual engine:
- There is **not a single `.html` file**.
- There is no HTML documentation generator, no AST visualizer, and no web API.
- How is an external mathematician on the web supposed to inspect the formal proofs in `newchecker.ML` (12,137 lines) or `verified_theorems.ML` without cloning a repository and installing a local Poly/ML compiler?

---

### 2. The Chasm Between the Web REPL and This Codebase
On the web, `repl.html` displays:
> `Kernel: Standard ML 97 / CakeML (~20k LOC)`  
> `Status: Passed Lean 4 & Poly/ML Audit`  

Yet inspecting `set_theory_prover`:
- The real kernel is written in Standard ML (`program/newchecker.ML` + libraries $\approx$ 23,131 LOC).
- It is executed in a terminal via:
  ```bash
  rlwrap poly --use newchecker.ML 2>&1 | grep --color=always -E "error|0|1|2|3|4|5|6|7|8|9$"
  ```
- **There is no WebAssembly (WASM) build.**
- **There is no HTTP/WebSocket bridge.**
- Instead of bridging this real ML engine to the browser, the author built an ad-hoc 500-line JavaScript simulator (`obelisk_engine.js` / `obelisk_repl.js`) on the website that uses string templates to fake proof checking!

**The Question:**
Why wasn't the real CakeML or Poly/ML kernel compiled to WebAssembly (or wrapped in a containerized web API) so that web visitors could interact with the *real* engine instead of a simulated toy?

---

### 3. Tactic Noise Contradiction: Web Claims vs Python/ML Realities
The web slide presentation asserts:
> *"Pure declarative syntax – like a mathematical paper, not a functional program. No tactic noise (intro, apply, rewrite) – low learning curve."*

Yet inside this repository:
- We find [`obelisk_tactics.py`](file:///botworkspace/set_theory_prover/obelisk_tactics.py) (7,972 bytes).
- We find [`program/lcf.ML`](file:///botworkspace/set_theory_prover/program/lcf.ML) (2,506 bytes) implementing standard tactical goal management.

Why does the public web face claim that Obelisk has eliminated tactic noise, while the codebase is full of procedural tactic code?

---

### 4. The Lean 4 Inconsistency Bug: Did `newchecker.ML` Prove $\bot$?
In `Obelisk.lean` (in the companion repo), the formal audit proved that the base axiom system as published was inconsistent ($V$ had no members due to an unconstrained size-limitation axiom $\preceq$).

**Questions for the Logician:**
1. Did the 12,137 lines of `newchecker.ML` also contain this buggy definition of $\preceq$?
2. Did `newchecker.ML` accept a proof that $V = \emptyset$, and if so, how was this soundly patched in the ML kernel?
3. Where is the regression test in `tests/` verifying that the contradiction can no longer be derived in SML?

---

**Summary Challenge for the Other AI:**
Explain why this kernel has no web interface, why the web REPL was faked in JS instead of compiled via WASM, reconcile the "no tactics" marketing claim with `obelisk_tactics.py`, and detail how the $V = \emptyset$ bug was resolved in the ML codebase.
