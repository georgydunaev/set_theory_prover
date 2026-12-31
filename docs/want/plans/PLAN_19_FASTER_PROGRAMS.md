# Plan 19: programs written as theory files run faster

Asked by the operator on 2026-12-31: how long do our programs run, compared with those written in the usual way, and what can be done?
State: steps 1, 3 and 4 are built and measured ("After steps 3 and 4"). Left: step 2, which is small.

## Result

A program written as a theory file took 3 to 60 times as long as our Standard ML for the same work. Most of this came from the translation, not from the
language. Since steps 3 and 4 it is 2 to 7 times.

## After steps 3 and 4

Seconds, on 2026-12-31, measured as below. "SML types" is the translation of today (`program/obt/obt_extract_typed.ML.dev.md`), "one type" the one before, run in the same hour.
In every row all programs printed the same.

| Work | SML by hand | one type, Poly/ML | SML types, Poly/ML | SML types, CakeML | SML types with Poly/ML against SML by hand |
|---|---|---|---|---|---|
| Type checker on `antt.obt` | 0.01 | 0.36 | 0.07 | 0.12 | 7 times |
| Type checker on `hiobtt.obt` | 0.06 | 4.0 | 0.43 | 0.89 | 7 times |
| Type checker on `obt_type_checker.obt` | 0.56 | 12 | 3.3 | 2.2 | 6 times |
| Proofs of NBGT | 0.02 | 0.46 | 0.10 | 0.17 | 5 times |
| Proofs of MKTDS without the library of selector proofs | 3.9 | 25 | 8.3 | 13 | 2 times |
| Proofs of MKTD3 | 1.4 | 2.8 | 0.91 | 1.5 | no fair pair |

- The SML of NBGT, MKTDS and MKTD3 and the 25 seconds of MKTDS are from the first table. MKTDS and "one type" are single runs, the others the median of 3 or 5.
- The checkers run with `--minheap 500` on long proofs, as `tools/obt_checkers.py` does; the type checker without.
- The type checker on its own file loses its time to garbage collection: started with `--minheap 500` it needs 1.7 seconds instead of 3.3, about 3 times the SML by hand (single runs).
- Of the programs in the repository only `examples/obt/parity.obt` has no SML types, because it uses `Pi`.

## Measurements before steps 3 and 4

Seconds on a cloud machine (4 processors, Xeon 2.3 GHz, Poly/ML 5.7.1, CakeML v3757), nothing else running, on 2026-12-31. In brackets: percent of the SML time.
A program made by Poly/ML waits 0.4 seconds before it ends; this is subtracted. In every row all programs read the same text and printed the same, byte for byte,
except the SML of MKTD3 (below).

| Work | SML by hand | theory file, Poly/ML | theory file, CakeML | experiment, Poly/ML | experiment, CakeML |
|---|---|---|---|---|---|
| Type checker on `antt.obt` (24 KB) | 0.02 | 0.53 (2,700%) | 0.97 (4,900%) | 0.09 (450%) | 0.16 (800%) |
| Type checker on `hiobtt.obt` (38 KB) | 0.08 | 4.9 (6,100%) | 5.9 (7,400%) | 0.50 (630%) | 1.0 (1,300%) |
| Type checker on `obt_type_checker.obt` (433 KB) | 0.58 | 17 (2,900%) | 50 (8,600%) | 1.8 (310%) | 4.5 (780%) |
| Proofs of NBGT | 0.02 | 0.56 (2,800%) | 0.64 (3,200%) | 0.11 (550%) | 0.27 (1,400%) |
| Proofs of MKTDS without the library of selector proofs | 3.9 | 25 (630%) | 16 (420%) | 8.1 (210%) | 9.7 (250%) |
| Proofs of MKTD3 | 1.4 | 3.7 (270%) | 3.1 (220%) | 1.3 (92%) | 1.6 (120%) |

- Median of 3 or 5 runs; the rows of `obt_type_checker.obt` and MKTDS are single runs, except the SML of MKTDS. The same run varies by up to a quarter, so small
  differences mean nothing. Below 0.1 seconds the percentages are rough.
- **SML by hand**: `obt_type_checker.ML`; for NBGT and MKTDS a small reader of the same proof text (about 60 and 110 lines) that calls the pedestal for each step. For MKTDS
  this reader looks each definition up in the pedestal, which has it already, and does not define it.
- **Not a fair pair: MKTD3.** The SML is `VerifiedTheorems.verifyAll` with the definitions and axioms, already loaded, so it reads no text. The checker compares terms by another method than the prover.
- **Left out**: BASE and MKTD1A, because their checkers have other rules than the pedestals (hypotheses, natural deduction), and MKTD2.
- **Memory**: `hiobtt.obt` 18 MB in SML, 127 MB with Poly/ML. CakeML takes the heap that it is given (2 to 6 GB here).
- **A common language**: the checker of NBGT written in Python in the same way (its axioms are read from a file) takes 0.12 seconds with the start of Python, about as long as the experiment. SML compiled by MLton, a
  compiler for fast programs, takes 0.01.

## Causes

Found by profiles of the running programs and by changing one thing at a time. `hiobtt.obt`, processor time, Poly/ML:

| Program | Seconds |
|---|---|
| as translated now | 7.3 to 9.4 |
| with a start heap of 500 MB (`--minheap 500`) | 3.9 to 5.7 |
| also with types (`obt_extract_typed.ML`) | 1.4 to 1.8 |
| also with `ite`, `andb`, `orb` as `if`, and no cell for an argument that is looked at at once | 0.5 to 0.7 |
| SML by hand | 0.08 |

1. **A memory cell for every argument.** The value of an argument is computed later, when a rule looks at it, so each call makes a cell and a function, even for the condition of an `ite`.
2. **One type for all values.** An element is the name of its symbol as a string, with a list of arguments. Each rule compares strings and takes a list apart.
3. **Garbage collection**, up to half of the processor time. Poly/ML looks through all cells that can change at every small collection (our explanation; not tested on its own), and here every argument is such a cell.
4. **Names as lists of bytes.** New names are put together from bytes and compared byte by byte: 22% of what is left on `obt_type_checker.obt` after the experiment.
5. **The search for rules** through the whole list, 14% on `obt_type_checker.obt` and less on small files. Repaired by the index of rules in the work on self-hosting.

Not causes: numbers (they are machine integers of any size, not `succ (succ ...)`), and the start of the programs.

The typed translation had two faults that hid its gain in the checkers, repaired in step 4. For the experiment both were worked around in copies for the experiment:

- A rule with one premise twice, `(sameTm t t) = true`, has no typed form. It and every function that it needs are then written without types, and each call converts whole terms: MKTDS became
  slower (48 seconds), and in MKTD3 all of `conv` and `whnf` lost its types.
- Two types with a constructor of the same name (`entry` in `proof_words.obt` and `mktd3_proofs.obt`) give a program that does not compile.

## Steps

The cheapest first. Tokens are guesses for the output of one session.

| Step | What | Gain | Added to what is trusted | Tokens |
|---|---|---|---|---|
| 1 | Done: `tools/obt_checkers.py` starts a checker with `--minheap 500` when the proofs are long | 1.1 to 1.3 times by the clock (BASE, MKTD2, MKTD3); 500 MB to 1.5 GB of memory | nothing | |
| 2 | Make a new name one string at once (`fresh`, `beforePercent` in `obt_type_checker.obt`) | about 1.15 times after step 4 | nothing: the rules are checked as before | 5,000 |
| 3 | Done, in the typed translation only: `ite`, `andb`, `orb` as `if`, and no cell for an argument that the called function looks at first. In both extractors | 1.5 times alone, 2.8 times with step 4 | about 100 lines of the extractor. The order of computation stays | 25,000 |
| 4 | Done: the typed translation as the usual one: repair the two faults, and write it as a theory file too (`obt_extract_typed.obt`), so that the fixpoint stays | 2 to 3 times | 560 lines of SML take the place of part of 400, and more runtime. In return the SML compiler finds many mistakes of the translation, because the text has types | 100,000 |
| 5 | Measured, see above. Only then decide whether the type checker written as a theory file replaces the SML one in daily work | | | 5,000 |

- **Order.** The changes of the extractor for faster compilation and for self-hosting come first; steps 3 and 4 start from them.
- **Tests.** The existing ones suffice for step 3: `tests/test_obt_extract.py`, `tests/test_obt_fixpoint.py`, `tests/test_obt_cakeml.py`, `tests/test_obt_programs.py`. Step 4 also needs a file with each of the two faults.
- **The proof that the program means what the theory file says** (`docs/want/SELF_HOSTING_PLAN.md`, "Not begun") gets longer by a law for step 3 and by a proof about types for step 4. It is not begun, so nothing is lost.
- **Not proposed.** MLton for daily use: the experiment compiled by it needs 3.2 seconds for MKTDS and 0.75 for MKTD3, as fast as SML by hand, but it would be a third compiler to trust and install. A whole other
  runtime, or a checker in another language: the measurements give no reason for it.

## What it means for self-hosting

- The proof checkers are fast enough now: they run for seconds, and seldom.
- The type checker is not. Daily work checks up to several MB of theory files, and at 30 to 60 times the time this is no longer possible. After steps 1 to 4 it is 6 to 7 times, and saved
  states (`tools/theory_states.py`) hide a part of that. So the SML type checker stays for daily work.

## Decision

The operator chose on 2026-12-31 to build steps 3 and 4. This changes the decision of 2026-12-23 that the typed translation stays an experiment, because clarity counts more than speed.
