# Early Sequent Checker Prototype (First Generation)

## Description
This directory contains the original, first-generation sequent calculus checker for Obelisk (`checker.ML`, `debrujin.ML`, `copy_content.ML`).

## Status: Restored Morse–Kelley Sequent Calculus Checker (`checker.ML`)
- **Important Note (Oct 25 User Directive — Problem 7):** Lines 233 to 5173 of `checker.ML` (4,941 lines — the largest commented-out chunk in any `.ML` file) are **good, valuable working code** implementing the Morse–Kelley sequent calculus proof checker (`FORMATION`, `DERIVATION`, backward tactics, parser, pretty-printer, and `main_DEMO()`). They had been temporarily commented out for simplicity of development while testing short scratch experiments (`Theory_sig` at lines 41–230 and `STLC` at lines 475–673).
- The main 4,941-line Morse–Kelley sequent calculus checker body in `checker.ML` has now been **restored (uncommented)**, with the short temporary scratch blocks safely wrapped in balanced comments.
- Also note: the later expanded sequent calculus engine lives in `program/newchecker.ML` (12,137 lines), and the higher-order class/type foundations live in `program/types/foundations.ML`. Never delete large commented-out blocks in any `.ML` file (`checker.ML`, `DEPRECATED/computation-free.ML`, `types/PreChar.ML`, `newchecker.ML`).
