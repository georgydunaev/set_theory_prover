# obt_fill.ML: arguments that a proof leaves out

What an author may write is in `docs/reference/syntaxes/obt_file_syntax.tex`, "Arguments that a proof leaves out"; why it is built so: decision
`mktd3/left-out-arguments`. Tests: `tests/test_theory_arguments.py`. `tools/theory_arguments.py` prints completed proofs and shortens existing ones.

## Place

`ObtFiles.check` gives each block to `ObtFill.fill` together with the theory above it, and the block that comes back to the type checker. It refuses a block that
differs in more than its proof. So this file is not trusted, and `obt_type_checker.ML` and `obt_type_checker.obt` know nothing of it. They refuse a proof that leaves
something out; whoever gives them a text of `texts/` without this step must complete it first (`theory_arguments.py complete`). A file that uses another
sees statements only (`without_proofs`), which are complete, so nothing has to be filled in for used files.

A proof that leaves nothing out goes through unchanged. `leavesOut` decides that from the numbers of arguments alone.

## Which arguments

`needed` reads it off the rule, that is, off the statement of the theorem: a premise is found from the type of a later one, or from the type of the whole, where
its name stands with bound variables only (`shows`). So a citation has at most three lengths: complete; without what the later premises show; without what the
statement shows as well. The last two are parts of each other, so the number of arguments says which one is meant. `_` needs no such rule.

## Method

`term` goes from outside to inside with the expected type, as far as it is known. For a symbol, `rule` matches the type of the rule with the
expected type and then finishes the premises in any order: a written argument whose type is known already is completed with this type; the type of an argument that was
found shows others; a written argument is completed without an expected type, and its type shows others. This last way comes last, because an argument may need its
expected type. Matching, inference and reduction are those of the type checker, on terms that are complete already.

- `((fn (h : A) => t) p)`, a named step, is a case of its own: the expected type of the whole is that of `t`.
- `ObtError` lets the next rule for the symbol be tried, `Missing` does not. Without this difference a missing argument at depth n is looked for 2^n times.
- An expected type is known completely or not at all: in `(fle_trans gcomm p)` the statement gives the right end of the second step only, and `gcomm` is not found, though both
  together would determine it. `calc` states the middle terms, and there each reason has its expected type.
- A definition on the side of the rule is not unfolded, only on the side of the found type. Then the argument is written, or the check says so.

[WHY] No search: each argument is read off one type. A term that is found wrongly makes the check of the proof fail.
