# obt_type_checker.ML: theory files (.obt)

A theory file defines its types by their rules and proves theorems from them. The standard library `std/` is an example.
Check a file: `./obelisk compile FILE.obt`. Show it with colours: `./obelisk view FILE.obt`
(`--html PAGE.html` for a page). Write one from a `.mktd3`
file: `./obelisk obt FILE.mktd3 -o FILE.obt` (`program/mktd3/theories/mktd3_to_obt.ML`). `compile` also warns about a
missing case and about rules that may disagree: `obt_warnings.ML.dev.md`.

## Grammar

`docs/reference/syntaxes/grammars/obt.peg`, explained in `docs/reference/syntaxes/obt_file_syntax.tex` with the abstract term of
each written term; `tests/test_file_syntaxes.py` runs the grammar on every `.obt` file. A change of the syntax changes the grammar too.

`Section`, `Notation`, `let`, `open`, `where` and `calc` never reach the type checker: `tools/theory_notation.py` writes them out when
`tools/theory_files.py` reads the file (decision `mktd3/local-notation`). A program that gives a file to `ObtTypeChecker.read` takes its text from there.

A proof may leave out arguments that its other parts show. `obt_fill.ML` writes them in before the type checker reads the proof (`obt_fill.ML.dev.md`).

`W` and `M` (well-founded trees, and possibly infinite ones) are written with `|` and no other mark: an element of
`(W (x : A) | (B x))` is no pair, as one of `(Sigma (x : A) * (B x))` is. Each `x` is a constructor, and `(B x)` says how
many subtrees it has. There are no rules of `M` yet.

`use "FILE.obt";` stands alone on a line, before the first block; the path starts at the directory of the file
(`tools/theory_files.py`). The type checker itself reads one text without such lines; `obt_files.ML` gives it the used files:
their rules and definitions, and as axioms the statements of those theorems that the file needs, by the names in it (`Files.given` in `tools/theory_files.py`). Each used file is checked on its own
first, and a file that uses a rejected one is refused. So a proof is checked once. The output lists the blocks of the file
itself, and names the axioms and the assumed constants of the file and of each used file: a theorem rests on them too. Its first line says
how many they are, `with 1 assumption: 1 constant (oops)`. A constant is assumed when no computation rule of its block mentions it on the
left side; `tools/theory_files.py` finds it in the text, so the type checker and its self-hosted copies give the same verdicts as before. Verdicts of used files are kept in `build/obt_verdicts/`
under a hash of the type checker, of `tools/theory_check.py`, of the version of Poly/ML and of all texts read, of a used file only what a user sees of it: no proofs and no comments
(`without_proofs` in `tools/theory_files.py`), which is also the text that the type checker gets. So a new proof makes only its own file be checked again, and a new statement only the files that name it. The project's threads share the verdicts
in the folder of the gate's memory (`SHARED_STORE`). They are not signed
(decision `systems/signed-verdicts`). Several files that need a check are checked in one Poly process (`ObtFiles.checkEach`): files whose
lists of used files begin alike share the theory of that beginning, since the type checker goes through the blocks from left to right.
What the type checker knows after the used files is saved in `build/obt_states/` and taken over by the next check, also of another file as far as its list
begins alike; `ObtFiles.useFiles` compares the texts. When a state is used, and why a verdict stays the same: `tools/theory_states.py`.
`./obelisk compile --fresh FILE.obt` uses neither verdicts nor states and gives the type checker all statements, and so does `tools/check_texts.py --all`. The file at which the process stops, by time or memory, is checked again in a process of its own, and the rest goes on without it.

`#` starts a comment. The only names with a fixed meaning: `type` in `A : type`, which says
that `A` is a type and is not a term; the number `2` is `(succ (succ 0))`, and a numeral above 100000 is refused; the string `"ab"` is a
`String`, `(implode l)` with `l` the list of its bytes, each `(uchar8 a b c d e f g h)` of 8 bits `b0` and `b1`, the highest
first: `(implode (cons UChar8 (uchar8 b0 b1 b1 b0 b0 b0 b0 b1) (cons UChar8 (uchar8 b0 b1 b1 b0 b0 b0 b1 b0) (nil UChar8))))`
(the types of `program/obt/std/string.obt`), with the escapes `\\`, `\"` and `\n`, and ends on
its line (both readers expand it into these tokens, so it has no term of its own); and
`(f a)` is the application of `f` when `f` is a variable, a premise without parameters, a theorem or a
term in parentheses (the symbol `app`). Every other name is a symbol, and its rules say what it is.
A variable or a premise may have a name like `\Gamma_1` or `A_{ij}` (decision `systems/display-names`). The type checker knows the
Greek letters by itself; `tests/obt_labels.ML` compares it with `program/shared/libs/display_name.ML`.
`discouraged NAME : REASON use A allowed B ;` is a label (decision `systems/discouraged-usage`): `read` skips it, and `obt_labels.ML`
gives it to the pages and to the test.
`checked NAME : SYSTEM axioms A B ;` is another label that `read` skips. Stage 1 writes it (`program/mktd3/theories/library_to_obt.ML`,
decision `mktd3/two-stages`): SYSTEM checked the entry, and its proof uses the axioms A and B, directly or through what it cites;
without `axioms` it uses none. `ObtLabels.originFaults` compares it with what the proofs of the file cite, and the pages are not
written when they differ.
A section of a `Type` block may be missing, empty or repeated, except Formation, which has a rule. In the files of this
repository each block has all five, in the order Formation, Introduction, Elimination, Computation, Uniqueness, and an empty one has a
comment with the reason (`tests/test_type_sections.py`). An Elimination section that begins with `(P : S) |- P : type` is
checked directly after Formation, because the introduction rules of a universe may use its elements as types (`checkingOrder`).

## What is checked

- A `Type` block declares a type: it has a Formation rule, or the block is refused and none of its rules is added.
  It is refused in the same way when one of its Formation rules is about a symbol that a block above declares, in this file or in a
  used one: a second block for `Nat` would add elements that the elimination rule of the first does not cover. A constructor may
  belong to an earlier type too, as `fn` does to `Forall` and to `Pi`, and an equation may be about an earlier symbol.
- A constant (`Const`): one typing rule `premises |- (NAME ...) : A`, where `A` is not `type`, and computation
  rules whose left side mentions `NAME`; the name has no other rules and is no theorem. Its arguments are
  those of its typing rule, as in a Type block: `(A : type) (x : A) |- (f x) : A` leaves `A` implicit.
  `mktd3_to_obt.ML` writes so the constants of the `.mktd3` library that are given by their members, and those without
  a definition; a symbol with one equation is an abbreviation (decision `mktd3/definitions`).
  Constants joined by `and` are declared together before the computation rules, which may then use
  each of them (mutual recursion); a computation rule mentions one of them.
- A rule: the premises and the conclusion have types that are types; both sides of an equation have the
  stated type. Every symbol inside the left side of a typing rule, except the one that the rule is about, is declared above: this
  finds a misspelt name, and no theorem or definition below can change what the rule says (`tests/test_obt.py`,
  `test_a_rule_uses_declared_symbols`). A rule `(P : S) |- P : type` (an elimination rule) says that every element of `S` is a
  type; it may have premises before `P`, which `S` determines: `(u : Level) (A : (Sort u)) |- A : type`.
- A rule `(P : S) |- P : T` (an introduction rule of `T`) says that every element of `S` is an element of `T`:
  `(u : Level) (A : (SmallType u)) |- A : (LargeType 0)`. `S` determines what stands before `P` and what `T` uses. It is used
  where the types do not agree without it, never to choose between other rules. There a type that computes to an element of `T`
  is an element of `T` too: a name for `(Sum A B)` may be declared large and be small.
  Limit: inclusions without an end, `(i : Level) (A : (U i)) |- A : (U (succ i))`, are followed until the steps are used up
  when the type asked for is not reached. The term is refused with its own message, but no other rule is tried: a term is
  refused wrongly if its symbol has two typing rules and the first one fails in this way.
- An axiom: its statement is a type. A theorem: its proof has its statement as type, by what is above it.
- An axiom with parameters: a schema without a proof, one axiom for every instance:
  `Axm separation (P(x : Set) : prop) (a : Set) : ... ;`. It is cited with all its parameters,
  `(separation (x. (Not (In x x))) v)`; the output says `rule`. An axiom over a formula or with premises is
  written so, not as a `Type` block.
- A schema: a theorem with parameters, which may be types, families and proofs: `Schema sym (A : type) (x : A) ...`. Its
  proof is checked once, for the parameters themselves. `(sym Nat 0 ...)` is an instance, and only its arguments are checked.
- An abbreviation (decision `mktd3/no-repetition`): `abbrevFm` a formula (its body has type `prop`),
  `abbrevType` a type, `abbrevTerm` an element of its stated type, which is neither a proposition nor
  `type`. Each is a symbol with a typing rule and an equation `(name params) =COMP= body`, so the type checker
  sees through it as through every definition; the output says `definition`. Its name is new and its body is checked
  before the name is declared: with `abbrevFm L := (Forall (h : L) -> F)`, or with two equations for one name, every
  `F` would have a proof (`tests/test_obt.py`, `test_a_definition_assumes_nothing`). `abbrevPrf` is a schema with
  its statement, proved once (`theorem`); without parameters it is a theorem, cited by its name.
- The rules are assumptions. The type checker does not show that they are consistent, complete, or true in
  MKTD3 or another system; the output says `rule` for what is assumed and `theorem` for what is proved.

[HOW I KNOW] Not proved: that this type checker is right. Evidence: the cheating files of tests/test_obt.py, such as "test_a_definition_assumes_nothing"
and "test_a_rule_uses_declared_symbols". The version written as a theory file gives the same verdicts (tests/test_obt_type_checker_verdicts.py), but it was
written after this one, so it could share a mistake. This stands here and not in the code, because the verdicts are kept under a hash of its text: a comment there would make every `.obt` file be checked again.

## Invariants

- The file loads nothing: it is independent of every pedestal.
- An equation rewrites its left side to its right side, only where its premises hold. Without this test,
  `(n : Nat) |- (f n) =COMP= 0 : Nat` would rewrite `(f t)` for a `t` of another type
  (`tests/test_obt.py`, `equation_at_another_type`).
- The left side determines every premise variable of the right side.
- A type that a rule gives may compute: `(Sort (imax u v))` is `(Sort 0)` for `v` = 0. Only then, when the
  expected type has not its form, the type is inferred and compared (`tests/test_obt.py`, `type_of_a_rule_computes`).
- A universe has two rules, `(Sort u) : type` and `(Sort u) : (Sort (succ u))`. Inference takes the second: no premise
  can ask for an element of `type`.
- A name never has both rules and a theorem, nor two theorems.
- `typingsOf` and `equationsOf` of a `Theory` hold the rules of `typings` and `equations` by symbol, in the same order. Whatever adds a rule adds it
  to both. `obt_type_checker.obt` has the lists only: it goes through them, with the same verdicts and steps.
- `type` is no name: with `abbrevFm type := (Forall (P : prop) -> P)`, `Nat : type` would prove every proposition
  (`test_type_is_no_name`).
- Opened binders get names with `%`, which a file cannot write.
- Two terms are equal when they have a common form, found by computing at the root only where they differ.
  They are never computed completely: for the class R of the sets that are not in themselves, the formula
  `R in R` contains itself (`tests/test_obt.py`, `TestLazyComparison`).
- `infer` remembers its last answers, types and errors, with the context and the term they belong to, so the rules of one
  symbol do not infer the same argument again (`test_steps` in `tests/test_obt_type_checker_verdicts.py`). An answer holds
  for one theory: `attempt` empties the memory, and so does an abbreviation between its typing rule and its equation.
  Whatever else changes the theory inside an `attempt`, or calls `infer` outside of one, must empty it too.
- `counter`, `steps` and `memory` are shared by all calls, so only one thread at a time may use the type checker (the mistake of GitHub #317
  in the pedestals). It has no lock: it is also compiled by CakeML, which has no threads, and our programs that load it use none.
  Values that a program put there before do not mislead `checkBlocks` (`tests/test_open_references.py`, GitHub #334).
- An equation is matched against a term without computing that term at its root; otherwise a failed match
  would try the same equation again, for ever.
- The search for premise variables and the
  rewriting may fail to find a derivation that exists; then the theorem is rejected. A limit on the
  steps stops rules that compute for ever.
- Write what cannot be read off: `(pair (x. (B x)) a b)` carries the family `B`, because `a` and `b` do
  not determine it.
