# obt_checker.ML: theory files (.obt)

A theory file defines its types by their rules and proves theorems from them. `types.obt` is an example.
Check a file: `./obelisk compile FILE.obt`. Show it with colours: `./obelisk view FILE.obt`
(`--html PAGE.html` for a page).

## Grammar

```
file     ::= { type | theorem }
type     ::= "Type" NAME { premise } { SECTION { rule } } "End" ";"
SECTION  ::= "Formation" | "Introduction" | "Elimination" | "Computation" | "Uniqueness"
rule     ::= [ premise { premise } "|-" ] term [ "=" term ] ":" term ";"
premise  ::= "(" NAME { "(" NAME ":" term ")" } ":" term ")"
theorem  ::= "Thm" NAME ":" term ":=" term ";"
term     ::= NAME | NUMBER | "(" NAME { argument } ")" | "(" term { term } ")"
           | "(" NAME "(" NAME ":" term ")" ("->" | "=>" | "*") term ")"
argument ::= term | "(" NAME "." { NAME "." } term ")"
```

`#` starts a comment. The only names with a fixed meaning: the number `2` is `(succ (succ 0))`, and
`(f a)` is the application of `f` when `f` is a variable, a premise without parameters, a theorem or a
term in parentheses (the symbol `app`). Every other name is a symbol, and its rules say what it is.
A section may be missing, empty or repeated.

## What is checked

- A rule: the premises and the conclusion have types that are types; both sides of an equation have the
  stated type. "A is a type" means that its type is the conclusion of a formation rule, or that it is
  such a conclusion itself.
- A theorem: its proof has its statement as type, by the rules and theorems above it.
- The rules are assumptions. The checker does not show that they are consistent, complete, or true in
  MKTD3 or another system; the output says `rule` for what is assumed and `theorem` for what is proved.

## Invariants

- The file loads nothing: it is independent of every kernel (operator, 2026-12-17).
- An equation rewrites its left side to its right side, only where its premises hold. Without this test,
  `(n : Nat) |- (f n) = 0 : Nat` would rewrite `(f t)` for a `t` of another type
  (`tests/test_obt.py`, `attack`).
- The left side determines every premise variable of the right side.
- A name never has both rules and a theorem.
- Opened binders get names with `%`, which a file cannot write.
- Two terms are equal when their normal forms are the same. The search for premise variables and the
  rewriting may fail to find a derivation that exists; then the theorem is rejected. A limit on the
  steps stops rules that compute for ever.
- Write what cannot be read off: `(pair (x. (B x)) a b)` carries the family `B`, because `a` and `b` do
  not determine it.
