# theory_reader.ML

Reads MKTD3 theory-file text into `DependentSyntax.Term` values (PLAN 11 step 2, #8420). The text
is what `export_theory_file.ML` prints; terms are printed by `DependentSyntax.termToString`.

## Grammar

```
theory  ::= { "Thm" NAME ":" term ":=" term ";" }
term    ::= NUM | WORD | "LargeType" NUM | "SmallType" NUM
          | "let" "val" NAME ":" term "=" term "in" term "end"
          | "(" inner ")"
inner   ::= "Pi" group { group } "->" term
          | "Sigma" group { group } "*" term
          | "fn" group { group } "=>" term
          | KEYWORD term ... term          (the arity of KEYWORD, TheoryReader.keywordArity)
          | term "," term                  (pair)
          | term term { term }             (application, nested from the left)
group   ::= "(" NAME { NAME } ":" term ")"   (one binder per name, nested from the left)
```

A word is `[A-Za-z0-9_'%]+`; a word of digits only is a number. A variable may have a name like
`\Gamma_1` or `A_{ij}` (`program/shared/libs/display_name.ML`); `pedestal_term_reader.ML` refuses it for a declared name. A line that starts with `#` is a
comment. The names `Prop`, `Class`, `Nat`, `SetSort` are the sorts; `isSet` is
the constant `isSet` (the predicate "is a set").

## Invariants

- The reader inverts `termToString`: for every record of `VerifiedTheorems.allTheorems`, reading
  the export gives the record's name, statement and proof term, in order. Checked by
  `check_theory_roundtrip.ML` (`tools/mktd3_theory_export.sh --check`, gate step 3c).
- Scope first: a word bound by an enclosing `Pi`, `Sigma`, `fn` or `let` is `Var`, even when it
  spells a keyword or a sort (the library binds a variable `W`); an unbound word is a sort, a
  keyword or `Const`. The bound variable of `let` scopes over the body only, as in `termToString`.
- The sort `TSet` is printed as `DependentSyntax.setSortWord`, the constant `isSet` as `isSet` (#8431).
  No library record uses `TSet`, so `check_theory_roundtrip.ML` also reads back one term of each.
- The printer writes one name per group and two terms per application; the longer forms are
  abbreviations for written sources (the `.mktd3` term layer, PLAN 11 step 4), read as the nested
  forms. A group's type is read in the scope of the names of the groups before it.
- The reader is not trusted: it builds terms, and the pedestal checks them.
