# PLAN 10: Löb and Gödel II by arithmetisation through Enc (#8259)

Operator decision, 2026-12-15 (#8259, option "Arithmetise via Enc"). Today `thm_loeb` and
`thm_second_incompleteness` are postulates (`new_general_definition`, unchecked). The model article
justifies them by property (ii) of `docs/reference/models/mktd1_model.tex` ("Truth of the postulated schemata
under R"): replacing `Holds(T, .)` by ⊤ maps plain T-derivations to plain T-derivations, so T
cannot tell `Holds(T, .)` from ⊤. They hold because T has no derivability conditions, not by
diagonalisation, and stratification blocks the diagonal lemma for `Holds`. This plan replaces
them with kernel theorems about an arithmetised provability predicate `Prov_T` on codes, and
one bridge axiom that connects `Prov_T` with `Holds(T, .)`.

Status: step 1 is done (#8262): each former of Fm_0 and Class_0 has an Enc equation. Step 2 (#8263):
`program/mktd1/library/syntax_codes.ML` has V_ω and its closure, unique reading, and the classes
`VariableCodes`, `TermCodes` and `FormulaCodes` with their induction. `program/mktd1/library/syntax_relations.ML`
has `NotFreeCodes(x)`, `SubstitutionPairs(x, s)`, `ContextCodes` and `SequentCodes` (the `Seq(c)` below), the first
three with their induction. `program/mktd1/library/syntax_encoding.ML`
proves for each given formula or class term, in F, its full code from the Enc equations (ForaL instantiates them at a code, #8526)
and, for `φ` without code variables, `Fml(Enc(φ))`. Not proved: that a substitution in a code has at most one result;
the diagonal lemma (step 5) needs it. Each step is one
ticket (batch `plan10`: #8262-#8267, #8526).

## 1. Target shape

- **Codes are sets.** `Enc(o)`, for `o` a certified object-level code (restriction R, #8260), is a
  hereditarily finite set: a tuple whose first entry is a numeral tag. Codes are sets, so the
  Kuratowski pair `opairK` (FACTBOOK §7) builds the tuples; the Dunaev pair is not needed for them.
- **Enc lives in F only.** `Enc` is a reflective node, so it never occurs in a statement of T
  (stratum 0). Inside T a code is the closed *code term* of a formula: a class term built from ∅,
  numerals and `opairK`. The Enc equations say that `Enc(‹φ›)` equals the code term of φ.
- **Prov_T is object-level.** `Prf_T(p, c)` ("p codes a T-derivation of the sequent coded by c") and
  `Prov_T(c) = ∃p Prf_T(p, c)` are formulas of Fm_0, defined over codes by recursion on ω. So
  comprehension applies to them, and the diagonal lemma is an ordinary theorem of T.
- **One bridge axiom** in F: `∀(φ : Fm). Holds(T, [] ⊢ φ) ↔ Prov_T(Enc(φ))`, φ ranging over
  Fm_0 by R. It ends property (ii): `Holds(T, .)` then has its literal derivability meaning on
  Fm_0 (the admissible structure already gives that meaning), and the model article proves the
  bridge from that clause instead of the replacement argument.

## 2. Questions and the recommended answers

| # | Question | Recommended (used unless the operator decides otherwise) |
|---|---|---|
| Q1 | The ticket says "Enc/Dec axioms", but the kernel has had no Dec since 2026-12-13 (decision `mktd1/dec`, #8242). Bring Dec back? | No. Löb and Gödel II need coding and representability only; Dec is not used. |
| Q2 | How is a variable name coded? | `Enc(‹x›) = ⟨k_var, bits⟩`, where bits is the list of the bits of the name, 8 for each character, highest first, as nested Kuratowski pairs ending in ∅. The kernel computes the list; names stay constants (no string expressions). One numeral for the whole name would be a tower of Succ as long as its value. |
| Q3 | How is a defined symbol of Fm_0 coded? | As itself: `⟨k_sym, ⟨bits of its name, list of the codes of its arguments⟩⟩`. The definitions are axioms of T (D7), so `Prf_T` uses the defining axioms; unfolding is not needed. |
| Q4 | Does the bridge axiom interact with Credo or Omnis (open in #8259)? | No conflict if Enc, the Enc equations and the bridge axiom are statements of F only. φ is an R-variable, so `Enc(φ)` denotes the code of a tree of Fm_0. Credo admits no free code variable for a theory other than F, so it never moves the bridge axiom into T. |

## 3. Steps

1. **Enc equations** (one closed axiom `EncAx` of F; proof constructor `PEncAx_prf`). Equations
   for every former of Fm_0 and Class_0: ⊥, ⊤, ¬, →, ∧, ∨, ↔, ∈, ∀, ∃, comprehension, ε, ϵ,
   symbols, defined binders, conditionals, let, explicit substitution, variables. No equation: a quantifier
   over a type other than Class (the type has no code) and a symbol without a definition. The tags are pairwise distinct numerals. Model: Enc is the coding function
   cod of object-level trees into V_ω, defined by the same equations. Distinct tags make cod
   injective, so the equations are true in the model. Records: `docs/reference/rules/mktd1_rules.tex`, the
   model article, `docs/reference/proof_constructors.tsv`, `docs/reference/extensions.txt` §3.1 (decision `mktd1/arithmetised-provability`).
2. **Coding library in T**: numerals, tuples of sets, V_ω, the predicates `Fml(c)`, `Trm(c)`,
   `Var(c)` and `Seq(c)` on codes, and substitution and free variables on codes. `Trm`, `Fml` and the
   lists of terms are defined together as the least classes closed under the formation steps, not by
   recursion on ω: induction on codes is then the definition itself. That they are subclasses of V_ω is a
   theorem (`thm_syntax_codes_in_hf`). A symbol step takes any name and any list of terms; `Prf_T`
   (step 3) says which symbols have a definition. "Not free" is defined, not "free", and
   substitution is a relation without a pair where a variable would be captured, as in the kernel: so `Prf_T` has no
   negation except the inequality of names. In F: the Enc equations
   give `Fml(Enc(φ))` for each certified φ.
3. **Prf_T and Prov_T**: T's axioms and rules as relations on codes; `Prf_T`, `Prov_T` in Fm_0.
4. **Derivability conditions.** D1: from a T-derivation of φ, a T-derivation of `Prov_T(⌜φ⌝)`
   (in F, through the bridge). D2: `Prov_T(⌜φ→ψ⌝) → Prov_T(⌜φ⌝) → Prov_T(⌜ψ⌝)` in T. D3:
   `Prov_T(⌜φ⌝) → Prov_T(⌜Prov_T(⌜φ⌝)⌝)` in T, by formalised Σ_1-completeness. This is the largest
   step; it may need several tickets.
5. **Diagonal lemma** in T: representability of `Sub(c, n)` on codes, then the fixed point.
6. **Löb and Gödel II** as kernel theorems of T about `Prov_T`. Then the bridge axiom, the F-forms
   `thm_loeb` and `thm_second_incompleteness` derived from them, the two postulates deleted from
   `general_definition_allowlist`, and the model article's property (ii) argument replaced.
   Update `docs/decided/decisions.txt` (`mktd1/assumed`, `mktd1/loeb-in-f`) and `docs/reference/extensions.txt`.

## 4. What does not change

Restriction R (#8260) and stratification stay as they are: Prov_T needs neither a reflective
formula inside T nor an exception to R.
