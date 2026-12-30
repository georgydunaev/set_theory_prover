# PLAN 10: Löb and Gödel II by arithmetisation through Enc (#8259)

Operator decision, 2026-12-15 (#8259, option "Arithmetise via Enc"). Before 2026-12-28 `thm_loeb` and
`thm_second_incompleteness` were unchecked postulates of F about `Holds(T, .)`, justified in the model article by an argument
that was not shown for the present rules (GitHub #28). This plan replaces them with theorems about an arithmetised provability predicate `Prov_T` on codes.
The bridge axiom, which was to connect `Prov_T` with `Holds(T, .)`, is not added: decision `mktd1/no-bridge` says why. The text on it below is kept
for the case that it is needed later.

Status: step 1 is done (#8262): each former of Fm_0 and Class_0 has an Enc equation. Step 2 (#8263):
`program/mktd1/library/syntax_codes.ML` has V_ω and its closure, unique reading, and the classes
`VariableCodes`, `TermCodes` and `FormulaCodes` with their induction. `program/mktd1/library/syntax_relations.ML`
has `NotFreeCodes(x)`, `SubstitutionPairs(x, s)`, `ContextCodes` and `SequentCodes` (the `Seq(c)` below), the first
three with their induction. `program/mktd1/library/syntax_encoding.ML`
proves for each given formula or class term, in F, its full code from the Enc equations (ForaL instantiates them at a code, #8526)
and, for `φ` without code variables, `Fml(Enc(φ))`. Step 3 (#8264): `program/mktd1/library/syntax_derivations.ML` has
`ContextMemberPairs`, `ContextInclusion`, `PropositionalRules`, `QuantifierRules` and `PropositionalAxiom`; `syntax_axioms.ML` has the other axiom schemata and `LogicalAxiom`; `syntax_provability.ML` has
`DerivableSequents(D)` with closure, induction and monotonicity, and `Provable(D, p)`, the `Prov_T(D, c)` of this plan. Each step is one
ticket (batch `plan10`: #8262-#8267, #8526).

## 1. Target shape

- **Codes are sets.** `Enc(o)`, for `o` a certified object-level code (restriction R, #8260), is a
  hereditarily finite set: a tuple whose first entry is a numeral tag. The Dunaev pair
  (FACTBOOK §7), the pair of the whole library, builds the tuples.
- **Enc lives in F only.** `Enc` is a reflective node, so it never occurs in a statement of T
  (stratum 0). Inside T a code is the closed *code term* of a formula: a class term built from ∅,
  numerals and pairs. The Enc equations say that `Enc(‹φ›)` equals the code term of φ.
- **Prov_T is object-level.** `DerivableSequents(D)` is the least class of codes of sequents that contains the axioms of T,
  the closed formulas whose codes are in D, and is closed under the rules; `Prov_T(D, c)` says `⟨∅, c⟩ ∈ DerivableSequents(D)`.
  Both are expressions of Fm_0 and Class_0, so
  comprehension applies to them, and the diagonal lemma is an ordinary theorem of T. [WHY] There is no code of a derivation and no
  `Prf_T(p, c)`: the induction on derivable sequents is the definition itself, and no step below needs the derivation as a set.
- **The definitions and the closed axioms are a parameter** (Q5). D is the class of the formula codes in a list `l`, written
  `ContextMembers(l)`. `Prov_T(c)` below stands for `Prov_T(ContextMembers(l), c)`, where `l` is the code term of one list: the axioms of T
  without a letter, and the definitions up to that of `Prov_T`. [WHY] Not an arbitrary set: `Prov_T(D, c)` has a code only if D is given by a
  closed term, and T must derive "d ∈ D" for each member d (D3). [WHY] Not a defined constant for the list inside the formula: the code of
  its definition would have to be a member of the list that it defines. A constant may abbreviate the list in statements, outside the codes.
- **One bridge axiom** in F: `∀(φ : Fm). Holds(T, [] ⊢ φ) ↔ ∃D (D ∈ DefinitionLists ∧ Prov_T(D, Enc(φ)))`, φ ranging over
  Fm_0 by R; `DefinitionLists` says that every member of D is the code of a definition of T or of an axiom of T without a letter (Q7). It ends property (ii): `Holds(T, .)` then has its literal derivability meaning on
  Fm_0 (the admissible structure already gives that meaning), and the model article proves the
  bridge from that clause instead of the replacement argument.

## 2. Questions and the recommended answers

| # | Question | Recommended (used unless the operator decides otherwise) |
|---|---|---|
| Q1 | The ticket says "Enc/Dec axioms", but the pedestal has had no Dec since 2026-12-13 (decision `mktd1/dec`, #8242). Bring Dec back? | No. Löb and Gödel II need coding and representability only; Dec is not used. |
| Q2 | How is a variable name coded? | `Enc(‹x›) = ⟨k_var, bits⟩`, where bits is the list of the bits of the name, 8 for each character, highest first, as nested pairs ending in ∅. The pedestal computes the list and writes it with `Bits0000`, ..., `Bits1111`, two for each character; names stay constants (no string expressions). One numeral for the whole name would be a tower of Succ as long as its value. |
| Q3 | How is a defined symbol of Fm_0 coded? | As itself: `⟨k_sym, ⟨bits of its name, list of the codes of its arguments⟩⟩`. The definitions are axioms of T (D7), so `DerivableSequents` uses the defining axioms; unfolding is not needed. |
| Q4 | Does the bridge axiom interact with Credo or Omnis (open in #8259)? | No conflict if Enc, the Enc equations and the bridge axiom are statements of F only. φ is an R-variable, so `Enc(φ)` denotes the code of a tree of Fm_0. Credo admits no free code variable for a theory other than F, so it never moves the bridge axiom into T. |
| Q5 | The definitions are axioms of T (Q3), and `Prov_T` is itself a defined symbol. Which definitions does `Prov_T` use? | Those in a parameter D. A fixed list is impossible: D3 speaks of the code of `Prov_T(c)`, so the definition of `Prov_T` would have to be in the list, and the definition would contain its own code. With a parameter the definition of `Prov_T` contains no code of a definition, and the constant `ProvabilityDefinitions` is defined after it. Unfolding all definitions instead would make every code as large as its unfolded formula. |
| Q6 | A derivation of T may pass through formulas outside Fm_0: the axioms A1-A12, IffFwd, IffBwd, IffIntro and both comprehension axioms begin with `∀(φ : Fm)`, which has no code (step 1). What does `DerivableSequents` contain? | Sequents of Fm_0 only. Each such axiom is a schema: all its instances at codes. The direction `Holds → Prov_T` of the bridge then rests on a fact that the model article must prove: a T-derivation of a sequent of Fm_0 can be written with formulas of Fm_0 only. |
| Q7 | New definitions are added after `Prov_T`. Is the bridge still true for a formula that uses them? | Only if `DefinitionLists` describes the form of a definition (a new symbol, its parameters, a right side with symbols defined before) and is no list of the present ones. This belongs to step 6; steps 4 and 5 need one list only. The axioms of T without a letter are members of D too (step 3c), so `DefinitionLists` admits them; with definitions alone the direction `Holds → Prov_T` would fail. |

Decided (operator, 2026-12-25): the answers to Q1 to Q5 hold. Before step 6 adds the bridge axiom, two proofs must be written and read by a second
reader: that a T-derivation of a sequent of Fm_0 can be written with formulas of Fm_0 only (Q6), and that the bridge stays true for definitions
that are added later, with `DefinitionLists` as it is then defined (Q7). The bridge axiom is trusted, so it would be false if one of them failed. Steps 4 and 5 do not use it.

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
   theorem (`thm_syntax_codes_in_hf`). A symbol step takes any name and any list of terms; `DerivableSequents`
   (step 3) says which symbols have a definition. "Not free" is defined, not "free", and
   substitution is a relation without a pair where a variable would be captured, as in the pedestal: so `DerivableSequents` has no
   negation except the inequality of names. In F: the Enc equations
   give `Fml(Enc(φ))` for each certified φ.
3. **DerivableSequents and Prov_T**: T's axioms and rules on codes. Each rule and each
   axiom schema is a definition of its own, at most 160 symbols, and `DerivationClosed(D, W)` is the conjunction of their names:
   one definition with a clause for each rule would repeat the fault of #8536. `ContextCodes` are lists, so the rules that find a formula
   in a context need `ContextMember(φ, Γ)`. In this order:
   a. contexts: membership, inclusion; four rules for the connectives: assumption, larger context, modus ponens, discharge. With the
      axioms A1-A13, IffFwd, IffBwd and IffIntro the pedestal's other rules for contexts and connectives are theorems about them, as cut is;
   b. the quantifier rules, by `SubstitutionPairs` and `NotFreeCodes`;
   c. the axioms with a letter for a formula or a term, as schemata (Q6). An axiom of T without such a letter is one closed formula of
      Fm_0, as a definition is, so its code belongs to D (Q5) and needs no definition here;
   d. the least class, its closure and induction, `Prov_T(D, c)`; more definitions derive more (monotone in D).
   [WHY] The code of a name has 8 bits for each character, so the code of one axiom with a symbol, written out, is far above 160
   symbols. EncAx writes a name with `Bits0000`, ..., `Bits1111`, two for each character: step 4 must state "D contains the codes of these axioms" by names for the codes of the symbols and of the parts.
4. **Derivability conditions**: section 5.
5. **Diagonal lemma** in T (done, GitHub #7): `thm_diagonal_lemma` in `program/mktd1/library/syntax_code_diagonal.ML`, for every D with
   `DerivesDiagonalSteps(D)` and every formula p, not only for a given one. No function `Sub(c, n)` is used: the relation `DiagonalPairs(y)` has the pairs of a code c and
   the result of putting the code term of c for y in c, and its second part is unique by `thm_substitution_pairs_unique` (`syntax_substitution_unique.ML`)
   and `thm_code_term_unique`. The premise on p, that x can be put for itself, excludes a formula variable with the name x. `DerivesDiagonalSteps(D)` has the premises of 4.7
   about substitution, the facts about code terms, and three closed formulas; a list l as in 4.10 has to supply them.
6. **Löb and Gödel II** (done, GitHub #8): `thm_loeb` and `thm_second_incompleteness` in `program/mktd1/library/syntax_code_loeb.ML`, theorems of T. For a list l
   with the code term k and a formula p with the code term t, in which x and y are not free: from `DerivesLoebSteps(l, k)`, if T derives from l
   "if p is provable from l, then p", then p is provable from l. `DerivesLoebSteps(l, k)` has the premises of D3 and of the diagonal lemma, and three more closed
   formulas: D2, D3 and `DerivesClosure` for the list, all three stated inside. The proof is the usual one: the diagonal lemma for "if x is provable, then p", then D1, D2 and D3.
   The two postulates are deleted. The premise is proved for one list l (GitHub #111): `thm_loeb_steps_of_the_list`, and from it `thm_loeb_of_the_list` and `thm_incompleteness_of_the_list`,
   theorems of T without open hypotheses (`program/experiments/mktd1_loeb_second_list.sh`; the fifth measurement below).

## 4. What does not change

Restriction R (#8260) and stratification stay as they are: Prov_T needs neither a reflective
formula inside T nor an exception to R.

## 5. Step 4 in small steps

Notation: `⌜φ⌝` is the code term of φ, a class term of T without Enc; `D(l)` is `ContextMembers(l)`; a *code term* of a set c is a closed
class term that denotes c, built from ∅, the names `set1`, ..., of the tags and pairs.

**The three conditions, as they are to be proved in T.**

- D1, one theorem for each closed φ of Fm_0 with a proof in T: `Prov_T(D(l), ⌜φ⌝)`, if the definitions and closed axioms that the proof uses are in l.
- D2: `thm_provable_detachment` (`program/mktd1/library/syntax_provability.ML`), for every D. Nothing is left to prove; its two
  premises "is a formula code" are given for a fixed formula by the formation steps.
- D3: `∀l p k t. l ∈ ContextCodes ∧ p ∈ FormulaCodes ∧ ⟨l,k⟩ ∈ CodeTermPairs ∧ ⟨p,t⟩ ∈ CodeTermPairs ∧ DerivesClosure(D(l)) →
  (Prov_T(D(l), p) → Prov_T(D(l), ProvableCode(k, t)))`. `ProvableCode(k, t)` is the code of the formula `Prov_T(D(k'), t')` whose class terms
  k', t' have the codes k, t.

**Corrections to the approach.**

- *Not general Σ_1-completeness.* `Prov_T` is membership in a least class, so its form is "for every class W closed under the rules", which is not
  Σ_1. D3 follows by induction on derivable sequents: for each rule, the closure of `DerivableSequents(D(k'))` is a theorem of T, by D1 its code
  is derivable, and it is instantiated at the code terms of the letters. The same argument is needed for each least class that a rule mentions.
- *A term for each code is needed.* `⌜Prov_T(p)⌝` for a variable p has no meaning: the codes of the terms that denote codes are a relation of their own (4.1).
- *Negative premises.* The induction needs, for each premise of a rule, that T derives it when it is true. That is not automatic for the premises
  that are not memberships in a least class: `ContextInclusion` and `NotFreeInContext` (a universal quantifier) and the inequality of names. Each needs a proof along the list or the name (4.4, 4.6).
- *D1 is a program, not a theorem.* It rebuilds the pedestal's proof of φ as a proof of "the code of φ is derivable". A theorem of T with a
  quantifier over formulas has no code (Q6), so such a theorem is rebuilt again at each of its instances. ReflDec has no code; a proof that uses it is refused.
- *The size of D1 decides whether the plan can be carried out.* The proof of `thm_derivable_sequents_closed` goes through V_ω, and so through the ordinals,
  only to show that ∅ and the numerals are sets; `thm_omega_inductive` gives this directly. Therefore 4.2 comes early, and 4.5 is measured on a small theorem before a large one.
- *D1 and D3 are separate.* D3 has the derivability of the closure theorems as the premise `DerivesClosure(D)`. So D3 can be proved before the program of D1 reaches them.

| Step | To prove or to write | Uses | Hard point | Check |
|---|---|---|---|---|
| 4.1 Code terms (done, #8551) | `CodeTermPairs` in `program/mktd1/library/syntax_code_terms.ML`: the least class with ⟨∅,⌜∅⌝⟩, ⟨setk,⌜setk⌝⟩ for each tag k ≥ 1, and ⟨⟨a,b⟩,⌜⟨s,t⟩⌝⟩ for ⟨a,s⟩, ⟨b,t⟩ in it. Every name, variable, term, formula, list and sequent code has a code term (`thm_syntax_codes_have_code_terms` and the theorems beside it); it is the code of a term, no name is free in it, a code term of a pair is made from code terms of its parts (`thm_code_term_of_pair`), and it is unique (`thm_code_term_unique`) | `LeastClassKit`, `thm_syntax_code_induction`, `thm_dunaev_opair_injective`, `lem_dunaev_pair_not_empty`, `lem_dunaev_pair_no_empty_member`, `memberOfNumeral` | a pair is no numeral (every numeral after ∅ has the member ∅, a Dunaev pair has not); `set0` has only the code term ⌜∅⌝, or uniqueness fails | InT on each theorem |
| 4.2 Short proofs of sethood (done, #8552) | in the closure theorems, ∅ and `set1`, ... are sets as members of ω, without V_ω; the statements stay | `thm_omega_inductive`, `numeralInOmega` (`syntax_codes.ML`) in place of `thm_hf_empty_member`, `numeralInHf` | none known; the shared helper `build` serves V_ω and sethood, only the second changes | `tools/check_selected.sh --mktd1` on the changed theorems; fewer cited theorems (`ThmWithPrf.prev_proofs`) |
| 4.3 The calculus on codes (done, #8553) | `SyntaxCalculusKit` (`program/mktd1/library/syntax_calculus.ML`), whose theorems are `Γ ⊢ ⟨g, p⟩ ∈ DerivableSequents(D)`, with one function for each rule of `DerivationRules`; `SyntaxCodeSubstitutionKit` (`syntax_code_substitution.ML`), which computes ⌜φ[t/x]⌝ for a fixed φ and proves the premise `TermInstance` of the quantifier rules. `freshCodeInstance` proves `FreshInstance` for a fixed φ and two names, and refuses a name that is free or would be captured; `freeOfContext` proves `NotFreeInContext(y, g)` from the members of g, by `thm_not_free_in_longer_context` | `thm_derivable_sequents_closed`, `thm_code_term_not_free`, `thm_substitution_pairs_closed` | for a fixed φ and a variable t with ⟨c,t⟩ in `CodeTermPairs`: the pair ⟨⌜φ⌝, ⌜φ[t/x]⌝⟩ is in `SubstitutionPairs`; no capture, since no name is free in t | each function is used once when its file is loaded |
| 4.4 Names and sorts (done, #8554) | `thm_derives_name_codes`, and the same for variables, terms, formulas and lists of terms (`program/mktd1/library/syntax_code_sorts.ML`): if the closed formulas for the formation steps are provable from D (`DerivesNameSteps(D)`, `DerivesVariableSteps(D)`, `DerivesSyntaxSteps(D)`) and c ∈ NameCodes, then for each code term s of c the formula s ∈ NameCodes is provable from D (`DerivesMember(D, c, ⌜NameCodes⌝)`). `thm_derives_names_unequal` (`syntax_code_inequality.ML`): if `DerivesPairFacts(D)`, then for names c ≠ d with code terms s, t, ¬ s = t is provable from D. The loading of the second file proves the closed formula of each premise in T and compares its code with the code in the premise; 4.10 has to derive these codes from the list l | 4.1, 4.3, `thm_name_codes_induction`, `thm_syntax_code_induction` | the inequality: a name without its first bit is no name, so the induction is over `BitLists`, which contains the names | InT |
| 4.5 D1 (done, #8555) | a program from a proof of φ in T to `Prov_T(D(l), ⌜φ⌝)`, one named theorem for each cited theorem (`program/experiments/mktd1_proof_codes.ML`) | 4.3; `ThmWithPrf.prf`, `named_theorem` | instances of theorems with a quantifier over formulas; the size | D1 for `thm_derivable_sequents_closed` is proved in 24 seconds, with the code that `Enc` gives (figures below the table) |
| 4.6 Contexts (done, #8556) | `program/mktd1/library/syntax_code_contexts.ML`: `ContextMembers(l)`, and if `DerivesContextSteps(D)`, then T derives the true facts of `ContextCodes`, `ContextMemberPairs`, `ContextMembers`, `ContextInclusion` and `NotFreeInContext` at every code term (`thm_derives_context_codes`, `thm_derives_context_member_pairs`, `thm_derives_context_members`, `thm_derives_context_inclusion`, `thm_derives_not_free_in_context`). The loading proves each closed formula of the premise in T and compares its code, as in 4.7 | 4.4, 4.7 for `NotFreeInContext`, `thm_context_member_pairs_induction` | the two premises with a universal quantifier, by induction on the list g | InT |
| 4.7 Not free, substitution (done, #8557) | `program/mktd1/library/derives_not_free_codes.ML`: `thm_derives_not_free_codes`: if `DerivesNotFreeSteps(D)`, then for a name x with code term t and c ∈ NotFreeCodes(x) the formula s ∈ NotFreeCodes(t) is provable from D for each code term s of c. `thm_derives_substitution_pairs` (`derives_substitution_pairs.ML`): if `DerivesSubstitutionSteps(D)`, the same for z ∈ SubstitutionPairs(x, s). The premises are conjunctions of closed formulas, one for each rule of `NotFreeClosed` and `SubstitutionClosed` and each case (the bound variable is x, or another name). The loading proves each of these formulas in T and compares its code with the code in the premise; 4.10 has to derive these codes from the list l | 4.4, `thm_not_free_codes_induction`, `thm_substitution_pairs_induction` | one case for each clause of the closure conditions; a formula is written once, for codes and for formulas (`SyntaxStepShapeKit`) | InT |
| 4.8 Axioms (done, #8558) | `program/mktd1/library/derives_logical_axioms.ML`: `thm_derives_logical_axioms`: if `DerivesAxiomSteps(D)` and `LogicalAxiom(z)`, then T derives `LogicalAxiom(t)` at each code term t of z. The premise has one closed formula for each form of an axiom (30), all made from the tables of the axioms by one program. The names of the five symbols in them are parameters, with their code terms. The loading proves each formula in T and compares its code, as in 4.7 | 4.4, 4.7, `axiomTable` of `syntax_axioms.ML` | the existential letters of a schema get their code terms by 4.1; one program over the table, no proof by hand for each schema | InT |
| 4.9 D3 (done, #8559) | `program/mktd1/library/syntax_code_provability.ML`: `thm_provable_is_provable`, with `ProvableCode(ContextMembersCode(k), t)` for `ProvableCode(k, t)`; the premises that l is a context and p a formula are not needed. It is an instance of `thm_derives_derivable_sequents`, where the class of the axioms on the inside is not that of the premise: if `DerivesClosure(D)` and T derives "p is in a" for each p in E, then T derives "z is in DerivableSequents(a)" for each derivable sequent z of E. `DerivesClosure(D)` has the premises of 4.6 and 4.8 and 13 closed formulas: one for each rule (two for axioms), and the formation of `TermInstance`, `FreshInstance` and `Provable`. The loading proves each formula in T and compares its code, as in 4.7 | 4.4 to 4.8, `rulesI` of `syntax_provability.ML` | the letters that disappear in a rule get a code term by 4.1, and the result is read by the inversion in 4.1 | InT; no statement over 160 symbols |
| 4.10 The list of T (done, #8560) | the list l; `DerivesClosure(D(l))` by D1 (`program/experiments/mktd1_closure_list.ML`) | 4.2, 4.5, 4.9 | the size; the list holds the definitions that the closure theorems use, not only those up to `Prov_T` | `thm_closure_of_the_list`: `DerivesClosure(D(l))` for one list l of 663 definitions and closed axioms, and `thm_provable_is_provable_from_list`: D3 for this l without that premise. Both are theorems of T without hypotheses |

**The third measurement of 4.5, and that of 4.10** (2026-12-28, `--maxheap 10000`). Each result now has the code that `Enc` gives for the formula, whatever the size.

| Theorem | Nodes | Time | Before |
|---|---|---|---|
| `lem_dunaev_ordered_pair_expanded` | 5701 | 6.3 s | 9.8 s |
| `thm_dunaev_pair_set` | 16284 | 13 s | 58 s |
| `thm_derivable_sequents_closed` | 35086 | 24 s | 391 s |
| `thm_closure_of_the_list`: 107 cited theorems and 183 closed formulas | 1.34 million for all 187 closed formulas | 9 minutes of proving, 12 GB | did not end |

- The pedestal finds a definition by its name and by its symbol (`06_definitions.ML`), not by a walk through the list; that walk was about 80% of the time.
- A table of proof nodes takes the whole names of the cited definitions into its hash (`node_hash` in `07_theorems.ML`); with their lengths alone, thousands of nodes had one hash.
- A constant for a code is written out by the equality of the parts, with one rewrite at the end (`provableAt`). Before, each constant rewrote the whole statement, and one long axiom took more than 10 GB.
- Equal parts of the stored proofs are merged before they are saved (10 GB became 2 GB), and the tables of a finished proof are emptied.

**The fourth measurement** (2026-12-29, the present library, `--maxheap 11000`): `thm_closure_of_the_list` with its 183 closed formulas is proved in 2.5 minutes, in one piece with a peak of 10.5 GB.

- The pedestal finds a named theorem by a hash of its name (`07_theorems.ML`). The walk through the list of names was about 80% of the time.
- A finished proof is checked for T, as `InT` does, and then deleted (`release_proof`). The merging of equal parts before a state is saved is gone: it is not needed, and with larger tables it did not end.
- The facts about codes (sorts, free names, substitutions) are forgotten when there are 100,000. With all of them, the 4.2 million nodes for Löb's theorem would need about 30 GB.

**The fifth measurement** (2026-12-30, GitHub #111): the premise of `thm_loeb` for one list l of 2,186 definitions and closed axioms. 189 closed formulas and 230 theorems for the
inside cite 11,670 theorems with 4.1 million nodes. All of them are proved from l in about 75 minutes of proving, with a peak of 13 GB; the stored states take about 9 GB. The assembly takes 9 minutes.

- A finished part of a derivation with 30 steps or more gets a name, and its proof is checked and deleted; shorter parts are forgotten after a while and made again when needed. Before, the tables held each
  step of the theorem in work, and `thm_derives_substitution_pairs` (359,000 nodes, 1.8 million with its aliases opened) did not fit into 13 GB. Now it takes 19 minutes.
- A derivation is found again by its formula and its context, not by its node in the proof.
- `node_hash` in `07_theorems.ML` computes with words. With `mod` on int it took 60% of the time; the checked load of the library went from more than 4 minutes to 3:08.
- D3 is used for the short code of each closed formula, not for the code written out: some have too many symbols for that.

**The second measurement of 4.5** (the same program, 2026-12-28): D1 for `thm_derivable_sequents_closed` is proved in 6.6 minutes with a peak of 3.5 GB (`--maxheap 3300`),
and all named theorems of that process, the new ones included, derive their statements again from the stored proofs (102 s).

| Theorem | Nodes | Time to the last theorem; whole run | Nodes of the results, each theorem by itself | Peak memory |
|---|---|---|---|---|
| `thm_eq_refl` | 71 | 0.4 s; 0.5 s | 2.8 thousand (before: 44) | 1.9 GB |
| `lem_dunaev_ordered_pair_expanded` | 6858 | 5.7 s; 9.8 s (before: 61 to 73 s; 113 to 135 s) | 0.44 million (before: 5.7 to 5.9) | 2.1 GB (before: 3.6 to 4.8) |
| `thm_dunaev_pair_set` | 17786 | 37 s; 58 s (before: 395 s) | 1.34 million (before: 16.8) | 3.1 GB (before: 5.4) |
| `thm_syntax_codes_closed` | 28788 with the cited theorems (before: about 88 thousand) | 219 s; 305 s | 2.0 million | 3.3 GB |
| `thm_derivable_sequents_closed` | 37353 (before: 96169) | 243 s; 391 s | 2.6 million | 3.5 GB |

- Three changes. (1) Each rule has a form with a letter for each written code and the equation of the letter as a premise (`SyntaxNamedCodeKit`), so no step rewrites a constant
  into its definition. (2) Names are compared by half letters, with one lemma for each pair of different half letters (`SyntaxNameStepKit`); before, one inequality cost about 1200 nodes.
  (3) `thm_syntax_codes_closed` has 6839 nodes and not 69818, with the same statement and the same axioms: one lemma for each number of parts, the clauses of `SyntaxClosed(T,F,L)`
  taken apart once, and the proof that a numeral is a member of omega shared between the numerals.
- What holds the memory: the proof terms. The store of named theorems keeps the statement and the whole proof of each entry, so naming releases nothing. The tables of the program hold facts whose proofs
  are parts of these proofs. For `thm_dunaev_pair_set`, after (1) and (2), the proofs were 984 MB, and 128 MB after `PolyML.shareCommonData`: seven eighths were equal copies of formulas.
  The program does not call it, since the target fits without it; it is the reserve for a larger case.
- The time grows faster than the nodes: a new definition and the check of a definition in `InT` walk the list of all definitions, and there is one definition for each code.
  At this size this costs minutes; a table by names in the pedestal would remove it (done since, see the third measurement).

**The first measurement of 4.5** (`program/experiments/mktd1_proof_codes.ML`, `--maxheap 3300`, after the library; the process with the library alone takes
1.9 GB). "Nodes" are distinct proof nodes, with the cited theorems; the nodes of the results are counted for each theorem by itself, so shared facts count more than once.

| Theorem | Nodes | Cited theorems | Definitions and axioms | Time | Nodes of the results | Peak memory |
|---|---|---|---|---|---|---|
| `thm_eq_refl` | 71 | 0 | 2 | 0.3 s | 44 thousand | 1.9 GB |
| `lem_dunaev_ordered_pair_expanded`, codes written out | 6858 | 4 | 34 | 383 s | 1.7 million, larger ones | not measured |
| the same, a constant for each code | 6858 | 4 | 34 | 86 s | 5.7 million | not measured |
| `thm_dunaev_pair_set`, a constant for each code | 17786 | 13 | 88 | 395 s | 16.8 million | 5.4 GB |
| `thm_derivable_sequents_closed` | 96169 | 19 | 138 definitions, 5 axioms | not run; `thm_syntax_codes_closed` alone did not end in 600 s | about 90 million (estimate) | about 20 GB (estimate) |

- The estimate is linear in the nodes: 96169 is 5.4 times 17786, so about 36 minutes, if the memory does not end first; it does end, since 3.5 GB above the library times 5.4 is 19 GB.
- The dominant cost is memory, not search. An instance of a theorem copies the terms that were put in before; with the codes written out one step of the
  calculus cost about 200 kB. A constant for each code makes the statements short, and what remains is the rewriting between a constant and its definition, about 900 nodes of
  the result for each node of the proof. The next change to try is a lemma for each rule whose premise is the equation of the constant, so that no step rewrites.
- 69818 of the 96169 nodes are the proof of `thm_syntax_codes_closed`. A shorter proof of this one theorem saves more than any change of the program.
- Every constructor in the proofs for `thm_derivable_sequents_closed` is translated. Refused, with the name of the rule: `A0`, `EpsIndAx`, `IfDef`, `SigmaAx`, `SigmaClassAx`,
  `ZetaAx`, `ZetaClassAx`, `BinderDef`, `EpsChoiceAx`, `EpsClassAx`, `ReflDec`, `EncAx`, `Omnis`, `Credo`; and formulas with ε, a binder symbol, a let or a substitution.
- A definition with other names for its bound variables is another formula, so each variant that a proof uses is in l: 138 variants of 77 definitions.

Order: 4.1 and 4.2, then 4.3, then 4.4 and 4.5; 4.7, 4.6, 4.8, 4.9; 4.10 last. The diagonal lemma (step 5) needs 4.1 and 4.3, but not D3.

The steps 4.3, 4.4, 4.7 and 4.8 have one case for each clause of `def_syntax_closed`, `def_not_free_closed` and `def_substitution_closed`, so #8536
comes before them. 4.1 needs of `def_syntax_closed` only that all codes are built from ∅, tags and pairs; 4.2 does not depend on it.
