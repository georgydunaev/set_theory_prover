# Obelisk FACTBOOK

What the entities of the Obelisk project **are**. This file contains definitions and fixed design
decisions only. It does not contain:
- counts or "verified" status (see the generated reports, `docs/generated/`);
- display rules (see `docs/want/PRESENTATION_RULES.md`);
- concrete notation tables (see `NOTATION.txt`);
- commands and rules of work (see `PROJECT.dev.md`).

**Maintenance rule.** The FACTBOOK and the code must agree. When they disagree, fix whichever is
wrong in the same commit and say so in the commit message. Every name cited here must exist in the
code (`git grep` it before writing it).

---

## 1. ZFCT, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3, BASE, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, Metamath

**Proof assistants and their pedestals.** NBGT, MKTDS, MKTD1A, MKTD3 and BASE have a pedestal each. MKTD2 has
none of its own: it is the part of MKTD3 that a strict check accepts. **The theories given as theory
files**, ZFCT, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, Metamath, have no pedestal; the type checker of theory files checks them by the rules they declare. MKTD1B (`program/obt/mktd1b.obt`) is no further system, but an experimental second form of the class theory of MKTD1A (decision `mktd1/two-outlines`). All are listed in the order of the heading (operator, 2026-12-17).
**One extension, one theory** (operator, 2026-12-21). A source file is of the one theory its extension
names: `.mktd1` of MKTD1A, `.mktd2` of MKTD2, `.mktd3` of MKTD3, `.nbgt` of NBGT, `.mktds` of MKTDS, `.zfct` of ZFCT. A file
that has a `theory` line names that theory there, once, as its first declaration; another name is refused
(`mktd1_reader.ML`, `pedestal_term_reader.ML` `theoryOfPath`, `proof_expression_reader.ML` `theoryLevelNamed`).
`NBGT.nbgt` and `ZFCT.zfct` are written by the generator of their system and are not read back. A theory
file (`.obt`) is the format in which every theory meets (decision `mktd3/two-stages`): it names its own
theory inside.

**NBGT** (operator, 2026-12-13) is a minimalistic implementation of the finite axiomatization of NBG
(von Neumann–Bernays–Gödel class theory) with Tarski's axiom: classical first-order logic with
equality over classes in Hilbert style (seven axiom schemas of logic, modus ponens and
generalisation; natural deduction is derived outside the pedestal), an abstract type `thm`, function
symbols for the classes the axioms provide (pair, complement, choice, universe, ...), and a
finite list of axioms of the theory about terms built from them, without a schema
(`program/nbgt/nbgt_pedestal.ML`: `NBGTLanguage.axioms`, `NBGTPedestal`). It is predicative: it has no
class comprehension for formulas that quantify over classes, so it does not implement the core of
the MKTD systems, and no equivalence with them is claimed. It shares no code with `program/mktd3/surface/`,
the reader and translator of `.mktd3` proof expressions, or with the proof expressions of `program/mktd3/library/nbg_*.ML`.
Axiom sources and choices: `program/nbgt/nbgt_pedestal.ML.dev.md`.

**MKTDS** (operator, 2026-12-24; S for schematic) is the core of the MKTD systems, Morse–Kelley class theory with global choice
and Tarski's axiom, with schemes and without quotation, antiquotation and `Holds` (`program/mktds/mktds_pedestal.ML`). A statement
may contain metavariables for variables, class terms and formulas, and substitutions `P[t/x]` that are not yet carried out.
- A **theorem scheme** consists of side conditions, hypotheses and a conclusion: each instance whose side conditions hold is a
  theorem. A **theorem** has no metavariables and no open side condition. Axiom schemes likewise.
- The languages of terms and formulas contain all symbols. The connectives and quantifiers (also ∃!, "for all sets x", ∀x ∈ A and ∃x ∈ A)
  are primitive and have introduction and elimination rules. ∧ and ∨ take any finite list of formulas, also an empty one. One sentence defines a constant, function symbol or predicate symbol
  (`MKTDSPedestal.definition`). There are no definition schemes.
- There are three side conditions: x and y are different; x is not free in e; t is free for x in e.
- In a proof without metavariables, the pedestal decides the side condition of each step by a rule, an axiom or a definition. The use of
  a theorem scheme leaves the side conditions of the instance open. Each is removed by a theorem of MKTDS, its **metalemma**: the
  condition as a formula about codes, which are sets (`MKTDSPedestal.statement`, `discharge`).
- Bound variables have names, as in MKTD1A. The axioms are those of BASE: with all definitions unfolded they are the same formulas
  (`tests/mktds_pedestal.ML`). They are not the axiom list of MKTD1A, and no equivalence with MKTD1A is claimed.

Choices: `program/mktds/mktds_pedestal.ML.dev.md`.

**BASE** (operator, 2026-12-13) is a minimal checker for the core that the MKTD systems extend:
Morse–Kelley class theory with global choice and Tarski's axiom. It has no axiom schema: each
axiom of logic and of the theory is a single formula, some with metavariables, and the
rules are modus ponens, generalisation, and instantiation of a free name by a term and of a
metavariable by a formula (`program/base/base_pedestal.ML`: `BaseLanguage.logic_axioms`,
`BaseLanguage.axioms`, `BasePedestal`). The terms are variables, class terms `{x | p}` and the choice
term; class comprehension is impredicative. Every other notion is an abbreviation, so a definition
adds no principle. There is no antiquotation, and no metatheorem about BASE is formalised in BASE.
No equivalence with MKTD1A is proved. Choices:
`program/base/base_pedestal.ML.dev.md`.

**ZFCT** (operator, 2026-12-17) is the set theory ZFC with Tarski's axiom, in classical first-order
logic with equality: every variable stands for a set, and there are no classes, constants or function
symbols. It is given by its axioms (`docs/reference/rules/zfct_axioms.tex`) and by the theory file
`program/obt/zfct.obt`, which states them with the rules of logic. NBGT is
conservative over ZFCT (`docs/explain/papers/nbgt/nbgt_and_zfct.tex`, on paper).
The continuum hypothesis is the defined sentence `CH` of the theory file, not an axiom. With Con(T) for "T is consistent":
Con(ZFCT) ⟶ Con(ZFCT + CH) ∧ Con(ZFCT + ¬CH), `docs/explain/papers/zfct/` (on paper). For Con(ZFCT + CH), `texts/continuum_hypothesis/` proves the axioms
of ZFCT and CH in the constructible sets; two inductions, on derivations and on formulas, stay on paper. That ZFC + CH is consistent is proved in Lean, by forcing: `consistent_ZFC_CH` in
`formal/lean/ContinuumHypothesis/Main.lean`.

**ROCQ**, **LEAN3** and **LEAN4** (operator, 2026-12-17 and 2026-12-25) are the type theories of the proof assistants
Rocq, Lean 3 and Lean 4. Each is given by its rules (`docs/reference/rules/rocq_rules.tex`, `lean_rules.tex`) and by a theory
file (`program/obt/rocq.obt`, `lean3.obt`, `lean4.obt`), which has instances of the scheme of inductive types,
not the scheme. ROCQ has cumulative universes and no axioms. LEAN3 and LEAN4 have no
cumulativity; they have definitional proof irrelevance (in the file only an axiom about equality, `proof_irrel`),
quotients and three axioms. LEAN3 is the theory of Carneiro's thesis; LEAN4 is that of Lean 4.38, which has eta for
structures, eliminates `Acc` only into propositions, and has no quotient that is a proposition. There is no `.mktd3` theory of these names, and no theorem of the MKTD systems
is proved again in them. `formal/rocq/`, `formal/lean/` and `program/base/base_rules.v` are something else: text
for the programs Rocq and Lean.

**HoTT** (operator, 2026-12-19) is homotopy type theory after the appendix of the HoTT book. It is given by its rules
(`docs/reference/rules/hott_rules.tex`) and by the theory file `program/obt/hott.obt`. Its only axiom is univalence;
function extensionality is the theorem `funext`. Univalence contradicts the uniqueness of proofs of equality, so nothing proved
with it may be used in a system that has this uniqueness. The file has no higher inductive types.

**DIHoTT**, homotopy type theory with a directed interval (operator, 2026-12-27), is simplicial homotopy type theory, a directed type theory by Riehl and Shulman. It is given by its rules
(`docs/reference/rules/dihott_rules.tex`) and by the theory file `program/obt/dihott.obt`, which uses `hott.obt` and adds a directed interval with its axioms.
Excluded middle contradicts its rules (`no_excluded_middle`), so nothing proved with them may be used in ZFCT, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3 or BASE.
Its use and its price: `docs/explain/SIMPLICIAL_TYPE_THEORY.md`.

**AnTT** (operator, 2026-12-19) is the type theory of Anthropic's proof assistant AnTT, a predicative Cartesian cubical type
theory, after its description in the repository `anthropics/rattle` (`antt/docs/kernel/theory.md`). It is given by its rules
(`docs/reference/rules/antt_rules.tex`) and by the theory file `program/obt/antt.obt`, which has no axiom: function extensionality
and the path `ua` between equivalent types are theorems. The file is a part of that theory; the article lists what is left out.
The pedestal of AnTT is a program of Anthropic and no part of this repository.

**HiObTT** (operator, 2026-12-25) is higher observational type theory, by Altenkirch, Kaposi and Shulman; the theory is work in progress.
It is given by its rules (`docs/reference/rules/hiobtt_rules.tex`) and by the theory file `program/obt/hiobtt.obt`, written after the
documentation of the proof assistant Narya and slides of Shulman. It has no interval: the equality of two elements computes by the form of
their type, and an equality of types is a one-to-one correspondence. The file has no axiom: path induction, function extensionality and the equality `ua` of
equivalent types are constructed in it.

**CuAgda** (operator, 2026-12-25) is the cubical type theory of Cubical Agda, after the paper of Vezzosi, Mörtberg and Abel. It is given by its rules
(`docs/reference/rules/cuagda_rules.tex`) and by the theory file `program/obt/cuagda.obt`, which has no axiom. Its interval has minimum, maximum and
reversal, which the interval of AnTT does not have. Both files are a part of their theory; the articles list what is left out.

**SimplexTT** (operator, 2026-12-27) is the type theory of the simplexes of every dimension, a directed type theory whose rules `tools/theory_factory.py`
wrote from the category of simplexes. It is given by its rules (`docs/reference/rules/simplextt_rules.tex`) and by the theory file `program/obt/simplextt.obt`,
which uses `program/obt/categories/simplexes_theory.obt` and has no axiom. The rules of the simplexes are proved to hold in the simplicial sets; for functions, equality,
numbers and a part of the induction over the point this is argued on paper. It has no univalence. `docs/explain/THEORY_FACTORY.md` explains the factory.

**ISABELLE** (operator, 2026-12-25) is the logic of the proof assistant Isabelle, release Isabelle2026: the framework Pure, intuitionistic
higher-order logic with implication, universal quantification and equality, and in it the object logic HOL, given by types, constants and axioms,
as Isabelle gives it. It is one system. It is given by its rules (`docs/reference/rules/isabelle_rules.tex`) and by the theory file
`program/obt/isabelle.obt`. The types are simple types with type variables, not types of a dependent type theory: no type depends on a term. The
file has one type class, that of the types of HOL, and one type definition, that of the natural numbers, not the schemes of either; overloading is
left out. That equivalent formulas are equal is the theorem `iffI`, not an axiom.

**Metamath** (operator, 2026-12-25) is the language of Norman Megill for proofs of any formal system, with a part of the axioms of its database
`set.mm`. The language has one rule, simultaneous substitution under conditions on disjoint variables, and knows no logic: logic and ZFC set
theory are axioms of the database. The system is given by its rules (`docs/reference/rules/metamath_rules.tex`) and by the theory file
`program/obt/metamath.obt`, whose head names the version of `set.mm`. Its variables stand for expressions, so every theorem is a scheme, and
nothing binds a variable: that x does not matter in φ is said by the condition that they are disjoint, a premise in the file. The premises on
disjoint variables are proved by terms, where the verifier of Metamath computes them; the article lists the other differences and what is left out.

**The three MKTD systems** (operator decision 2026-12-09, #8229–#8232). **MKTD1A** is the
sequent-calculus system. **MKTD3** is the dependent-type system that was called MKTD2 until
2026-12-09; it is kept as a deliberate exception to "every type is a predicate on classes" (it has
`Class → Class` and the large hierarchy `LargeType i`). The new **MKTD2** obeys that principle, so
that it can be modelled inside MKTD1A. It shares the MKTD3 pedestal: a record is in MKTD2 when the
MKTD3 checker accepts it, the strict pass finds no violation of the rules R1–R7
(`docs/reference/rules/mktd2_rules.tex`, `DependentTypeChecker.strictViolations`), and every declaration and
record its proof uses is in MKTD2 (#8233: MKTD2 uses `pst_funext_small`, not `pst_funext`). Membership is decided
once, in `program/mktd2/mktd2_classification.ML`; a record with metavariables for types, predicates or operations is a schema
("Thm Schema", a label of MKTD2 only: in MKTD3 the parameters are ordinary bound variables). Every
MKTD2 record is also an MKTD3 record, so it has two pages: under `MKTD3/` with all MKTD3 records and
under `MKTD2/` with the MKTD2 records (operator, 2026-12-09; `docs/generated/MKTD2_STRICT_REPORT.txt` lists
the classification). The system names are
written once, in `program/shared/libs/system_names.ML`.

**MKTD1A and MKTD3** are the formal systems developed in Obelisk. Their shared **core** is Morse–Kelley class theory with
global choice and Tarski's axiom of universes. The core includes its definition mechanisms, so also
definitions such as the Dunaev pair (section 7; decisions `mktd1/core` and `mktd3/core`). To the core the project adds **extensions**: new
principles of its own, listed and classified in `docs/reference/extensions.txt`. The letters recall Morse, Kelley, Tarski and Dunaev.
Use MKTD1A or MKTD3 for the relevant system, and name both when a statement applies to both.
The systems share a mathematical domain and differ in their primitive judgment.

| | MKTD1A | MKTD3 |
|---|---|---|
| Primitive judgment | sequent derivability `(T, Γ ⊢ φ)` | typing `p : A` |
| Logic | classical sequent calculus | dependent type theory, propositions as types; **classical** (the context postulates `pst_dneg_elim` and `pst_peirce`); `True` is defined; `False` is a type with the one constructor `false_intro : (Π(P:Prop). P) → False` and the eliminator `false_elim`; it has W-types; the context also postulates `pst_funext` and `pst_proof_irrelevance` (both true in the set model) |
| Proof objects | derivation trees `Prf` | λ-terms |
| Trusted proof checker | `program/mktd1/pedestal/` (`structure ThmWithPrf :> THM_PEDESTAL`, `Thm` abstract) | `program/mktd3/pedestal/` (its files: section 13) |
| Theorem library | `program/mktd1/library/` (`foundations.ML` loads its libraries; `entries.ML`) | `program/mktd3/theories/*.mktd3` (`library.mktd3` reaches all of them), read by `program/mktd3/library/verified_theorems.ML` |

Names: `MKTD1A-theory` / `MKTD3-theory` (the theories), `MKTD1A-system` / `MKTD3-system` (the
implementations; `-prover` is a synonym), `MKTD1A-framework` / `MKTD3-framework` (the logical
frameworks).

The parts of MKTD3 and the names used for them (decision `mktd3/part-names`). A program is named
by what it reads and what it produces or decides: a **translator from X to Y** changes the
representation and decides nothing; a **checker of X** decides. A checker is always named with what it
checks: type checker, proof checker, termination checker, definition checker. Only the MKTD3 pedestal checks a
theorem against MKTD3 (decision `mktd3/two-stages`).

| Name | What it is | Program |
|---|---|---|
| MKTD3 pedestal (checker of MKTD3 pedestal terms) | decides whether a pedestal term has a type in a context | `DependentTypeChecker.check` (`program/mktd3/pedestal/dependent_typechecker.ML`) |
| pedestal-term notation | the part of a `.mktd3` file whose proofs are pedestal terms (`term theorem NAME : TYPE := TERM;`, `axiom`, `definition`); the MKTD3 library is written in it | read by `program/mktd3/theories/pedestal_term_reader.ML` |
| proof-expression notation | the part of a `.mktd3` file whose proofs are proof expressions (`theorem NAME (BINDERS) : FORMULA = PROOF;`), as in `examples/` | read by `program/mktd3/surface/proof_expression_reader.ML` |
| type inference of proof expressions | infers the types of a proof expression; they guide the translation and the MKTD1A display; it decides nothing | `ProofExpressions.typeCheck` (`program/mktd3/surface/proof_expressions.ML`) |
| translator from proof expressions to pedestal terms | a binder over sets becomes a binder over classes with an `isSet` hypothesis; a cited postulate becomes its proof in the library, or is refused when the library has none | `ProofExpressionToPedestal` (`program/mktd3/surface/proof_expression_to_pedestal.ML`) |
| translator of statements between MKTD1A and MKTD3 | translates statements and compares them; transfers no proof | `program/bridge/variant_bridge.ML` |
| translator from `.mktd3` to `.obt` | writes a theory file from what the MKTD3 pedestal accepted, with the rules it uses (end of stage 1) | `program/mktd3/theories/mktd3_to_obt.ML`, `library_to_obt.ML` |
| type checker of theory files | checks a `.obt` file by the rules that file declares or uses (stage 2); not a pedestal | `program/obt/obt_type_checker.ML` |
| termination checker of theory files | says of a function of a `.obt` file that computing it certainly ends, or that this is not known; decides nothing about theorems | `program/obt/obt_termination.ML` |
| translator from the SML libraries to `.mktd3` | PLAN 11 step 5; not written | none |

A proof expression counts only when the MKTD3 pedestal accepts its translation (operator decision
2026-11-26, as in Lean and Rocq). The translator has a rule for every form of proof expression; an
axiom of the type inference that MKTD3 does not postulate stands for its proof in the library.
- MKTD3 constants resolve in the signature supplied to a checking invocation; local binders
  extend a separate variable context. Binder extension preserves dependencies in earlier
  context entries by freshening colliding names (`dependent_typechecker.ML`).
- In MKTD3, `z ∈ UPair a b ⟺ isSet z ∧ (z = a ∨ z = b)` and
  `z ∈ Inter A ⟺ isSet z ∧ ∀y (y ∈ A ⟶ z ∈ y)`. Because of `isSet z`, neither reflexivity (`a = a`)
  nor a vacuous condition (`A = ∅`) makes a proper class a member.
- MKTD3 formulas live in `Prop`. The existential is the impredicative
  `∃x:A. B := Π C:Prop. (Π x:A. B → C) → C` (`DependentEval.existsP`, like `Or`); `Σ` is for
  data and for the conjunction of two propositions (#8096).

## 2. Theories (`datatype Theory_p`, `program/mktd1/pedestal/typetheory.ML`)

| Constructor | Symbol | Meaning |
|---|---|---|
| `IpTau` | 𝒯 | the base theory: recursively axiomatizable; assumed consistent (the foundational assumption, below) |
| `IpFau` | ℱ | the theory of the intended model M (all statements true in M; M is defined below): a complete extension of 𝒯; not recursively axiomatizable |

A variable of sort `Theory` (shown as 𝒲) ranges over 𝒯 and ℱ. Statements "for any theory" are
written `∀(𝒲 : Theory). …`; there is no constant for an arbitrary theory.

**The intended model, and what is assumed and proved about it** (details:
`docs/reference/models/mktd1_model.tex`, section "Admissible structures"; decided 2026-11-30, GitLab #8124).
- *Admissible structures.* An admissible structure is a model of the object-level axioms of the
  pedestal (classes, sets, membership) in which the reflective vocabulary has its literal meaning:
  quotation, antiquotation, `FV`, `IFV`, `FFI`, `NFV` mean what they say about syntax, and
  `Holds(W, S)` is true exactly when S holds in W (for 𝒯: follows in first-order logic from the
  axioms of 𝒯; for ℱ: is true in the structure).
- *The intended model* M is one admissible structure, fixed but arbitrary, and ℱ = Th(M).
  Informally, M is the universe of classes the axioms are meant to describe. Mathematically
  nothing depends on which admissible structure is fixed: soundness (below, with its
  limits) says that every derivable statement holds in all of them.
- *Assumed, not proved* (the **foundational assumption**): an admissible structure exists.
  The article argues on paper: if κ is an inaccessible cardinal that is a limit of
  inaccessible cardinals, the elements of V_κ as sets and the subsets of V_κ as classes form one. So the
  assumption follows in ZFC from the existence of such a κ, which is itself assumed. The consistency of ZFC with such a
  cardinal is a weaker hypothesis: it does not give an admissible structure, only the relative consistency below.
- *Proved on paper, not yet reviewed by a second reader:* soundness for every admissible structure, for derivations in
  the fragment L_R (#8334), and the existence claim above (`mktd1_model.tex`). Together they give relative consistency:
  if ZFC with such a cardinal is consistent, no derivation in L_R derives `(ℱ, [] ⊢ ⊥)`.
- *Limits of the claim:* Gödel's second incompleteness theorem (Gödel II) concerns self-consistency for a sufficiently strong,
  consistent, effectively axiomatised theory with an appropriate arithmetised provability
  predicate and derivability conditions. It does not forbid external consistency proofs or
  proving that a program implements a specification. No complete implementation-correctness
  theorem is supplied here; existing models and tests have the limits stated in
  `formal/lean/README.md` and `docs/generated/EVIDENCE_REGISTER.txt`. See `docs/want/REQUIREMENTS.txt` R03.
- Why ℱ must be the theory of a structure and not just a consistent completion of 𝒯: some
  consistent completion of 𝒯 contains `Holds(𝒯, [] ⊢ ⊥)` (Gödel II), and with it `Credo` would
  derive `(𝒯, [] ⊢ ⊥)`.

𝒯 is recursively axiomatised and incomplete; ℱ is complete and not recursively axiomatised. The
axioms, definitions and logical rules belong to 𝒯; only the reflection rules are specific to ℱ
(operator, 2026-12-03, departure D7):
- `Omnis`: from a derivation of `(W, Γ ⊢ φ)` infer `(ℱ, [] ⊢ Holds(W, Γ ⊢ φ))`. The premise may have
  free variables of the sorts Fm, Class.Expression, Ctx and Theory, but none of the sorts Variable
  and Type (docs/reference/models/mktd1_model.tex, lemma "Instances of a plain derivation").
- `Credo`: from `(ℱ, [] ⊢ Holds(S))` infer `S`. If `S` is not in ℱ, it has no free variable of a
  syntax sort.
- `InT` (`rul_in_t`): from `(ℱ, Γ ⊢ φ)`, derived without `Omnis`, `Credo` or unchecked general
  definitions, infer `(𝒯, Γ ⊢ φ)`. The pedestal states the axioms in ℱ and checks the whole proof
  of the premise; so every axiom and definition is available in 𝒯 as well.

## 3. Primitive axioms and rules of MKTD1A (`mktd1/pedestal/05_rules.ML`, `06_definitions.ML`)

- Sequent rules: `Ident`, `Weak`, `Weakening`, `InCtx`, `Cut`, `ImplL`, `ImplR`, `MP`, `ConjL`,
  `ConjR`, `DisjL`, `DisjR` (conjunction and disjunction of a finite list of formulas; `φ ∧ ψ` is `⋀[φ, ψ]`), `NegL`, `NegR`, `ForaL`, `ForaR`, `ExisL`, `ExisR`;
  propositional axioms `A0`–`A13` (A12 is excluded middle).
- Class axioms: `ComprElimAx` and `ComprIntroAx` (class comprehension, one axiom per direction),
  `EpsIndAx`, `PowSetAx`, `HeredityAx`, `EqElemAx` (`X = Y ⟶ (X ∈ W ⟶ Y ∈ W)`),
  `PairSetAx`, `SizeLimElimAx` and `SizeLimIntroAx` (limitation of size, `X ∈ V ⟺ |X| ≺ |V|`, one axiom per direction),
  `OmegaSetAx`, `TarskiAx`
  (`axm_tarski_universes`: `∀x (x set ⟶ ∃u (u universe ∧ x ∈ u))`; a "universe" of MKTD1A is a set-sized Grothendieck universe that
  contains ω, by `thm_class_universe_iff_grothendieck`),
  `SigmaAx`, `SigmaClassAx`, `ZetaAx`, `ZetaClassAx` (explicit substitution and let, §4),
  `EpsChoiceAx` (`axm_global_choice`, global choice:
  `∀(𝛗 : Fm). (∃x. x set ∧ ⟦𝛗⟧) ⟶ εx.⟦𝛗⟧ ∈ {x | ⟦𝛗⟧}`, so ε chooses a set satisfying φ when there is one).
  The equivalences `thm_class_comprehension`, `thm_size_limitation`, `thm_left_in_sound` and
  `thm_right_in_sound` are derived (`mktd1/tactics/08_tactics.ML`; decision `small-axioms`).
  The union axiom is not a primitive: entry `thm_union` proves it from `TarskiAx`,
  transitivity of universes and `HeredityAx` (`mktd1/theories/union_from_tarski.mktd1`). It needs
  Tarski's axiom or a substitute: `thm_size_limitation` compares `|X|` with `|V|`, and `|V| = ON` when V injects into no
  ordinal, so without `TarskiAx` the other class axioms do not prove it (countermodel on paper:
  `docs/explain/papers/math/union_and_size.tex`). If V is tight, meaning that every proper class admits an injection from V, it
  follows without `TarskiAx` (`thm_tightness_implies_union`), and conversely (`thm_union_iff_tightness`). Levy's proof
  (`foundations/080_azriel_levi_union_thm.tex`, `thm:unionisset`) starts from such a stronger size axiom.
- Defined binders (D11 option 2, 2026-12-03). Besides the primitive
  binders ∀, ∃, `{x | ·}` and ε, a binder is a *binder symbol* (`TpBinder` for a formula binder,
  `CpBinder` for a class binder) with a *binder definition* in `PedestalDefinitions`: a bound
  variable x, a body variable P and an object-level right-hand side δ in which P occurs as P (under
  a binder of x) or as `P⦇t/x⦈`. The one pedestal rule `BinderDef` gives `(ℱ, [] ⊢ B x.φ ⟺ δ[φ/P])`
  (or `=` for a class binder) for object-level φ, capturing only x. The definitions are
  `def_at_most_one_binder` (`∃≤1x.P ⟺ ∀x ∀y ((P ∧ P⦇y/x⦈) ⟶ x = y)`), `def_exists_unique_binder`
  (`∃!x.P ⟺ ∃x.P ∧ ∃≤1x.P`) and `def_description_binder` (`ιx.P = {z | ∃!x.P ∧ ∃x (P ∧ z ∈ x)}`,
  Quine: the unique class satisfying the body, otherwise ∅; no choice). Every binder carries the same payload,
  a typed variable `(x : A)` and a body (D4); comprehension, ε and the defined binders accept only
  `A = Class`.
- `EpsIndAx K` is exactly `(𝒫(K) ⊆ K) ⟶ (V ⊆ K)` in ℱ with empty context. It is the
  ∈-induction principle; do not change its form.
- Core and principles of each rule: `Thm.rule_principle` classifies every proof constructor
  (no default case); `Thm.principles_used` lists the principles beyond the core that a proof
  uses, empty for a proof inside the core (`docs/reference/extensions.txt` section 1; field
  `principles_used` of `theory_db.json`).
- **The core axioms, listed separately** (from `Thm.rule_principle`, #8114). Logic: the sequent
  rules and `A0`–`A13`. Class axioms of MK with global choice and Tarski's axiom: `ComprElimAx`,
  `ComprIntroAx`, `EpsIndAx`, `PowSetAx`, `HeredityAx`, `EqElemAx`, `SizeLimElimAx`, `SizeLimIntroAx`,
  `PairSetAx`, `OmegaSetAx`, `TarskiAx`, `EpsChoiceAx`; the definition mechanisms: checked definitions (`PedestalDef`, `BinderDef`, and `IfDef`, the definition of the class conditional, D12) and the object-level let and substitution axioms `SigmaAx`, `SigmaClassAx`, `ZetaAx`, `ZetaClassAx` (by `docs/decided/decisions.txt`, mktd1/core). Every other rule is a principle beyond the core (`docs/reference/extensions.txt`).
  The MKTD3 counterpart of each pedestal axiom is listed in `VerifiedTheorems.mktd1AxiomRules`
  and shown in `docs/generated/MKTD3_AXIOM_FOOTPRINT.txt`; gate step 5e fails on a pedestal axiom without a row.
- The cardinal order `|A| ≺ |B| ⟺ A ≺ B` is a theorem (`thm_card_less_order`), derived with
  global choice (`EpsChoiceAx`): ε-recursion on the ordinals enumerates V
  (`thm_universe_injects_into_ordinals`), which also gives the tightness of V
  (`thm_universal_class_is_tight`).
- **Unchecked postulates.** `PedestalDefinitions.new_general_definition` emits a closed body as a
  theorem without any conservativity check, so it is an axiom in all but name. Only the names in
  `general_definition_allowlist` (`06_definitions.ML`) may use it: the reflective conditional schema `def_class_conditional`
  and the reflective principle `axm_meta_conecessitation`. Generated reports mark them
  "Postulated (Unchecked Pedestal Schema, Not Derived)". Each certificate retains its canonical
  unchecked-postulate origin through aliases (`def_unchecked_assumption`); an alias name
  cannot remove that dependency from `Thm.unchecked_assumptions`.
- The pedestal compares formulas by their structure. The mutable equality hooks of the syntax
  modules do not control the comparisons in MP, Cut, DisjL and the quantifier rules;
  proof reconstruction uses the same immutable checks.
- **Conditional and partial class definitions.** `GuardedDefinitions`
  (`program/mktd1/library/guarded_definitions.ML`) is a derived MKTD1A library API.
  Conditional definitions specify a condition and two values. Partial definitions
  specify a domain and a value on that domain, with `V` as the totalized value
  outside it. The domain remains explicit: equality to `V` is not a test of
  definedness. Unfolding retains the condition/domain premise; applying a branch
  requires a pedestal proof of that premise. No new primitive rules or postulates
  are introduced, and ordinary definition checks still apply.
- Ordinary definitions are registered through the opaque store
  `PedestalDefinitions :> PEDESTAL_DEFINITIONS`. The store checks that the right-hand side has no
  unbound variables, that the defined head does not occur in its body, and that parameters
  match, and then yields the rule `PPedestalDef_prf (name, params)`. It evaluates the registration
  callbacks once and retains immutable syntax. Later instances use simultaneous renaming;
  capture of unlisted internal binders is refused. User membership-style definitions
  must include `isSet(element)` as a top-level conjunct, matching the restriction of
  class comprehension. The exact built-in `def_omega` formula is a trusted exception.
  These syntactic checks are not a general conservativity proof.
  The explicitly unchecked GeneralDef schemata above remain a separate mechanism.
- **Named theorems** (#8220, operator 2026-12-09). `Thm.name_theorem nm th` enters a theorem the
  pedestal has already checked into a table inside `ThmWithPrf`, with its statement and proof,
  and returns the same statement proved by the citation `PThm_prf nm`. A citation concludes
  exactly the stored statement; its axioms, definitions, extensions and the `InT` condition are
  those of the stored proof (computed once per name). A name may be entered again only for the
  same statement, and can cite only names entered before it, so replacing each citation by
  its stored proof gives an ordinary proof: citations are abbreviations, not new rules. They
  keep proof terms from copying a reused proof at every use. Library lemmas are named when
  `DefGen.verify` checks them. A citation counts one node in `Thm.prf_node_count` (entry row "Pedestal
  Prf Nodes"); `Thm.prf_expanded_node_count` counts the proof it stands for (row "Expanded Prf
  Nodes", shown when the two differ, #8225).
- **Proof aliases** (operator 2026-12-12). A derived rule (an SML function that builds pedestal
  steps, e.g. `SeqKit.fwd`, `use`, `unf`, `rw`) is a proof alias: `Thm.alias nm rule premises`
  runs `rule` on slot theorems (slot `i` states the statement of premise `i`, with proof
  `PSlot_prf i`) and returns its statement proved by `PAlias_prf (nm, proofs of premises, body)`.
  `Thm.derive` checks the body at every use, with slot `i` bound to the conclusion of premise
  `i`; a slot outside its alias is rejected. Footprints are those of the premises and the body.
  Each slot states a theorem already proved, so an alias is an abbreviation, not a new rule.
  Aliases take parameters (classes, formulas, contexts), unlike named theorems, which are closed.
  Derivation pages show a use as one step that cites its premises, and link it to
  `MKTD1A/proofs/alias_<nm>.html`, which shows the body once (`MKTD1A/proofs/aliases.html` lists them all).
- **Predefined symbols.** A symbol mentioned by a primitive axiom (`set`, `⊆`, `=`, `𝒫`, `V`, `∅`,
  `ω`, `{a, b}`, `⋃`, `|·|`, `≺`, `class-preuniverse`, `class-universe`, `universe`) is predefined by the pedestal, together with every
  definition its definition uses (TKT-8105). These definitions are registered in
  `06_definitions.ML` at pedestal load time. They are part of the trusted theory, because they
  fix what the axioms mean. A later definition of the same head is refused ("already defined"),
  so a library cannot redefine, say, `ω := V`. The library uses their certificates (`def_omega_cert`, …).
- Stratification: pedestal definitions accept only object-level formulas
  (`PedestalDefinitions.is_object_level_fm0`). This rejects the nodes `TpHolds`, `TpFFI`, `TpIFV`,
  `TpCtxIFV`, `EAnti`, `CpFV`, `CpCtxFV` and `CpEnc`. Class comprehension, global choice
  and the class choice axiom are closed statements `∀(𝛗 : Fm). …` (PLAN 9, #8239); `ForaL`
  instantiates `𝛗` only by a variable or a quoted formula that `is_schematic_level_fm0` accepts,
  which rejects the same nodes except `⟦v⟧` for a variable `v`. So the
  diagonal lemma cannot be applied to `(ℱ, [] ⊢ ·)`.
  Quantifier instances follow the same stratification: `ForaL`/`ExisR` instantiate an
  object-level body only with an object-level class term (audit 2026-11-26; regression tests in
  `tests/sml_slices/slice_h_refusals.ML`, gate step 4d).
  This refuses the known constructions of a Tarski liar sentence and of a Löb fixed point
  (`docs/reference/models/mktd1_model.tex`); that no other one works rests on the soundness
  proof on paper, for derivations in L_R (section 2).
  Numbered strata are not adopted (operator, 2026-11-28): the pedestal stays small; formulas that
  cannot be meant are rejected by a checking algorithm that raises an exception (`docs/reference/syntaxes/mktd1_syntax.tex`, GitLab #8104).

## 4. Syntax versus semantics

- **Semantic objects** (`Class`, `Bool`, `Type`) are model-level values. They are neither free nor
  bound. Phrases like "free class x" are category errors; say "free class variable x".
- **Expressions** (`Class.Expression`, `Truth.Expression` = `Fm`, `Ctx.Expression`,
  `Stmt.Expression`) are syntax. Free variables, substitution and hygiene (`FV`, `IFV`, `FFI`,
  `NFV`) exist only for expressions, never for `Class` or `Bool`.
- Greek letters `𝛂 𝛃 𝛄 𝛗 𝛙 𝛘` range over formulas (`Fm`), never over `Bool`.
- **Let and substitution are four constructs** (operator decision 2026-11-26,
  `program/mktd1/library/let_subst.ML`). Explicit substitution `e⦇t/x⦈` (`ESubst`) and the explicit
  let-binder `let x = t in e` (`ELet`) are nodes of the syntax, removed by the pedestal rules
  `SigmaAx` (`φ⦇t/x⦈ ↔ φ[t/x]`) and `ZetaAx`
  (`∀(𝛗 : Fm) ∀(t : Class). (let x = t in ⟦𝛗⟧) ↔ ∃(x:Class)((x = t) ∧ ⟦𝛗⟧)`) and
  their class versions. The implicit substitution `e[t/x]` and the implicit let
  `e where x = t` are carried out when the term is built and leave no node. Substitution changes
  the syntax and let binds a value; they agree on object-level formulas.
- **Terms denote classes and types are predicates.** An object term denotes a class. An MKTD1A type
  annotation is a large type (§6a), a predicate on classes (`Class → Bool`). The default type is `Class`, the always-true predicate.
  Class comprehension `{x | φ}` binds a `Class` variable, never a `Set` variable. Sethood is a
  predicate: `(x set) ⟺ ∃u (x ∈ u)`.
- Typing `:` is not membership `∈`. `(x : Class)` is a judgment; `(x ∈ Y)` is a formula about two
  classes. `∈ Class`, `∈ Prop` or `∈ Fm` in output indicates a bug.

## 5. Kinds of variables

| Kind | Example | Ranges over |
|---|---|---|
| class variable | `x : Class` | classes |
| variable-name metavariable | `x : Variable` | syntactic variable names (e.g. `x` in `FFI(t, x, 𝛗)`) |
| class-expression metavariable | `t : Class.Expression` | class terms |
| formula metavariable | `𝛗 : Fm` | formulas; the bold letters 𝛂 𝛃 𝛄 𝛗 𝛙 𝛘. Plain ρ is reserved for assignments (μ_ρ), so bold 𝛒 is not used |
| type metavariable | `A : Type` | all types (§6a, meaning 3) |
| type-expression metavariable | `A : Type.Expression` | type expressions (§6a, meaning 4), e.g. the `A` written in `∀(x : A) 𝛗` (`Huge_Col_Expression`) |
| context metavariable | `Γ : Ctx` | hypothesis lists |

**Formation rules are grammar.** A formation rule of the MKTD1A language states how an expression
is built, so its premises and its conclusion are all syntactic sorts: `Class.Expression`, `Fm`
(= `Truth.Expression`), `Type.Expression`, `Variable`. For example `(x : Class.Expression),
(Y : Class.Expression) ⟹ ((x ∈ Y) : Fm)`, and `(x : Variable), (𝛗 : Fm) ⟹ ({x | 𝛗} :
Class.Expression)`. The semantic type of the same symbol is a separate statement over `Class`,
`Bool`, `Type` (e.g. `∈ : Class × Class → Bool`). A rule never mixes the two levels, except the
rules whose purpose is to change the level by exactly one: quotation `‹𝛗› : Fm.Expression` for `𝛗 : Fm`,
and antiquotation (`Fm.Expression` to `Fm`). Typing rules of MKTD3 (`t : A`) are judgements, not grammar.

**A binder is not an occurrence.** The `x` written at a binding site (after `∀ ∃ ∃! ι ε λ Π Σ`,
in `{x | …}`, in `let x = …`) binds the variable. Only the uses inside the scope are occurrences,
and each occurrence is either bound or free. Renaming a binder together with its bound occurrences
(avoiding capture) preserves meaning.

## 6. Metalevels and strata

Two different notions with two different names (operator, 2026-11-28; GitLab #8113).

- **Metalevel of a sort**: the number of `.Expression` layers. Values have metalevel 0: `Class`,
  `Bool`, `Type` (the sort of all types, which is not itself a type, §6a). Expressions have metalevel 1: class terms (`Class.Expression`), formulas
  (`Fm` = `Bool.Expression`, in the pedestal the SML type `Truth.Expression`), contexts
  (`Ctx.Expression`). Expressions that name expressions have metalevel 2: the sort `Fm.Expression`.
- **A quotation and what it names.** The quotation `‹x ∈ y›` is an expression of the sort `Fm.Expression`
  (metalevel 2). It names the formula `x ∈ y`, which has the sort `Fm` (metalevel 1). So "‹x ∈ y› is a formula"
  is true of what the quotation names, and "metalevel 2" is said of the quotation itself.
- Quotation `‹e›` (`HQuote`) raises the metalevel by one; antiquotation `⟦u⟧` (`EAnti`) lowers it
  by one; on closed expressions `⟦‹e›⟧ = e`.
- A letter has two sorts, one metalevel apart: what it stands for, and the letter as written. In
  A02, `𝛂` stands for a formula (`(𝛂 : Fm)`, row Judgements); written inside the formula it is an
  expression of sort `Fm.Expression` (`[𝛂 @ Fm.Expression]`, row Formula with Sorts), and `⟦𝛂⟧` is
  the formula it stands for. Likewise `(X : Class)` and `[X @ Class.Expression]`.
- **Stratum of a formula**: whether it speaks only about classes. Stratum 0, the
  **object-level** formulas `Fm₀`, contain none of `Holds`, `FFI`, `IFV`, `CtxIFV`, `FV`, `CtxFV`,
  `Enc`, antiquotation. A formula that contains one of them is **reflective**: it speaks
  about syntax or derivability. Every formula, object-level or reflective, has metalevel 1. The
  same holds for class terms (`Class₀`). Definitions take only stratum 0 (section 3).
  Instances of comprehension and of quantifiers over an object-level formula may also contain
  `⟦𝛗⟧` for a free code variable `𝛗` (`Fm₀⁺`, `Class₀⁺`): its value is an object-level formula
  (`docs/reference/models/mktd1_model.tex`, "Schematic formulas").
- **Sequent slots** (D1, operator 2026-12-05, `docs/want/plans/archive/PLAN_7_QUOTED_SEQUENT.md`). In an MKTD1A
  sequent `(T, Γ ⊢ φ)` every slot, each hypothesis of `Γ` and the conclusion, holds an object
  `: Fm`, stored `@ Fm.Expression` (SML `Truth.Expression.Expression`). A concrete formula is
  written quoted, `(ℱ, [‹x ∈ y›] ⊢ ‹x ∈ y›)`; a letter `𝛙 : Fm` stands bare, `(ℱ, [𝛙] ⊢ 𝛙)`; a
  truth value `b : Bool` is quoted, `‹b›`. The rules unquote a slot (`Fm_Unquote`) only where
  they build a formula from its parts.
- **Kinds of things that a proof is made of** (MKTD1A; `program/mktd1/pedestal/`):
  - A *statement* is a sequent `(T, Γ ⊢ φ)`, SML type `Stmt.Expression`. It is not a formula; `Holds(T, Γ ⊢ φ)` is
    the formula which says that it is derivable.
  - A *proof* is a tree, SML type `Prf`. Its nodes are uses of rules, axioms, definitions and named theorems.
  - A *premise* of a use of a rule is a proof: a subtree. The rule is displayed by the statements that its premises prove.
  - `stmt(E, p)` is the statement that the proof `p` proves when `Slot(i)` proves the statement `E(i)`
    (`Thm.derive_in E p`); `E` is a list of statements, numbered from 0, and is empty outside the body of an alias.
  - A *slot* `Slot(i)` is a proof that occurs only in the body of an alias. It stands for the premise with the number `i`.
  - An *alias* `Alias(n, [p₀, …, pₖ₋₁], b)` is a proof with a name `n`, premises `pᵢ` and a proof `b`, the body:
    `stmt(E, Alias(n, [p₀, …, pₖ₋₁], b)) = stmt([stmt(E, p₀), …, stmt(E, pₖ₋₁)], b)`.
  - A *theorem* in the pedestal, SML type `Thm`, is a pair of a statement and a proof of it.
  - The *name* of a theorem, definition or alias is a string. It is not the theorem.
- **Judgements** such as `(t : X)`, `(x : Variable)`, `(𝛗 : Fm)` are not formulas; they speak about
  expressions of metalevel 1 and are themselves at metalevel 2. Side conditions such as
  `FFI(t, x, 𝛗)` and `NFV(X, x, 𝛃)` are reflective formulas (metalevel 1, stratum above 0).
- Hygiene predicates are qualified by the sort of the expression they inspect: `Fm.FV`,
  `Ctx.FV`, `ClassTerm.FV`, and `Fm.FFI(t, x, 𝛗)`, which is qualified by its third argument.
- "x occurs free in 𝛙" is written with the binary predicate `Fm.IFV(x, 𝛙)` (or `Ctx.IFV(v, Γ)`),
  not as `x ∈ Fm.FV(𝛙)`.
- Substitution always takes three arguments in the order (what, instead of what, where): `FFI(t, x, 𝛗)`,
  `SubstVar(t, x, v)`.

## 6a. Four meanings of "Type"

Decided by the operator on 2026-12-09: the four meanings are named and kept apart.

| # | Name | What it is | Model |
|---|---|---|---|
| 1 | **small type**; sorts `SmallType n` | a type whose carrier is a set; in MKTD1A the sort `SmallType` (`Small_Col`), entering type annotations through `small(a)` | `⟦SmallType n⟧ = U_n`, the n-th Tarski universe of M: `U_0` is the least universe, `U_{n+1}` the least universe containing `U_n`. A universe contains ω (`def_class_universe`), so `U_n = V_{μ_n}` with `μ_n` the n-th inaccessible |
| 2 | **large type**; MKTD3 sorts `LargeType i` (SML `Universe i`) | a type over the domain of discourse: `Class`, `Set`, `Class → Class`, `Class → Prop`; in MKTD1A every type annotation (`Huge_Col`) | `⟦LargeType i⟧ = V_{λ_i}`, external universes above κ (`docs/reference/models/mktd3_model.tex`) |
| 3 | **`Type`** | the sort of all types; not itself a type, so `Type : Type` never holds | none inside the calculi (metalevel 0, §6) |
| 4 | **`Type.Expression`** | syntax of type expressions | none (metalevel 1); MKTD1A `Huge_Col_Expression` |

Some large types are modelled by a class (`Class → Prop`: a subclass predicate), others are not
(`Class → Class`). No separate sort marks this difference. `Set`, whose carrier `V_κ` is not a set of
M, is large, not small. MKTD3 has the small sorts as `SmallUniverse n` (#8228,
`program/mktd3/pedestal/dependent_typechecker.ML`, `smallLevelOf`): `SmallType n : SmallType (n+1)`; `Nat`,
`Prop`, propositions and Π, Σ, Sum, List, Tree, W of small parts are small (defined types unfolded
first); `Set`, `Class`, `LargeType i` and variables of a large sort are not. A small type is
accepted where a large sort is expected (U_n ⊆ V_κ), never the other way; `infer Nat` stays
`LargeType 0`, so every earlier record is unchanged. Tests: slice ao; records `thm_small_identity`,
`thm_small_identity_by_large`. The words `LargeType` and `SmallType` are written once,
`DependentSyntax.largeTypeWord` / `smallTypeWord` (`program/mktd3/pedestal/dependent_syntax.ML`): the ODL lexer
reads them and the printers write them.

## 7. Pairs and equality

- **Dunaev tagged pair** `(A, B) = mark(A, 1) ∪ mark(B, 2)` with tags `1 = {∅}` and
  `2 = {∅, {∅}}` (`def_dunaev_ordered_pair`, `mktd1/pedestal/06_definitions.ML`; its only AST node is
  `CpSymbol ("DOPair", …)`) works for
  arbitrary classes, including proper classes. The coordinate operator `pr(s)(L)` is defined by
  `def_tagged_projection`. Its specializations at one and two are `def_first_projection` and
  `def_second_projection`. The laws `thm_dunaev_first_projection` and
  `thm_dunaev_second_projection` recover both components and give `thm_dunaev_opair_injective`.
- **Kuratowski pair** `opairK(a, b) = {{a}, {a, b}}` is only meaningful for sets; it collapses on
  proper classes (AST node `CpSymbol ("opairK", …)`, `def_kuratowski_pair` in `mktd1/theories/kuratowski_injectivity.mktd1`). The two pairs are
  different symbols and are never identified. Two theorems use it; everything else, the codes of syntax included, uses the Dunaev pair.
- **Interface**: `program/mktd1/library/ordered_pairs.ML` states the laws of tags and of both pairs as SML signatures
  (`TAGGED_ELEMENT`, `SET_ORDERED_PAIR`, `CLASS_ORDERED_PAIR`), and the structures `TaggedElement`, `KuratowskiPair`
  and `DunaevPair` give the theorems. SML proofs use the laws as rules (`DunaevPairRules`). The laws are proved in
  `mktd1/theories/dunaev_pair_parts.mktd1` and `mktd1/library/dunaev_pair_laws.ML`.
- Class equality is extensional with elements on the right: `A = B ⟺ ∀Y (Y ∈ A ⟺ Y ∈ B)` for all
  classes. The membership-profile characterisation `A = B ⟺ ∀Y (A ∈ Y ⟺ B ∈ Y)` holds only for sets.

## 8. Arrows

| Symbol | ASCII | Meaning |
|---|---|---|
| `⟶` | `-->` | object-level implication (`TpImpl`) |
| `→` | `->` | MKTD3 function type |
| `⟹` | `==>` | meta-level constructor arrow in formation rules (with `∷` and `↦`) |
| `G : A → B` | | MKTD1A (`def_class_map`): `(G class-function) ∧ ((dom(G) = A) ∧ (ran(G) ⊆ B))`, where `dom(G) = {x \| G(x) set}` and `ran(G) = G[dom(G)]` hold set values only; `Dom(G)` also counts the arguments whose value is a proper class |

## 9. SML constructor naming

The name of a constructor or of the function that builds a node shows the stage. For a stem such as `Kappa` or `In`:
1. Constructors of a node (stage 1a): `Cp<Stem>` in `Class_p`, `Tp<Stem>` in `Truth_p` (`CpKappa`, `TpIn`). A defined
   symbol has no constructor of its own: its node is `CpSymbol` or `TpSymbol` with the name of the symbol, such as
   `CpSymbol ("EmptySet", false, [])`.
2. Heads (stage 1b): `CH<Stem>` is a node of `Class_p` under `HC`, `HP<Stem>` a node of `Truth_p` under `HP`
   (`CHKappa = HC o CpKappa`, `CHEmptySet`, `HPIn = HP o TpIn`).
3. Expressions (stage 1c): `C<Stem>` applies `EInject` to `CH<Stem>` (`CKappa`, `CEmptySet`); `EP<Stem>` applies it to
   `HP<Stem>`, and `F<Stem> = Fm_id o EP<Stem>` (`FIn`), where `Fm_id` is the identity.
4. Codes of formulas (stage 2): `<Stem>Term` in `05_rules.ML` (`NegTerm`, `ImplTerm`).

## 10. Points of view

The same objects are described from several points of view: pure class ontology (MKTD1A),
conglomerates as types, internal set-theoretic models of dependent types (`def_dependent_sum`,
`def_dependent_product`, `def_function_space`, `def_w_type`, with the rules in `mktd1/theories/function_types.mktd1`, `w_types.mktd1` and `m_types.mktd1`
and `mktd1/theories/dependent_products.mktd1`; `thm_sigma_model`, `thm_dependent_product_characterization`; `def_omega`, `def_transfinite_recursion_graph`,
`thm_universe_eq_von_neumann_stage_inter_on`), propositions as types (MKTD3), the SML implementation
tower, wire-and-box syntax (Vereshchagin and Shen), and internalised metatheory (`Enc`, without a decoding, decision `mktd1/dec`;
`def_reduced_var_subst`).

The exporter `program/site/certificate_exporter.ML` writes a report (mktd3_arithmetic.json) on 11 theorems of arithmetic over the type `Nat` of MKTD3.
Its statements and proof programs come from `PeanoInductiveRecursion.theorems`; the type checker accepts them in a
context that declares only `False`, so they rest on no assumption.


### Canonical hierarchy graph definitions

`def_von_neumann_stage_graph` and `def_set_rank_graph` (in
`program/mktd1/library/stage_and_rank_graphs.ML`) quantify over class functions G that satisfy laws:
- `VStageGraph = {z | ∀G ((G class-function) ∧ isVStageSequence(G) ⟶ z ∈ G)}`;
- `SetRankGraph = {z | ∀G ((G class-function) ∧ SetRankLaws(G, VStageGraph) ⟶ z ∈ G)}`.

They do not collect these functions as members of a class, because global function graphs
may be proper classes. These impredicative definitions use MK comprehension.
Their defining certificates alone do not supply existence, functionality,
or the law premises of `thm_universe_eq_von_neumann_stage_inter_on`.


## 11. Cross-representation contract

- `program/mktd1/pedestal/typetheory.ML` is MKTD1A syntax, not the MKTD3 term calculus.
  MKTD1A types are interpreted by predicates on classes; the `Class` type is
  not a class with every class as a member. Typing and membership stay distinct.
- MKTD3 `TClass`, `TSet`, `TProp` and `Universe i` (the large sorts `LargeType i`, §6a) are
  constructors of its own term grammar. `TSet`, written `SetSort`, and the library predicate
  `Const "isSet"`, written `isSet`, are distinct.
  Raw integer payloads for `Universe` and `NatLit` are checked for nonnegativity.
- The library uses the marker-tagged pair (section 7) and the guarded family value (`ValOf`, below).
  The foundations book retains recursive pairs and an evaluation with the default value ∅. These are
  explicitly local alternatives, not definitions of the active proof checker. The witnesses for the
  canonical graphs (section 10) range over classes, not over the members of a class of set graphs.
- The two model articles describe intended interpretations and explicit
  departures. Neither their carrier assignments nor passing pedestal checks nor finite
  tests are a completed proof of soundness or relative consistency.
  For MKTD1A the proof on paper covers only derivations in the fragment L_R, to which the pedestal
  restricts the parameters of rules (#8161, #8260). For MKTD3 the article gives, on paper, the check of every postulate of
  `globalTheoremContext` and of the registered definitions, and typing soundness
  for the rules of its reference calculus (#8155); that the type checker implements exactly those rules is
  not proved.
- A checked bridge proves the elaborated target judgement. Agreement of
  source and target meanings requires its own argument; no proof transfer
  between MKTD1A and MKTD3 is inferred merely from matching names or formulas.

- Shared mathematical names do not override defining formulas: MKTD3 `isFunc F`
  says `∀x ∀y ∀z ((x, y) ∈ F ∧ (x, z) ∈ F ⟶ y = z)`. It does not say that F is a set or that every member of F is a pair.
  The product of a family is `PiGraph`, the same notion as MKTD1A `def_dependent_product` / `Pi`:
  `f ∈ PiGraph F ⟺ isSet f ∧ isClassFunction f ∧ FamIn f F` (`thm_pigraph_characterization`).

- MKTD3 defines `Dom` and `ValOf` with the Dunaev pair (section 7):
  `z ∈ Dom F ⟺ isSet z ∧ ∃y ((z, y) ∈ F)` and
  `z ∈ ValOf F x ⟺ isSet z ∧ (∃s ((x, s) ∈ F ∧ z ∈ s) ∨ ¬∃s ((x, s) ∈ F))`.
  So `ValOf F x = V` when F has no pair (x, s), and `ValOf F x = ∅` when (x, ∅) is its only one.
  These definitions are checked in the definition table.


## 11a. W-types in MKTD3 (#8226)

`W a b` (`TW`) is the type of well-founded trees whose nodes carry a label `x : a` and have
children indexed by `b x`; `sup a b x s` builds a node, `wrec a b p e t` is its dependent
recursor, with the computation rule `wrec … (sup x s) ≡ e x s (λy. wrec … (s y))`
(`program/mktd3/pedestal/dependent_reduction.ML`). The rules are those of foundations, `130_classes_as_types.tex`
("Rules of W-types and M-types"), and the set model is the union of the stages W_n. Empty, Bool
and Nat built from W are tested in `tests/sml_slices/slice_ak_mktd3_w_types.ML`.

The library defines data constants by `DefTerm (c, type, body)` (closed, checked against the
type, declared in the context, unfolded by conversion): `Unit` := Sum True False with `Tt`,
`Empty` := W Unit (λ_. Unit) with `EmptyElim`, `Bool` := Sum Unit Unit, and `NatW` := W Bool
NatArity with `ZeroW`, `SuccW`, `IsZeroW`, `PredW` (`program/mktd3/pedestal/dependent_definitions.ML`,
`wDefinitions`). Proved records: `thm_natw_zero_not_succ` and `thm_natw_succ_inj` (no
postulate), `thm_unit_eta` (uses proof irrelevance) and `thm_natw_induction` (uses proof irrelevance and funext: the
gap between W-types and inductive types in intensional type theory). `ListW A` := W (Unit + A)
ListArity with `NilW`, `ConsW`, `isNilW`, `HeadOrW`, `TailW`; `thm_listw_cons_not_nil` and the two
cons injectivity records use no postulate; `thm_listw_induction` uses funext and proof
irrelevance. `TreeW A` := W (A + Unit) TreeArity (a branch has children indexed by Bool) with
`LeafW`, `BranchW`, `isLeafW`, `LabelOrW`, `LeftW`, `RightW`; its four constructor laws use no
postulate, and `thm_treew_induction` uses funext and proof irrelevance. The primitive `Nat` and
`NatW` are isomorphic (`NatToW`, `NatFromW`, `thm_nat_to_natw_round_trip`,
`thm_natw_to_nat_round_trip`), and so are `List A` and `ListW A`, `Tree A` and `TreeW A`
(`ListToW`, `ListFromW`, `TreeToW`, `TreeFromW`, `thm_list_to_listw_round_trip`,
`thm_listw_to_list_round_trip`, `thm_tree_to_treew_round_trip`, `thm_treew_to_tree_round_trip`).
Decision (operator 2026-12-09, #8227): the primitive formers are kept as fast representations
(the ODL bootstrap computes with them) and are justified by these isomorphisms; they are not
removed.

## 12. Executable bootstrap boundary

The pure MKTD3 core computes using Nat/List/Sum/Tree/W structural recursion,
beta/zeta/projection rules and Prop-only equality transport. ODL modules are
checked against an empty external signature before execution. Local definitions
are transparent to conversion and retain their checked type annotations.
Mathematical definition exposure is a separate bounded operation; absence of
choice or LEM does not imply unrestricted delta normalization.

The hosted K/S/MP fragment uses finite data and maps to MKTD1A A1/A2/MP. Its
certified ODL checker returns an error or a proof of the requested formula under
every atom valuation. The finite-tree arithmetic compiler has a checked generic
stack-preservation theorem for its typed Push/Add instruction target. These
are relative MKTD3 results for specific ODL programs, not a proof of the SML
runtime or global semantic consistency. The full MKTD1A and MKTD3 pedestals are
implemented in SML, and no ODL program replaces a trusted component. Self-hosting is
pursued with theory files, not with ODL (decision `mktd3/self-hosting`). See docs/want/SELF_HOSTING_PLAN.md and docs/reference/bootstrap/BOOTSTRAP_CORRECTNESS.md.

## 13. Trusted computing base

What must be correct for an accepted proof to be a proof (GitLab #8116). Everything not listed
here can only propose proofs; a bug in it can make a proof fail or be displayed wrongly, but
cannot make a wrong statement accepted.

**MKTD1A.** A statement is accepted when a value of the abstract type `ThmWithPrf.Thm`
(`structure ThmWithPrf :> THM_PEDESTAL`) carries it. Trusted:
- `program/mktd1/pedestal/typetheory.ML` (the syntax datatypes, loaded by `01_core_ast.ML`);
- `program/mktd1/pedestal/00_preamble.ML` to `07_theorems.ML`: syntax, substitution and
  α-equivalence (`04_subst.ML`), the rules and axioms (`05_rules.ML`), the predefined pedestal
  definitions and the definition checker (`06_definitions.ML`), and the abstract type with its
  checkers `check`, `slow_check`, `checkPipeline` (`07_theorems.ML`);
- the unchecked postulates on `PedestalDefinitions.general_definition_allowlist`
  (`06_definitions.ML`); `ThmWithPrf.unchecked_assumptions` reports which of them a proof uses.

**MKTD3.** A statement is accepted when `DependentTypeChecker.check ctx term stmt` succeeds.
Trusted:
- the files of `program/mktd3/pedestal/`, in load order (`mktd3_pedestal.ML` loads them): `dependent_syntax.ML`, `dependent_substitution.ML`,
  `dependent_reduction.ML`, `dependent_definitions.ML` (with the `definitionTable`), `dependent_eval.ML`
  (definitional equality) and `dependent_typechecker.ML`;
- the context `ctx` the check runs in. For the library this is
  `VerifiedTheorems.globalTheoremContext` (the axioms in `program/mktd3/theories/`); every postulate in
  it is an assumption. Some modules check against an extended context, and their results are
  relative to the extra postulates too: `demoContext`
  (`program/mktd3/library/demo_types.ML`), `crossCheckContext` (`program/mktd3/surface/proof_expression_to_pedestal.ML`).

**Both systems** trust the compiler and runtime: Poly/ML and its SML Basis Library.

**Not trusted:** the theorem libraries (`program/mktd1/library/`, the MKTD3 records in
`program/mktd3/theories/*.mktd3`), tactics (`mktd1/tactics/08_tactics.ML`), the type inference of proof
expressions and the translators (`proof_expressions.ML`, `proof_expression_reader.ML`, `proof_expression_to_pedestal.ML`,
`bridge/variant_bridge.ML`, `mktd3_to_obt.ML`),
all page, LaTeX and certificate generators (including the printers in `03_printers.ML`, which
affect only what a reader sees), and every Python and shell tool.

**Why nothing else can produce a theorem.** `Thm` is opaque outside `ThmWithPrf`, and no other structure
is ascribed `THM_PEDESTAL`. The MKTD3 `definitionTable` grows only by `DependentTypeChecker.define`, which checks a definition before it adds it: the
function that adds without a check is given out once, by `DependentDefinitions.takeAppendDefinition`, and the type
checker takes it when it is loaded. The pedestal has no global context,
so "extending the context" means passing a longer list to `check`, which is why the extended
contexts above are part of the base for the results checked in them. A name is either declared (`assume`, `checkDecl`)
or defined (`define`), in all signatures together, because conversion unfolds a definition in every signature (GitHub
#207). A context written by hand is not recorded; in it, only the names that a definition mentions are refused. A name
that a definition uses keeps, in every context, the type it had when the definition was checked. Not excluded: a later file that rebinds the name `ThmWithPrf` or `DependentTypeChecker`.
