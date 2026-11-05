# Variant 2: The Higher-Order Proof Assistant (RoqC-Style Formulas-as-Types / Curry–Howard Dependent Type Theory)

> **Location**: `/botworkspace/set_theory_prover/variants/variant2_higher_order/`
> **Core Kernel & Compiler Modules**:
> - `../../program/nbg_compiler.ML` (NBG/MK Propositions-as-Types Compiler & Dependent Type Checker)
> - `../../program/nbg_surface_compiler.ML` (Surface `.nbg` Parser, Elaborator & Type Checker)
> - `../../program/dependent_syntax.ML`, `../../program/dependent_eval.ML`, `../../program/dependent_typechecker.ML` (RoqC-style Dependent Type Kernel with NbE)
> - `../../program/verified_theorems.ML` (80 Verified Theorems as Constructive Proof Programs)
> - `../../program/ordinal_theorems.ML`, `../../program/dunaev_tagged_pairs_proof.ML`, `../../program/peano_inductive_recursion.ML`
> - `../../program/nbg_set_algebra.ML`, `../../program/nbg_functions.ML`, `../../program/nbg_power_theorems.ML`, `../../program/nbg_regularity.ML`, `../../program/nbg_choice_theorems.ML`, `../../program/nbg_limitation_of_size.ML`, `../../program/nbg_ordinal_properties.ML`
> - `../../program/nbg_quat_stage3.ML`, `../../program/nbg_quat_ext.ML` (2-Stage Stabilized Quotation & Tarski Stratification)
> - `../../program/variant_bridge.ML` (Bidirectional Translation Bridge between Variant 2 and Variant 1)
> - `higher_order_assistant.ML` (Executable Entry Point for Variant 2)

---

## 1. Architectural Vision: Formulas as Types, Proofs as Functional Programs

**Variant 2** is the **Higher-Order (RoqC-style / Curry–Howard / Formulas-as-Types) Proof Assistant** of the Obelisk project. All theorems, proof terms, tactics, Dedukti exporters, and `.nbg` surface libraries developed in this paradigm are preserved 100% intact.

In Variant 2, mathematical statements of NBG and MK Class Theory are interpreted **semantically as types**, and formal proofs are **executable functional programs (`Expr`)** whose static types are the theorems they prove:

| Logical / Set-Theoretic Construction | Variant 2 Curry–Howard Type (`NBGCompiler.Type`) | Proof Term Introduction / Elimination (`NBGCompiler.Expr`) |
| :--- | :--- | :--- |
| Membership `(x ∈ Y)` | `TIn(x, Y)` | Comprehension `compr(x. φ(x), z)`, Extensionality `ext(A, B)`, Heredity `heredity(x, Y)` |
| Equality `(X = Y)` | `TEq(X, Y)` | `refl(t)`, `sym(p)`, `trans(p, q)`, `rewrite(eqP, u. φ(u), baseP)` |
| Set-hood `Set(x)` | `TSet(x)` | `set_def(x)`, `pairing(a, b)`, `union_ax(a)`, `power_ax(a)`, `infinity_ax` |
| Implication `(φ → ψ)` | Function Space `TArrow(φ, ψ)` | `fn (h : φ) => e` (`ELam`) / Application `(f a)` (`EApp`) |
| Conjunction `(φ ∧ ψ)` | Cartesian Product `TProd(φ, ψ)` | `pair(e1, e2)` (`EPair`) / Projections `fst(e)`, `snd(e)` |
| Disjunction `(φ ∨ ψ)` | Disjoint Sum `TSum(φ, ψ)` | `inl(e, ψ)`, `inr(e, φ)` / Pattern Match `case s of inl x => e1 \| inr y => e2` |
| Universal `(∀(x:Sort), φ(x))` | Dependent Product `TPi(x, Sort, φ)` | `Lam (x:Sort) => e` (`ETLam`) / Type-level Application `tapp(e, t)` (`ETApp`) |
| Existential `(∃(x:Sort), φ(x))` | Dependent Sum `TSigma(x, Sort, φ)` | `pack(t, e, ∃x. φ(x))` (`EPack`) / `unpack e1 as (x, h) in e2` (`EUnpack`) |
| Falsity `⊥` / Classical Logic | Empty Type `TBottom` | `abort(e, φ)` (`EAbort`), `dne(e, φ)` (`EDNE`), `lem(φ)` (`ELEM`) |

---

## 2. Reconciling `:` (Typing) and `∈` (Membership) via `ProofsOf`

In raw dependent type theory, one writes:
```sml
Theorem thm_russell_not_set : Set({ x | (x \in x) -> Bot }) -> Bot =
  fn (hSetR : Set({ x | (x \in x) -> Bot })) =>
    ((fn (hNotIn : { x | (x \in x) -> Bot } \in { x | (x \in x) -> Bot } -> Bot) =>
       (hNotIn (snd(compr(x. (x \in x) -> Bot, { x | (x \in x) -> Bot })) pair(hSetR, hNotIn))))
     (fn (hIn : { x | (x \in x) -> Bot } \in { x | (x \in x) -> Bot }) =>
       (snd((fst(compr(x. (x \in x) -> Bot, { x | (x \in x) -> Bot })) hIn)) hIn)));
```
However, a formula `φ : Fm` is a **syntactic object**, not literally a set of proofs by itself. Previously, we considered writing `Truth(φ)` or `Proved(φ)` to turn a formula into the type of its proofs, but:
- `Truth` was ambiguous between the Boolean truth value `Bool` and the collection of proofs, and
- `Proved` sounded like a boolean predicate rather than a collection of proof witnesses.

### The Precise Solution: `ProofsOf : Fm → 𝒫(Prf)` (and on `Stmt`)
By introducing the family **`ProofsOf`**, every typing judgment `(p : ProofsOf(Enc(⟨φ⟩)))` in the Higher-Order presentation corresponds directly to the 1st-order membership statement:
$$(\mathrm{Enc}(p) \in \mathrm{ProofsOf}(\mathrm{Enc}(\langle \varphi \rangle)))$$
This allows us to view `:` intuitively as a membership relation while maintaining strict separation between syntactic formulas (`Fm` / `Stmt`) and their proof witnesses (`Prf`).

---

## 3. Syntactic vs. Semantic Interpretations of Formulas & Consistency Strength

As noted in the opening header of `program/types/typetheory.ML` (lines 1–18), the formulas of NBG/MK admit two distinct interpretations with different philosophical and metatheoretic properties:

1. **The "Semantic" Interpretation (Variant 2 — Higher-Order Dependent Type Theory)**:
   - Unlike the "standard" setting where terms are interpreted as sets and classes are interpreted as types, Obelisk uses a one-level-higher semantic setting: **terms are interpreted as classes** (sets or proper classes), and **types are interpreted as conglomerates**, which are used interchangeably with **predicates on the conglomerate of all classes** (`Class -> Bool`, e.g. the default type `Class` is the constant-true predicate `λ(C:Class). ⊤`).
   - Implications `φ → ψ` are interpreted as genuine function spaces between proof types, and universal quantifiers `∀(X:Class), φ(X)` are dependent product types (`Π(X:Class), φ(X)`) ranging over the conglomerate of all classes.
   - **Bound (bounded) quantifiers** `∀(x ∈ Y), φ(x)` and `∃(x ∈ Y), φ(x)` are short forms for `∀(x:Class), (x ∈ Y) → φ(x)` and `∃(x:Class), (x ∈ Y) ∧ φ(x)` using the default type `Class`.
   - **Pros**: Extremely ergonomic for writing modular, compositional proof programs (`ELam`, `EApp`, `ETLam`, `ETApp`, `EPack`, `EUnpack`), supporting normalization-by-evaluation (NbE), higher-order tactics, and direct Curry–Howard execution.
   - **Cons / Metatheoretic Caveat**: Interpreting dependent products over arbitrary proper classes (`ClassSort`) semantically as full higher-order function spaces requires a meta-universe (conglomerate) above `Class`, which increases proof-theoretic / consistency strength when higher-order quantification is iterated (`strength(ZFC) < strength(MK) ≤ strength(ZFC + 1 universe)`).

2. **The "Syntactic" Interpretation (Variant 1 — 1st-Order NBG with `Fm`, `Stmt`, `Prf`, `Enc`, `ProofsOf`)**:
   - Formulas `φ : Fm`, statements `s : Stmt`, and proofs `p : Prf` are finite, concrete syntactic objects encoded in $V_\omega \subset V$ via `Enc(s)`.
   - Implications and quantifiers inside `⟨...⟩` are finite syntactic tree constructors, and `(Enc(p) ∈ ProofsOf(Enc(s)))` is a primitive recursive 1st-order relation inside NBG/MK.
   - **Pros**: Zero increase in consistency strength beyond the base 1st-order object theory (`τ_NBG` or `τ_MK`), and every statement `(Enc(s) ∈ Theorems)` is a bona fide 1st-order formula *inside* the system!

---

## 4. How Variant 2 and Variant 1 Are Connected: The Bidirectional Translation Bridge

Because every constructive or classical proof term `e : Expr` in Variant 2 (`NBGCompiler`) is a finite syntax tree built from explicit logical and set-theoretic inference rules (`ELam`, `EApp`, `ETLam`, `ETApp`, `EAxCompr`, `EAxExt`, `EAxHeredity`, `EAxDunaevPairProj`, etc.), **Variant 2 and Variant 1 are formally connected by an executable bidirectional translation functor** implemented in `program/variant_bridge.ML` (`VariantBridge`):

```text
  Variant 2 (Higher-Order Formulas-as-Types)          Variant 1 (1st-Order NBG 7-Part Anatomy)
  ==========================================          ========================================
  NBGCompiler.Term                           <----->  VariantBridge.V1ClassTerm
  NBGCompiler.Type (Curry-Howard Type)       <----->  VariantBridge.V1Fm (1st-Order Formula)
  NBGCompiler.Expr (Typed Proof Program)     <----->  VariantBridge.V1TheoremAnatomy:
                                                        1) (fm_X(params):Fm) := <| ... |> | sc
                                                        2) (ctx_X(params):Ctx) := [...]
                                                        3) (theory_X:Theory) := \tau
                                                        4) (thm_X(params):Stmt) := (theory, ctx, fm)
                                                        5) (prf_X(params):Prf) := <| ... |>
                                                        6) (Enc(prf_X) \in ProofsOf(Enc(thm_X)))
                                                        7) (Enc(thm_X) \in Theorems) \iff \exists p...
```

### Translation Functions in `VariantBridge` (`program/variant_bridge.ML`)
1. **`translateTermV2ToV1 : NBGCompiler.Term -> V1ClassTerm`** and **`translateTermV1ToV2 : V1ClassTerm -> NBGCompiler.Term`**:
   - Preserves class comprehension `{ x | φ(x) }`, Hilbert choice `εx. φ(x)`, Dunaev tagged ordered pairs `[A, B]_D` and projections `pr1`/`pr2`, `V`, `On`, `ω`, `∅`, unions, intersections, and power classes.
2. **`translateTypeV2ToV1Fm : NBGCompiler.Type -> V1Fm`** and **`translateFmV1ToV2Type : V1Fm -> NBGCompiler.Type`**:
   - Translates dependent function/product/sum types (`TArrow`, `TProd`, `TSum`, `TPi`, `TSigma`) to 1st-order NBG logical connectives and sorted quantifiers (`V1FImp`, `V1FAnd`, `V1FOr`, `V1FForall`, `V1FExists`), and vice versa, including $\beta$-reduction of semantic type predicates `Emb(T)(c)`.
3. **`translateExprV2ToV1Anatomy`** and **`translateAnatomyV1ToV2`**:
   - Type-checks a Variant 2 proof program `prf : Expr` under `NBG_Predicative` or `MK_Impredicative`, peels leading universal quantifiers into explicit schematic parameters `(params)`, packages the 7-part Option B `Stmt` anatomy in Variant 1, and verifies that round-tripping back to Variant 2 re-typechecks to an $\alpha\beta$-convertible theorem type!

---

## 5. Running & Verifying Variant 2

To run the standalone Variant 2 verification suite (and its translation bridge to Variant 1) in Poly/ML:
```bash
poly -q --use /botworkspace/set_theory_prover/variants/variant2_higher_order/higher_order_assistant.ML
```
To unfold and verify the entire 11,000-line monolithic Variant 2 + Bridge compilation unit:
```bash
python3 /botworkspace/set_theory_prover/tools/unfold_obelisk_to_polyml.py
```
