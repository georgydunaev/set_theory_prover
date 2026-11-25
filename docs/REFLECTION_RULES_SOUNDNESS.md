# Soundness and Side Conditions of Reflection Rules (`Omnis` and `Credo`)

This document records the exact implementation, side conditions, stratification guards, and quantifier interactions of the reflection rules `Omnis` and `Credo` in the MKTD1 trusted kernel (`program/newchecker/`).

## 1. Kernel Rules (`program/newchecker/05_rules.ML`, `07_theorems.ML`)

### 1.1 Necessitation (`Omnis`)
- **Implementation:** `Omnis_Stmt_Expression` (`05_rules.ML:1051–1056`), exposed in `ThmWithPrf :> THM_KERNEL` as `Omnis : Thm -> Thm` (`07_theorems.ML:265`) with proof constructor `POmnis_prf`.
- **Rule:**
  From any kernel-derived sequent `TGA` representing `(W, Γ ⊢ φ)` (where `W ∈ {𝘛, 𝘍, 𝘌, 𝘞}`), infer:
  ```
  (𝘍, [] ⊢ Holds(W, Γ ⊢ φ))
  ```
  Concretely, `Omnis_Stmt_Expression TGA` constructs:
  ```sml
  EInject (HA (ApStmt (Fau, Ctx_EQuote (XCtx []), Fm_EQuote (FHolds TGA))))
  ```
- **Side conditions:** None beyond `TGA` being a valid `Thm` value obtained from `ThmWithPrf`. Because `Thm` is abstract outside `ThmWithPrf`, `Omnis` can only be applied to a sequent that has actually been derived in the kernel.

### 1.2 Co-Necessitation (`Credo`)
- **Implementation:** `Credo_Stmt_Expression` (`05_rules.ML:1027–1048`), exposed in `ThmWithPrf :> THM_KERNEL` as `Credo : Thm -> Thm` (`07_theorems.ML:264`) with proof constructor `PCredo_prf`.
- **Rule:**
  From a kernel-derived sequent `(th, l ⊢ ψ)`, infer `stm` if and only if all three side conditions hold:
  1. **Outer theory is `𝘍` (`th = Fau`):**
     If `th <> Fau` (for example, `th = Tau` or `th = Wau`), `Credo_Stmt_Expression` raises:
     `ERROR "Credo: the rule works only for a complete theory F."`
  2. **Outer context is empty (`l = []`):**
     If the outer hypothesis list `l` in `(𝘍, l ⊢ Holds(stm))` is non-empty, `Credo_Stmt_Expression` raises:
     `ERROR "Credo: the context is not empty."`
  3. **Conclusion head is `TpHolds stm`:**
     The quoted formula must match `EInject (HQuote (EInject (HP (TpHolds stm))))`; otherwise `Credo_Stmt_Expression` raises:
     `ERROR "Credo: the rule is not applicable for this formula."`
- **Why `l = []` is essential for consistency (blocking Löb's paradox):**
  In the identity rule `Ident Fau (FHolds stm)`, one can always form the sequent:
  ```
  (𝘍, [Holds(stm)] ⊢ Holds(stm))
  ```
  If `Credo` permitted a non-empty outer context `l`, applying `Credo` to `Ident Fau (FHolds stm)` when `stm = (𝘍, [Holds(stm)] ⊢ ⊥)` or followed by `ImplR` would derive internal reflection `Holds(S) —→ S` for arbitrary statements `S`, immediately yielding Löb's contradiction. Requiring `l = []` restricts `Credo` to **theorem-level co-necessitation** (if `Holds(S)` is categorically derived in `𝘍` with no undischarged assumptions, then `S` is derived), while the inner context inside `stm = (W, Δ ⊢ φ)` is preserved intact.

### 1.3 Why the rules are sound
`Omnis` records a derivation that exists, so `Holds(W, Γ ⊢ φ)` is true. `Credo` is sound because
𝘍 is the theory of the intended model (FACTBOOK §2): whatever 𝘍 proves about derivability is
true. This rests on the foundational assumption that the axioms of 𝘛 are true in that model,
which is believed, not proved. Consistency of 𝘛 alone would not suffice: some consistent
completion of 𝘛 contains `Holds(𝘛, [] ⊢ ⊥)` (Gödel II), and `Credo` would then derive
`(𝘛, [] ⊢ ⊥)`.

## 2. Two-Level Stratification (`Fm₀` vs Metalevel `+1`)

- **Implementation:** `KernelDefinitions.is_object_level_class0` and `KernelDefinitions.is_object_level_fm0` (`06_definitions.ML:230–328`).
- **Enforced at:**
  1. Direct class comprehension rule `ThmWithPrf.ComprAx` (`07_theorems.ML:314`) and proof-checker cases `derive` (`07_theorems.ML:448–452`) and `slow_check` (`07_theorems.ML:563–567`) for `PComprAx_prf`.
  2. Object-level definitions registered through `KernelDefinitions.new_pred_definition`, `new_class_definition`, and `new_membership_class_definition` (`06_definitions.ML`).
- **What `is_object_level_fm0` rejects:**
  `TpHolds`, `TpFFI`, `TpIFV`, `TpCtxIFV`, `EEval`, `EAnti`, `CpFV`, `CpCtxFV`, and `CpEnc`.
- **Consequence:**
  No class `{x : Class | φ(x)}` can be formed via `ComprAx` when `φ` contains a `TpHolds` atom (whether at the top level or nested under connectives or quantifiers `TpFora` / `TpExis`). This prevents diagonalization over `(𝘍, [] ⊢ ·)` inside class comprehension, blocking both Tarski's liar paradox and Löb's fixed-point construction over `𝘍`.

## 3. Interaction of `TpHolds` with `ForaR`, `ForaL`, `ExisR`, and `ExisL`

A statement inside `TpHolds stm` has the shape:
```sml
stm = EInject (HA (ApStmt (th, tc, tf)))
```
where `th : Theory.Expression`, `tc : Ctx.Expression` (`EInject (Ctx_t2Expre_tmp (XCtx l))` holding rank-0 formulas `l : Truth.Expression list`), and `tf : Truth.Expression.Expression` (a rank-1 quoted formula `EInject (HQuote phi)` or an antiquotation `EAnti att`).

1. **Free-variable inspection (`Truth_Expre_isFree`, `04_subst.ML:748, 175–186, 133–138, 98–105`):**
   - `TpHolds stm` delegates to `Stmt.Expression.isFree ifz stm`, which inspects `th`, `tc`, and `tf`.
   - On `tf = EInject (HQuote phi)`, `expre_isFree` recurses into `phi` via `Truth.Expression.isFree ifz phi`.
   - On any antiquotation `EAnti att`, valuation `EEval att`, or deferred substitution `HSubst _`, `sion_isFree` and `expre_isFree` conservatively return `true` (reporting all variables as potentially free).
   - Therefore, in `ForaR` (`05_rules.ML:709`) and `ExisL` (`05_rules.ML:766`), any free occurrence of the eigenvariable `y` inside `HQuote phi` or `XCtx l`—and any presence of `EAnti` or `EEval` inside the sequent—causes the freshness check to return `true` and reject the inference with `ERROR "ForaR: a free variable chosen."` / `ERROR "ExisL: a free variable chosen."`.

2. **Substitution (`Truth_Expression_simSubst`, `04_subst.ML:1834, 1386–1396, 1916–1928, 1941–1958`):**
   - `TpHolds stm` delegates to `Stmt_Expression_simSubst ssz stm`.
   - Context formulas in `tc = EInject (Ctx_t2Expre_tmp (XCtx l))` are rank-0 (`Truth.Expression`) and undergo standard capture-avoiding substitution `Truth.Expression.simSubst ssz`.
   - The quoted conclusion `tf : Truth.Expression.Expression` is rank-1. In `Truth_Expression_Expression_simSubst` (`04_subst.ML:1941–1958`), if any active substitution `RSubst (v, va)` in `#field_rl ssz` targets a variable `v` that occurs free in `tf` according to `Truth.Expression.Expression.isFree` (which holds both when `v` occurs free inside `HQuote phi` and whenever `tf` contains an antiquotation `EAnti` or valuation `EEval`), `Truth_Expression_Expression_simSubst` returns `NONE` rather than silently dropping the substitution across quotation.
   - Consequently, `ForaR`, `ForaL`, `ExisR`, and `ExisL` deterministically reject (`ERROR`) any attempt to quantify over or instantiate a variable occurring inside the quoted conclusion of `TpHolds` or inside an antiquotation `EAnti` inside `TpHolds`.

## 4. Regression Test Slice

The positive and negative checks for `Omnis`, `Credo`, `ComprAx` on `TpHolds`, and `ForaR`/`ForaL` over `TpHolds` (including quoted variables and `EAnti` antiquotations) are executed automatically in:
```
tests/sml_slices/slice_f_reflection_rules.ML
```
and gated by `bash tools/verify_kernels.sh`.
