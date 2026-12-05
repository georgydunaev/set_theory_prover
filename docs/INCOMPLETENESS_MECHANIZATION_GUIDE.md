# Metalogic and Hilbert-Bernays-Loeb Incompleteness Mechanization Guide

## 1. Architectural Purpose and Kernel Isolation (Decision #7)

**Archived 2026-12-04 (#8119).** The structure described here, `IncompletenessMechanization`, is an untrusted illustration in its own toy formula type; no kernel checks it and nothing loads it. It is now in [`archive/incompleteness_toy_illustration_2026-12-04.ML`](../archive/incompleteness_toy_illustration_2026-12-04.ML). The MKTD1 entries 4.01-4.06 and 5.01-5.02 are built by the functor `IncompletenessMKTD1KernelFn` in [`program/incompleteness.ML`](../program/incompleteness.ML).

This guide documents that illustration, which provides an explicit, self-contained Standard ML (`SML'97`) mechanization of:

- **Section 4 Metalogical Laws (`4.01` through `4.06`)**:
  - `4.01` `axm_meta_instantiation` (`law_4_01_meta_instantiation`)
  - `4.02` `axm_meta_generalisation` (`law_4_02_meta_generalisation`)
  - `4.03` `axm_meta_conecessitation` (`law_4_03_meta_conecessitation`)
  - `4.04` `def_at_most_one_binder` (`law_4_04_at_most_one_binder_def`)
  - `4.05` `def_exists_unique_binder` (`law_4_05_exists_unique_binder_def`)
  - `4.06` `axm_meta_class_comprehension` (`law_4_06_meta_class_comprehension`)
- **Section 5 Hilbert-Bernays-Loeb (HBL) Incompleteness Theorems (`5.01` and `5.02`)**:
  - Elementary metatheory hierarchy $\mathcal{E} \in \{\mathrm{I}\Sigma_1, \mathrm{PA}, \mathcal{T}, \mathrm{NBG}, \mathrm{MK}\}$ vs Robinson's arithmetic $Q$
  - Recursively enumerable (`r.e.`) base object theory $\mathcal{T}$ (`ObjTau`) vs non-r.e. theory of the intended model $\mathcal{F}$ (`ObjFau`)
  - Goedel quotation $\ulcorner \varphi \urcorner$ (`Quoted`) and provability predicate $\mathrm{Pr}_{\mathcal{T}}(\ulcorner \varphi \urcorner)$ (`FmProv`)
  - The three Hilbert-Bernays-Loeb derivability conditions (`HBL_D1`, `HBL_D2`, `HBL_D3`)
  - The Diagonalization / Fixed-Point Lemma (`diagonal_lemma`)
  - Step-by-step metatheoretic trace (not a kernel derivation; 5.01 is postulated, FACTBOOK §3) of `5.01` `thm_loeb` (`derive_loeb_trace`, `derive_loeb_theorem`)
  - Step-by-step metatheoretic trace (not a kernel derivation; 5.02 is postulated) of `5.02` `thm_second_incompleteness` (`derive_second_incompleteness_trace`, `derive_second_incompleteness`) by instantiating Loeb's Theorem at $\varphi = \bot$.

In accordance with Decision #7 (Question #21 in `catalog/questions_for_user.html`), isolating the self-referential provability predicate and Hilbert-Bernays-Loeb derivations inside `structure IncompletenessMechanization :> INCOMPLETENESS_MECHANIZATION` in [`program/incompleteness.ML`](../program/incompleteness.ML) keeps the core LCF kernels of `MKTD1-system` (`program/newchecker/`) and `MKTD2-system` (`program/experiments/lcf.ML`, `program/nbg_compiler.ML`) completely free of self-referential reflection axioms.

---

## 2. Theory Stratification Across `MKTD1-theory` and `MKTD2-theory`

### 2.1 Elementary Metatheories ($\mathcal{E} \in \{\mathrm{I}\Sigma_1, \mathrm{PA}, \mathcal{T}, \mathrm{NBG}, \mathrm{MK}\}$)

The module defines:

```sml
datatype elementary_metatheory =
    ISigma1
  | PA
  | BaseTheoryTau
  | NBG
  | MK

datatype candidate_metatheory =
    Elementary of elementary_metatheory
  | RobinsonQ
```

- Every $\mathcal{E} \in \{\mathrm{I}\Sigma_1, \mathrm{PA}, \mathcal{T}, \mathrm{NBG}, \mathrm{MK}\}$ includes $\Sigma_1$-induction (`supports_sigma1_induction (Elementary e) = true`), which is required to prove Hilbert-Bernays-Loeb condition `D3` ($\Sigma_1$-completeness: $\mathcal{E} \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \urcorner)$).
- Robinson's arithmetic $Q$ (`RobinsonQ`) lacks $\Sigma_1$-induction (`supports_hbl_d3 RobinsonQ = false`), matching the metamathematical notes in `program/types/entries.ML` (`5.01` and `5.02`, citing Hajek and Pudlak 1993, Bezboruah and Shepherdson 1976, and Boolos 1993).

### 2.2 Object Theories (`ObjTau`, `ObjFau`, `ObjWau`)

```sml
datatype object_theory =
    ObjTau
  | ObjFau
  | ObjWau of string
```

- **`ObjTau` ($\mathcal{T}$)**: The recursively enumerable (`r.e.`) base theory of classes (`is_recursively_enumerable ObjTau = true`, `admits_conecessitation ObjTau = false`). Both `5.01` `thm_loeb` and `5.02` `thm_second_incompleteness` apply to `ObjTau`.
- **`ObjFau` ($\mathcal{F}$)**: The non-r.e. theory of the intended model, a complete extension of $\mathcal{T}$ (`is_recursively_enumerable ObjFau = false`, `admits_conecessitation ObjFau = true`). Law `4.03` (`axm_meta_conecessitation`) is restricted strictly to `ObjFau`; attempting to invoke `law_4_03_meta_conecessitation` on `ObjTau` raises a kernel exception because internal co-necessitation for an `r.e.` theory trivializes the theory by Loeb's Theorem (`5.01`).
- **`ObjWau` ($\mathcal{W}$)**: An arbitrary object-theory parameter used in general structural schemas (`4.01`, `4.02`).

---

## 3. Section 4 Metalogical Laws (`4.01` through `4.06`)

All variables in class quantifiers and class comprehension range over sort `Class` (never `Set`), and syntactic side conditions follow Fact 8 of `FACTBOOK.md` (`fm_ifv`, `ctx_ifv`, `fm_ffi`):

| Entry | Function in `IncompletenessMechanization` | Guard / Side Condition | Statement Schema |
| :--- | :--- | :--- | :--- |
| `4.01` `axm_meta_instantiation` | `law_4_01_meta_instantiation` | `fm_ffi (t, v, phi)` | $\mathcal{W}, [] \vdash (\forall (v : \mathrm{Class}), \varphi) \implies \varphi[t/v]$ |
| `4.02` `axm_meta_generalisation` | `law_4_02_meta_generalisation` | `not (ctx_ifv (v, gamma))` | From $\mathcal{W}, \Gamma \vdash \varphi$, infer $\mathcal{W}, \Gamma \vdash \forall (v : \mathrm{Class}), \varphi$ |
| `4.03` `axm_meta_conecessitation` | `law_4_03_meta_conecessitation` | `admits_conecessitation th` (`th = ObjFau`) | $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{F}}(\ulcorner \mathrm{Pr}_{\mathcal{F}}(\ulcorner \varphi \urcorner) \urcorner) \implies \mathrm{Pr}_{\mathcal{F}}(\ulcorner \varphi \urcorner)$ |
| `4.04` `def_at_most_one_binder` | `law_4_04_at_most_one_binder_def` | `x <> y` and capture-free substitution | $\mathcal{W}, [] \vdash (!(z:\mathrm{Class}), \varphi(z)) \iff \forall (x:\mathrm{Class})\,(y:\mathrm{Class}), (\varphi(x) \wedge \varphi(y)) \implies x = y$ |
| `4.05` `def_exists_unique_binder` | `law_4_05_exists_unique_binder_def` | Binder decomposition | $\mathcal{W}, [] \vdash (\exists!(x:\mathrm{Class}), \varphi(x)) \iff ((\exists(x:\mathrm{Class}), \varphi(x)) \wedge (!(x:\mathrm{Class}), \varphi(x)))$ |
| `4.06` `axm_meta_class_comprehension` | `law_4_06_meta_class_comprehension` | `fm_ffi (k, x, phi)` | $\mathcal{T}, [] \vdash (k \in \{x : \mathrm{Class} \mid \varphi(x)\}) \iff (\mathrm{isSet}(k) \wedge \varphi[k/x])$ |

---

## 4. Section 5 Derivations: Loeb's Theorem (`5.01`) and Goedel's Second Incompleteness Theorem (`5.02`)

### 4.1 Hilbert-Bernays-Loeb Derivability Conditions (`hbl_d1`, `hbl_d2`, `hbl_d3`)

1. **`hbl_d1` (Internalized Necessitation)**:
   Given a closed object theorem `ObjThm (ObjTau, [], psi)` ($\mathcal{T}, [] \vdash \psi$), produces `MetaThm (e, [], pr_tau psi)` ($\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner)$). Rejects open hypotheses or non-`r.e.` theories.
2. **`hbl_d2` (Internalized Distribution)**:
   Produces $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \implies \chi \urcorner) \implies (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \chi \urcorner))$.
3. **`hbl_d3` ($\Sigma_1$-Completeness)**:
   Produces $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \urcorner)$ for any $\mathcal{E} \in \{\mathrm{I}\Sigma_1, \mathrm{PA}, \mathcal{T}, \mathrm{NBG}, \mathrm{MK}\}$.

### 4.2 Diagonalization / Fixed-Point Lemma (`diagonal_lemma`)

For any target formula $\varphi$, `diagonal_lemma e phi` constructs the diagonal sentence $\psi_{\varphi}$ paired with:
- `#obj_diag_to_body`: $\mathcal{T}, [] \vdash \psi_{\varphi} \implies (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi_{\varphi} \urcorner) \implies \varphi)$
- `#obj_body_to_diag`: $\mathcal{T}, [] \vdash (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi_{\varphi} \urcorner) \implies \varphi) \implies \psi_{\varphi}$
- `#meta_fixed_point_iff`: $\mathcal{E}, [] \vdash \psi_{\varphi} \iff (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi_{\varphi} \urcorner) \implies \varphi)$

### 4.3 Ten-Step Metatheoretic Trace of `5.01` `thm_loeb` (`derive_loeb_trace`)

Given $\mathcal{E}$ and $\varphi$, `derive_loeb_trace e phi` constructs and checks every intermediate theorem:

1. **`step1_obj_diag_forward`**: $\mathcal{T}, [] \vdash \psi \implies (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \varphi)$
2. **`step2_meta_pr_diag_forward`**: Apply `hbl_d1` to Step 1:
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \implies (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \varphi) \urcorner)$
3. **`step3_meta_dist_outer`**: Apply `hbl_d2` and `meta_mp` to Step 2:
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \varphi \urcorner)$
4. **`step4_meta_dist_inner`**: Apply `hbl_d2` to the inner implication and compose with Step 3 via `meta_imp_trans`:
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \varphi \urcorner))$
5. **`step5_meta_d3_instance`**: Apply `hbl_d3` to $\psi$:
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \urcorner)$
6. **`step6_meta_pr_psi_to_pr_phi`**: Combine Step 4 and Step 5 via Hilbert Axiom `A2` (`meta_ax2`):
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \varphi \urcorner)$
7. **`step7_obj_internal_step`**: Internalize the backward fixed-point implication via `hbl_d1` and `meta_ax1`:
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \varphi \urcorner) \implies \varphi \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \varphi) \implies \psi \urcorner)$
8. **`step8_meta_loeb_hyp_to_psi`**: Assume $\mathrm{Pr}_{\mathcal{T}}(\ulcorner \varphi \urcorner) \implies \varphi$, compose with Step 6 via `meta_imp_trans` to obtain $\mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner) \implies \varphi$, apply `meta_iff_elim_r` on the fixed-point equivalence to obtain $\psi$, and discharge the assumption via `meta_impl_intro`:
   $\mathcal{E}, [] \vdash (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \varphi \urcorner) \implies \varphi) \implies \psi$
9. **`step9_meta_loeb_hyp_to_pr_psi`**: Execute Steps 1 through 8 in `BaseTheoryTau`, embed the closed derivation into `ObjTau` via `meta_tau_to_obj_thm`, and apply `hbl_d1` and `hbl_d2` in $\mathcal{E}$:
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \varphi \urcorner) \implies \varphi \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \psi \urcorner)$
10. **`step10_loeb_theorem`**: Compose Step 9 with Step 6 via `meta_imp_trans`:
    $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \varphi \urcorner) \implies \varphi \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \varphi \urcorner)$

### 4.4 Five-Step Metatheoretic Trace of `5.02` `thm_second_incompleteness` (`derive_second_incompleteness_trace`)

Given $\mathcal{E}$, `derive_second_incompleteness_trace e` derives Goedel's Second Incompleteness Theorem directly from `5.01` `thm_loeb`:

1. **`step1_loeb_at_bot`**: Instantiate `derive_loeb_theorem e FmBot` at $\varphi = \bot$:
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner) \implies \bot \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner)$
2. **`step2_obj_neg_to_impl_bot`**: Object-level propositional law `obj_neg_to_impl_bot ObjTau (pr_tau FmBot)`:
   $\mathcal{T}, [] \vdash \neg \mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner) \implies (\mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner) \implies \bot)$
3. **`step3_meta_pr_con_to_pr_impl_bot`**: Apply `hbl_d1` and `hbl_d2` to Step 2:
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \neg \mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner) \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner) \implies \bot \urcorner)$
4. **`step4_meta_pr_con_to_pr_bot`**: Compose Step 3 and Step 1 via `meta_imp_trans`:
   $\mathcal{E}, [] \vdash \mathrm{Pr}_{\mathcal{T}}(\ulcorner \neg \mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner) \urcorner) \implies \mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner)$
5. **`step5_second_incompleteness`**: Apply `meta_contrapositive` to Step 4:
   $\mathcal{E}, [] \vdash \neg \mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner) \implies \neg \mathrm{Pr}_{\mathcal{T}}(\ulcorner \neg \mathrm{Pr}_{\mathcal{T}}(\ulcorner \bot \urcorner) \urcorner)$

---

## 5. Verification Command

Run the standalone verification in Poly/ML:

```bash
cd /botworkspace/set_theory_prover/program && poly -q --use ../archive/incompleteness_toy_illustration_2026-12-04.ML <<'EOF'
val true = IncompletenessMechanization.verify_all_metatheories ();
val _ = print (IncompletenessMechanization.verification_report ());
EOF
```
