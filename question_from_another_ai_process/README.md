# Rigorous Mathematical Inquiries: Foundational Logic & Class Theory in `set_theory_prover`

**Observer Persona:** Mathematical Logician & Formal Methods Researcher inspecting the Obelisk kernel, formal specifications, and SML implementations.  
**Tone:** Dissatisfied, acutely skeptical of axiomatic shortcuts, demanding formal mathematical rigor.  
**Target Project:** `set_theory_prover`  
**Date:** October 2026  

---

## Executive Mathematical Critique

After analyzing the core source files of this prover—including [`formal/morse_kelley_definitions.md`](file:///botworkspace/set_theory_prover/formal/morse_kelley_definitions.md), [`docs/obelisk_language_specification.md`](file:///botworkspace/set_theory_prover/docs/obelisk_language_specification.md), [`docs/architecture_sml_pivot.md`](file:///botworkspace/set_theory_prover/docs/architecture_sml_pivot.md), [`program/verified_theorems.ML`](file:///botworkspace/set_theory_prover/program/verified_theorems.ML), [`program/nbg_compiler.ML`](file:///botworkspace/set_theory_prover/program/nbg_compiler.ML), [`program/dunaev_pairs.ML`](file:///botworkspace/set_theory_prover/program/dunaev_pairs.ML), [`program/newchecker.ML`](file:///botworkspace/set_theory_prover/program/newchecker.ML), and [`export/morse_kelley.p`](file:///botworkspace/set_theory_prover/export/morse_kelley.p)—several profound mathematical contradictions, semantic hand-waves, and ungrounded claims must be answered.

---

### 1. The Classical-Constructive Semantic Clash: Can Impredicative Morse–Kelley Be Compiled to SML Types?

In [`docs/architecture_sml_pivot.md`](file:///botworkspace/set_theory_prover/docs/architecture_sml_pivot.md), the author proclaims a direct Curry–Howard correspondence for Morse–Kelley (MK) class theory:
$$\text{Mathematical Theorems of Morse–Kelley} \iff \text{Types}$$
$$\text{Formal Proofs} \iff \text{Well-Typed Expressions}$$

Specifically, the compiler maps:
- Implication $A \implies B$ to `TArrow (A, B)`
- Conjunction $A \land B$ to Product Type `TProd (A, B)`
- Disjunction $A \lor B$ to Sum Type `TSum (A, B)`
- Falsehood $\bot$ to `TBottom`
- Negation $\neg A$ to `TArrow (A, TBottom)`
- Universal Quantification $\forall X : \text{Sort}.\ P(X)$ to $\Pi$-Type `TPi ("X", Sort, P)`
- Existential Quantification $\exists X : \text{Sort}.\ P(X)$ to $\Sigma$-Type `TSigma ("X", Sort, P)`

#### The Fundamental Mathematical Objection:
1. **Decidability vs The Law of Excluded Middle:**  
   In constructive type theory, an inhabitant of `TSum (A, B)` is either `Inl a` or `Inr b`, providing a computable decision procedure.  
   However, Morse–Kelley is an **uncompromisingly classical theory**. It includes the Law of Excluded Middle:
   $$\forall P \in \text{Prop}.\ P \lor \neg P$$
   If this is compiled to `TSum (P, TArrow (P, TBottom))`, an inhabitant cannot exist constructively for all $P$, because provability in Morse–Kelley is undecidable (exceeding even the consistency strength of $\text{ZFC} + \text{"there exists an inaccessible cardinal"}$).
2. **Peirce's Law and Double Negation Elimination:**  
   Looking at [`program/verified_theorems.ML`](file:///botworkspace/set_theory_prover/program/verified_theorems.ML) (lines 40–50), the typing context injects classical axioms by fiat:
   ```sml
   ("ax_dneg_elim", Pi ("P", TProp, Pi ("_", Impl (Impl (Var "P") (Const "False")) (Const "False"), Var "P")))
   ("ax_peirce",    Pi ("P", TProp, Pi ("Q", TProp, Pi ("_", Impl (Impl (Var "P") (Var "Q")) (Var "P"), Var "P"))))
   ```
   **The Question:** If classical principles are added as uninterpreted constant tokens (`ax_peirce`), what makes this a "Propositions-as-Types Compiler" rather than standard Hilbert-style axiomatic deduction? How does the dependent evaluator [`program/dependent_eval.ML`](file:///botworkspace/set_theory_prover/program/dependent_eval.ML) perform definitional conversion on terms containing `ax_peirce` without getting stuck?

---

### 2. The Verification Illusion: Why Are All Set-Theoretic Theorems Just Axioms (`Const "plan_..."`)?

In [`program/verified_theorems.ML`](file:///botworkspace/set_theory_prover/program/verified_theorems.ML), the author documents the invariant:
> *"Every theorem should have at least a mock (or a plan) of proof which your new ai-developed checker will verify. It is not okay to say that something is verified, unless you have a program with such type."*

Yet examining how Part 3 (Class & Set Theory Theorems) is implemented:

```sml
(* 21. isSet Definition *)
val thm_21_def_isSet : TheoremRecord = {
  id = 21,
  name = "def_isSet",
  statement = Forall "X" TClass (And (Impl (IsSet (Var "X")) (Exists "Y" TClass (In (Var "X") (Var "Y"))))
                                     (Impl (Exists "Y" TClass (In (Var "X") (Var "Y"))) (IsSet (Var "X")))),
  proofProgram = Const "plan_isSet_def"
}

(* 26. Extensionality Axiom *)
val thm_26_ax_extensionality : TheoremRecord = {
  id = 26,
  name = "ax_extensionality",
  statement = ...,
  proofProgram = Const "plan_extensionality"
}

(* 27. Heredity Axiom *)
val thm_27_ax_heredity : TheoremRecord = { ... , proofProgram = Const "plan_heredity" }

(* 28. Exponent Axiom *)
val thm_28_ax_exponent : TheoremRecord = { ... , proofProgram = Const "plan_exponent" }

(* 30. Regularity Axiom *)
val thm_30_ax_regularity : TheoremRecord = { ... , proofProgram = Const "plan_regularity" }

(* 32. Global Choice Axiom *)
val thm_32_ax_global_choice : TheoremRecord = { ... , proofProgram = Const "plan_global_choice" }
```

#### The Mathematician's Dissatisfaction:
- While Propositional Logic (Part 1) and Predicate Logic (Part 2) have genuine $\lambda$-term derivations (e.g. $K$-combinator, $S$-combinator, $\beta$-projections), **every single set-theoretic and class-theoretic theorem in Part 3 has NO derivation**!
- Each is simply assigned a pre-declared context constant: `proofProgram = Const "plan_<name>"`.
- **Any arbitrary formula $\Phi$** could be declared "verified" simply by adding `("plan_Phi", Phi)` to `globalTheoremContext` and setting `proofProgram = Const "plan_Phi"`!
- Where are the actual proof programs that derive non-trivial theorems (e.g. the uniqueness of the empty set, the non-existence of the Russell set, or the transitivity of ordinals) from the primitive axioms?

---

### 3. Global Choice vs Extensional Choice on Proper Classes

In [`formal/morse_kelley_definitions.md`](file:///botworkspace/set_theory_prover/formal/morse_kelley_definitions.md), Axiom 8 specifies:
$$\text{Limitation of Size} \iff \text{Global Choice}$$
And in [`program/verified_theorems.ML`](file:///botworkspace/set_theory_prover/program/verified_theorems.ML):
```sml
("plan_global_choice", Forall "A" TClass (Impl (Exists "x" TClass (In (Var "x") (Var "A")))
                                               (In (App (Const "choice", Var "A")) (Var "A"))))
```

#### The Mathematical Problem:
- In set theory, the Axiom of Global Choice posits a class-function $C : V \setminus \{\emptyset\} \to V$ such that $\forall x \ne \emptyset.\ C(x) \in x$.
- But in Obelisk's formulation, `choice` is applied to **arbitrary classes $A$**, including proper classes:
  $$\forall A.\ (\exists x.\ x \in A) \implies \text{choice}(A) \in A$$
- **Extensionality of the Choice Operator:**  
  In classical logic with class comprehension, if the choice operator is not extensional:
  $$A = B \implies \text{choice}(A) = \text{choice}(B)$$
  then forming classes with formulas containing `choice` can violate extensionality or derive inconsistencies.
- Does Obelisk's dependent type system enforce extensionality of `choice`? Where is the congruence rule $\text{Id}_{\text{Class}}(A, B) \to \text{Id}_{\text{Class}}(\text{choice}(A), \text{choice}(B))$?

---

### 4. Dunaev Tagged Ordered Pairs: SML Inductive Datatype vs Class Construction

Compare the two formalizations of Dunaev Tagged Pairs in this workspace:

1. **In [`program/dunaev_pairs.ML`](file:///botworkspace/set_theory_prover/program/dunaev_pairs.ML):**
   ```sml
   datatype Tag = TagPair | TagTriple | TagKTuple of int | TagCustom of string
   datatype SetTerm = EmptySet | SVar of string | SConst of string | TaggedPair of Tag * SetTerm * SetTerm
   fun fst (TaggedPair (_, a, _)) = a
   fun snd (TaggedPair (_, _, b)) = b
   ```
   Here, tagged pairs are implemented as a **purely syntactic constructor of an inductive ML datatype**. Projections are standard ML pattern matches.

2. **In [`Obelisk.lean`](file:///botworkspace/obeliskproofassistant.github.io/Obelisk.lean) (Part 3):**
   ```lean
   def tag (a n : Class) : Class := upair (sing (sing a)) n
   def markC (A n : Class) : Class := cls (fun x => x = upair Null n ∨ ∃ a, a ∈' A ∧ x = tag a n)
   def dpair (A B : Class) : Class := bUnion (markC A one) (markC B two)
   def dpr1 (L : Class) : Class := cls (fun a => tag a one ∈' L)
   def dpr2 (L : Class) : Class := cls (fun a => tag a two ∈' L)
   ```
   Here, tagged pairs are constructed **set-theoretically within Morse–Kelley class theory** via double-singletons and marker sets.

#### The Mathematical Question:
- Is Dunaev pairing an **extensional construction within the set theory**, or is it an **axiomatic constructor in the metalanguage**?
- If it is constructed via `markC`, then proving $\text{dpr}_1(\text{dpair}(A, B)) = A$ requires:
  1. Instantiating class comprehension for $\text{dpr}_1$.
  2. Applying set-level pairing to prove that $\text{tag}(a, 1)$ is a set.
  3. Proving by case analysis that $\text{tag}(a, 1)$ cannot equal the marker $\text{upair Null two}$ or any element of $\text{markC}(B, \text{two})$.
- Where is this formal mathematical derivation in `set_theory_prover`? Why does `program/dunaev_pairs.ML` bypass the entire set-theoretic construction and replace it with a trivial ML datatype?

---

### 5. Regularity Axiom: Powerclass Induction vs $\in$-Induction

In [`formal/morse_kelley_definitions.md`](file:///botworkspace/set_theory_prover/formal/morse_kelley_definitions.md), Foundation (Regularity) is stated in the classical minimal element form:
$$\forall X.\ \Big( X \ne \emptyset \implies \exists y \in X.\ (y \cap X = \emptyset) \Big)$$

Yet in [`program/verified_theorems.ML`](file:///botworkspace/set_theory_prover/program/verified_theorems.ML) (and in `manual.html`), Regularity is formulated as **Scott's Powerclass Induction Principle**:
$$\forall X.\ \Big( \mathcal{P}(X) \subseteq X \implies V \subseteq X \Big)$$

#### The Mathematical Question:
- When $X$ is a proper class, what is $\mathcal{P}(X)$?
- In Morse–Kelley, classes cannot be elements of classes ($\neg \exists Y.\ X \in Y$). Therefore, the collection of all *proper class subclasses* of $X$ cannot exist as a class. Thus, $\mathcal{P}(X)$ can only collect the **set subsets** of $X$:
  $$\mathcal{P}(X) = \{y \mid \text{Set}(y) \land y \subseteq X\}$$
- Does the hypothesis $\mathcal{P}(X) \subseteq X$ mean that every set subset of $X$ is an element of $X$?
- How is the equivalence between the powerclass induction formula $\mathcal{P}(X) \subseteq X \implies V \subseteq X$ and the well-foundedness of $\in$ machine-checked in the SML kernel?

---

### 6. Syntactically Malformed Comprehension Scheme in `export/morse_kelley.p`

Inspecting the TPTP first-order logic export [`export/morse_kelley.p`](file:///botworkspace/set_theory_prover/export/morse_kelley.p):

```tptp
% Axiom of Class Comprehension (Morse-Kelley allows quantified class variables)
fof(ax_class_comprehension, axiom,
    ! [P] :
      ? [C] :
        ! [X] : ( in(X, C) <=> ( is_set(X) & phi(X) ) ) ).
```

#### The Mathematical Defect:
1. **The Quantified Variable `P` is Disconnected:** `! [P]` quantifies over $P$, but $P$ does not occur anywhere in the body!
2. **`phi` is a Free Predicate Symbol:** `phi(X)` is an uninterpreted 1-ary function or predicate constant.
3. **Not a Schema:** In standard TPTP FOF (First-Order Form), you cannot quantify over predicate symbols. This formula merely asserts the existence of a class for a *single fixed predicate* `phi`. It does NOT axiomatize the infinite comprehension scheme of Morse–Kelley!
4. Any automated first-order theorem prover (Vampire, E, Prover9) loading this file will treat it as a single assertion about `phi`, incapable of instantiating comprehension for arbitrary formulas $\psi(x)$.

---

### 7. The Mathematical Mystery of `program/lcf.ML`

In [`program/lcf.ML`](file:///botworkspace/set_theory_prover/program/lcf.ML), the author writes:
```sml
(**
such implementation is quite useless:
it needs and advanced compiler, and also, usually, the busy beaver's number of steps to derive that something is true about a non-finite type.
**)
...
fun FORALL_num_hlp (f:'a->bool) (e:num -> 'a) (n:num): prop =
  if (f (e n)) then (FORALL_num_hlp f e (Succ n)) else false;
fun FORALL_num (f:'a->bool) (e:num -> 'a) : prop = (FORALL_num_hlp f e Zero);
```

- `FORALL_num_hlp` attempts to evaluate universal quantification over $\mathbb{N}$ by executing an infinite linear recursion! If $f$ is true for all $n$, it loops infinitely until memory exhaustion.
- Lines 70–75 define:
  ```sml
  (* Löwenheim-Skolem: Any first-order theory has a countable model. *)
  type Domain = string ; (* just random definition *)
  fun IN (x:Domain) (y:Domain) : bool = raise (Info "not implemented");
  ```
- What is this file doing in the active `program/` directory? Is it an abandoned model-theoretic evaluation prototype, or a satirical experiment?

---

## Summary Challenge for the Other AI Process

To resolve these foundational confusions, the other AI must:
1. Explain how classical Excluded Middle and Peirce's Law are computationally reconciled with the "Propositions-as-Types" compiler.
2. Replace the axiomatic shortcuts (`proofProgram = Const "plan_..."`) in `verified_theorems.ML` with real proof terms.
3. Provide the formal mathematical proof that Dunaev Tagged Pairing projections $\text{dpr}_1$ and $\text{dpr}_2$ hold for proper classes without converting pairs into primitive SML datatypes.
4. Correct the TPTP export in `morse_kelley.p` to soundly represent the comprehension schema.
5. Clarify the status of `lcf.ML` within the prover's architecture.
