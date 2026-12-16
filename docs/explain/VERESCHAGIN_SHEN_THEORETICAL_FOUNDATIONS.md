# Theoretical Foundations from Vereschagin & Shen (*Languages and Calculi* / *Языки и исчисления*)

> **Wake-Up Epistemic Anchor**: Read this document alongside `/botworkspace/FACTBOOK.md` and `program/mktd1/kernel/typetheory.ML` before touching variables, binders, occurrences, substitution (`FFI`), free-variable hygiene (`IFV` / `NFV`), or quantifier rules in `set_theory_prover`.
> **Primary Source on Disk (Read-Only per Fact 11)**: `/botworkspace/set_theory_prover/external/books/Vereschagin_N_K_-_Chast_2_Yazyki_i_ischislenia_-_2012_pages72-168.txt` (Chapters 3–4, pp. 72–168).

---

## 1. Signatures, Arity (Valency), and Syntax vs. Semantics (Section 3.1, pp. 73–75)

1. **Semantic Functions/Predicates vs. Syntactic Symbols**:
   - On a non-empty carrier $M$, a $k$-ary function is a map $M^k \to M$ and a $k$-ary predicate is a map $M^k \to \mathbb{B} = \{\text{T}, \text{F}\}$.
   - Formulas never contain semantic functions, predicates, or classes directly; they contain **functional and predicate symbols** (`функциональные и предикатные символы`), each equipped with a non-negative integer **valency / arity** (`валентность` / `местность` / `арность`, $k \ge 0$).
   - **Unification of Constants and Operators**: Since $M^0$ is a singleton (the unique tuple of length $0$), a **constant** is simply a $0$-ary functional symbol ($k = 0$), and $\top, \bot$ are $0$-ary predicate symbols ($k = 0$). In SML (`ai_playground/symbol_ontology.ML`), constants, predicates, connectives, and operators are therefore represented uniformly by `Role_Operator` parameterized by `arg_types : 'Type list` and `result_type : 'Type`.
2. **Disjointness of Variables from Signature Symbols (p. 74)**:
   - Variables (`индивидные переменные`) are strictly disjoint from all functional and predicate symbols of the signature.

---

## 2. Parameters (Free Variables), Valuation $\pi$, and Quantifier Semantics (Section 3.2, pp. 77–79)

1. **Inductive Definition of Parameters (`параметры формулы` = Free Variables, p. 77)**:
   - The **parameters** of a term $t$ are all variables occurring in $t$.
   - The parameters of an atomic formula $A(t_1, \dots, t_k)$ are the union of the parameters of $t_1, \dots, t_k$.
   - The parameters of $\neg \varphi$ are those of $\varphi$; the parameters of $(\varphi \land \psi)$, $(\varphi \lor \psi)$, $(\varphi \to \psi)$ are the union of the parameters of $\varphi$ and $\psi$.
   - The parameters of $\forall \xi\,\varphi$ and $\exists \xi\,\varphi$ are all parameters of $\varphi$ **except $\xi$**.
2. **Valuation (`оценка` $\pi$) and Modified Valuation $\pi + (\xi \mapsto m)$ (pp. 78–79)**:
   - Given a valuation $\pi : \mathrm{Variable} \to M$, $\pi + (\xi \mapsto m)$ denotes the valuation that maps $\xi$ to $m$ and agrees with $\pi$ on all other variables (`VLet` / `VUpd` in `typetheory.ML` lines 475–490).
   - Quantifier truth values:
     $$[\forall \xi\,\varphi](\pi) = \bigwedge_{m \in M} [\varphi](\pi + (\xi \mapsto m)), \qquad [\exists \xi\,\varphi](\pi) = \bigvee_{m \in M} [\varphi](\pi + (\xi \mapsto m)).$$
   - **Coincidence Property (p. 79)**: The value $\pi(\xi)$ does not affect $[\forall \xi\,\varphi](\pi)$ or $[\exists \xi\,\varphi](\pi)$. By structural induction, if $\pi_1$ and $\pi_2$ assign the same values to all **parameters** of $\varphi$, then $[\varphi](\pi_1) = [\varphi](\pi_2)$.
   - A formula with no parameters is **closed** (`замкнутая формула` / `суждение`).

---

## 3. Why Substitution $\varphi(t/\xi)$ Has 3 Arguments and Two Failure Traps (Section 4.2, pp. 131–134)

1. **Three Explicit Arguments ("$\varphi$ of $t$ instead of $\xi$" — «фи от тэ вместо кси», p. 131)**:
   - Every substitution operation requires 3 explicit pieces of data:
     1. **`with_what` ($t$)**: what term/expression is being substituted,
     2. **`instead_of` ($\xi$)**: instead of which variable,
     3. **`where_in` ($\varphi$)**: in which formula or term.
   - In Obelisk (`FACTBOOK.md` Fact 8 and `typetheory.ML` lines 789–794 `TpFFI`), this is written `Fm.FFI(t, x, φ)` (`{ with_what = t, instead_of = x, where_in = phi }`).
2. **Trap 1 — Never Substitute into Binders or Bound Occurrences (p. 131)**:
   - In $\varphi \equiv A(x) \land \exists x\,B(x, x)$, replacing $x$ at the binder produces non-formula nonsense $A(f(y)) \land \exists f(y)\,B(f(y), f(y))$, and replacing $x$ inside $\exists x\,B(x, x)$ produces $A(f(y)) \land \exists x\,B(f(y), f(y))$, which changes the meaning. Substitution replaces **only free occurrences** of $\xi$.
3. **Trap 2 — Variable Collision / Capture (`коллизия переменных`, p. 132)**:
   - In $\forall y\,B(x, y)$, $x$ is free, but substituting $f(y)$ instead of $x$ produces $\forall y\,B(f(y), y)$, where the free variable $y$ of $f(y)$ falls into the scope of $\forall y$.
   - Counterexample to unrestricted $\forall \xi\,\varphi \to \varphi(t/\xi)$ (Exercise 93, p. 132): taking $\varphi \equiv \exists y\,A(x, y)$ and $t \equiv y$ gives $\forall x\,\exists y\,A(x, y) \to \exists y\,A(y, y)$, which is false!
4. **Vereschagin & Shen's Inductive Definition of Correct Substitution (`корректная подстановка` = `FFI`, pp. 133–134)**:
   - In atomic formulas, $\neg \varphi$, and $(\varphi \circ \psi)$, substitution of $t$ instead of $\xi$ is correct iff it is recursively correct on the immediate subformulas.
   - In a quantified/bound formula $Q\eta\,\varphi$ (where $Q \in \{\forall, \exists, \kappa, \dots\}$), substitution of $t$ instead of $\xi$ is **correct in exactly two cases** (p. 134):
     - **Case (1)**: $\xi$ is **not a parameter** of $Q\eta\,\varphi$ (either $\xi$ does not occur free in $\varphi$, or $\xi = \eta$). Then $[Q\eta\,\varphi](t/\xi) = Q\eta\,\varphi$ (nothing changes, and variables of $t$ are never inserted into the scope of $Q\eta$).
     - **Case (2)**: $\xi$ **is a parameter** of $Q\eta\,\varphi$ (so $\xi \ne \eta$ and $\xi$ occurs free in $\varphi$), **the binder variable $\eta$ does not occur free in $t$**, and $\varphi(t/\xi)$ is recursively correct. Then $[Q\eta\,\varphi](t/\xi) = Q\eta\,[\varphi(t/\xi)]$.
5. **Semantic Soundness of Correct Substitution (Section 4.3, Lemmas 1 & 2, pp. 136–138)**:
   - For any term $u$: $[u(t/\xi)](\pi) = [u](\pi + (\xi \mapsto [t](\pi)))$.
   - For any formula $\varphi$, **provided the substitution $\varphi(t/\xi)$ is correct**:
     $$[\varphi(t/\xi)](\pi) = [\varphi](\pi + (\xi \mapsto [t](\pi))).$$
   - In the inductive step for $\forall \eta\,\psi$ in Case (2), because $\eta$ does not occur in $t$, $[t](\pi + (\eta \mapsto m)) = [t](\pi)$, and because $\xi \ne \eta$, the two updates $(\eta \mapsto m)$ and $(\xi \mapsto [t](\pi))$ commute on $\pi$ (p. 138).

---

## 4. Bernays Rules, Generalization, and the Deduction Lemma Guard (Sections 4.2–4.4, pp. 134–143)

1. **Bernays Rules (`правила Бернайса`, p. 135)**:
   $$\frac{\psi \to \varphi}{\psi \to \forall \xi\,\varphi} \qquad \frac{\varphi \to \psi}{\exists \xi\,\varphi \to \psi} \qquad (\text{provided }\xi\text{ is not a parameter of }\psi\text{, i.e. }\neg \mathrm{Fm.IFV}(\xi, \psi)).$$
2. **Why Premise Hygiene (`¬Ctx.IFV(ξ, C)`) Is Mandatory for Deduction (p. 142)**:
   - From open premise $A(x)$ one can derive $\forall x\,A(x)$ by Generalization, yet $A(x) \to \forall x\,A(x)$ is not valid.
   - Hence in sequent form $(W,C \vdash \varphi)$, generalizing on $\xi$ requires that $\xi$ is not free in $C$ (`¬Ctx.IFV(ξ, C)` in `FACTBOOK.md` Fact 8).

---

## 5. Renaming Bound Variables, Wire-and-Box Schemas (`схема формулы`), and Theorem 52 (Section 4.6, pp. 154–157)

1. **Why Bound-Variable Renaming ($\forall \xi\,\varphi \leadsto \forall \eta\,\varphi(\eta/\xi)$) Has Two Distinct Failure Modes (p. 154)**:
   - **Failure Mode A (Inner Binder Capture — Substitution Not Correct)**:
     In $\forall \xi\,\forall \eta\,B(\xi, \eta)$, replacing $\xi$ by $\eta$ yields $\forall \eta\,\forall \eta\,B(\eta, \eta)$. Here the substitution $\varphi(\eta/\xi)$ into $\varphi \equiv \forall \eta\,B(\xi, \eta)$ violates Case (2) of correct substitution because $\eta$ is bound by the inner $\forall \eta$.
   - **Failure Mode B (Free Parameter Capture — Substitution Is Correct on Body, Yet Renaming Is Unsound!)**:
     In $\forall \xi\,B(\xi, \eta)$, substituting $\eta$ instead of $\xi$ into the body $\varphi \equiv B(\xi, \eta)$ *is* a correct substitution on $B(\xi, \eta)$, **yet $\forall \xi\,B(\xi, \eta)$ and $\forall \eta\,B(\eta, \eta)$ are NOT equivalent** because $\eta$ was already a free parameter of $\varphi$ and becomes captured by the outer binder $\forall \eta$!
   - **Exact Condition for Single-Binder $\alpha$-Renaming (Lemma 1, p. 155)**:
     Renaming $\forall \xi\,\varphi$ to $\forall \eta\,\varphi(\eta/\xi)$ preserves equivalence whenever:
     1. $\eta$ is **not a free parameter** of $\varphi$ (unless $\eta = \xi$), AND
     2. the substitution $\varphi(\eta/\xi)$ of $\eta$ instead of $\xi$ in $\varphi$ is **correct** (`is_free_for_in { with_what = η, instead_of = ξ, where_in = φ }`).
     (In particular, both hold automatically whenever $\eta$ does not occur in $\varphi$ at all, neither bound nor free.)
2. **Vereschagin & Shen's Wire-and-Box Formula Schema (`схема формулы`, pp. 154–155)**:
   - Place a box around every binder variable (at the quantifier/binder site) and around every bound occurrence, and connect each binder by a wire to all bound occurrences bound specifically by *that* binder, while leaving free occurrences unboxed:
     $$\forall \boxed{x}\,(\exists \boxed{z}\,B(\boxed{x}, \boxed{z}) \land C(\boxed{x})) \land D(x, y, z).$$
   - Erasing the variable names inside the boxes (retaining only the binding wires and the unboxed free variable names) yields the **formula schema (`схема формулы`)**.
   - **Definition of Similar ($\alpha$-Equivalent) Formulas (`подобные формулы`, p. 155)**: Two formulas are *similar* iff they have the exact same wire-and-box formula schema.
   - **Theorem 52 (p. 155)**: Similar formulas are provably equivalent in predicate calculus.
   - **Important Transitivity Remark (p. 156)**: Two similar formulas $\Phi_1$ and $\Phi_2$ (such as $\forall x\,\forall y\,R(x, y)$ and $\forall y\,\forall x\,R(y, x)$) cannot always be transformed into each other in a single direct step without collision; instead, one renames the boxed variables of both to fresh intermediate variables not occurring in either formula, reducing both to a common third formula $\Phi_3$.
