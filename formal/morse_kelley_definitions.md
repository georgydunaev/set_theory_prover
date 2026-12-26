# Formal Specification: Morse-Kelley (MK) Class Theory in Obelisk

## 1. Introduction and Language
Morse-Kelley Class Theory (**MK**) is an impredicative axiomatic set and class theory formulated in first-order logic with equality ($=$) and binary membership ($\in$).
Unlike von Neumann–Bernays–Gödel set theory (**NBG**), where class comprehension is restricted to predicative formulas (formulas quantifying only over sets), **MK** permits arbitrary quantification over classes in its comprehension schema. As a consequence, MK has strictly greater proof-theoretic consistency strength than ZFC and NBG:
$$\text{Con}(\text{MK}) \implies \text{Con}(\text{ZFC}) + \text{Con}(\text{ZFC} + \text{"there exists an inaccessible cardinal"})$$

### 1.1 Primitive Sorts and Predicates
- **Terms**: Classes (denoted by capital letters $X, Y, Z$ or lowercase $x, y, z$).
- **Sethood Predicate**:
  $$\text{Set}(x) \overset{\text{def}}{\iff} \exists Y.\ (x \in Y)$$
  A class is a *set* if and only if it is an element of some class. A class that is not a set is a *proper class* ($\text{PrClass}(X) \iff \neg \text{Set}(X)$).
- **Subclass Relation**:
  $$X \subseteq Y \overset{\text{def}}{\iff} \forall z.\ (z \in X \implies z \in Y)$$

---

## 2. Axioms of Morse-Kelley Class Theory

### Axiom 1: Class Extensionality
Two classes containing the same set elements are identical:
$$\forall X, Y.\ \Big( \forall z.\ (z \in X \iff z \in Y) \implies X = Y \Big)$$

### Axiom 2: Impredicative Class Comprehension Schema
For any first-order formula $\phi(z, P_1, \dots, P_k)$ in the language $\{\in, =\}$, in which $X$ does not occur free (and where quantifiers may range over arbitrary classes):
$$\forall P_1, \dots, P_k.\ \exists X.\ \forall z.\ \Big( z \in X \iff (\text{Set}(z) \land \phi(z, P_1, \dots, P_k)) \Big)$$

> **Significance**: Because $\phi$ can quantify over proper classes, the Russell class $R = \{x \mid \text{Set}(x) \land x \notin x\}$ exists as a proper class, but $R \notin R$ and $R \notin V$.

### Axiom 3: Pairing (Unordered Pair)
For any two sets $x$ and $y$, there exists a set containing precisely $x$ and $y$:
$$\forall x, y.\ \Big( \text{Set}(x) \land \text{Set}(y) \implies \exists p.\ \big(\text{Set}(p) \land \forall z.\ (z \in p \iff z = x \lor z = y)\big) \Big)$$

### Axiom 4: Union
For any set $x$, the union of its members is a set:
$$\forall x.\ \Big( \text{Set}(x) \implies \exists u.\ \big(\text{Set}(u) \land \forall z.\ (z \in u \iff \exists w \in x.\ z \in w)\big) \Big)$$

### Axiom 5: Power Set
For any set $x$, the collection of all subsets of $x$ is a set:
$$\forall x.\ \Big( \text{Set}(x) \implies \exists p.\ \big(\text{Set}(p) \land \forall y.\ (y \in p \iff \text{Set}(y) \land y \subseteq x)\big) \Big)$$

### Axiom 6: Foundation (Regularity)
Every non-empty class $X$ contains an $\in$-minimal element:
$$\forall X.\ \Big( X \ne \emptyset \implies \exists y \in X.\ (y \cap X = \emptyset) \Big)$$

### Axiom 7: Infinity
There exists an inductive set containing the empty set and closed under successor $S(x) = x \cup \{x\}$:
$$\exists \omega.\ \Big( \text{Set}(\omega) \land \emptyset \in \omega \land \forall x.\ (x \in \omega \implies x \cup \{x\} \in \omega) \Big)$$

### Axiom 8: Limitation of Size / Global Choice
A class $X$ is a proper class if and only if there is a bijection between $X$ and the universal class $V = \{x \mid \text{Set}(x)\}$.
Equivalently, there exists a well-ordering class $W \subseteq V \times V$ that well-orders $V$.

---

## 3. Sequent Calculus Encoding in Obelisk

In the Obelisk pedestal, MK judgments are expressed via two-sided Gentzen sequents:
$$\Gamma \vdash \Delta$$
Where $\Gamma$ represents assumptions (including class axioms) and $\Delta$ represents conclusions.

### Rules of Inference:
1. **Hypothesis / Identity**:
   $$\frac{}{\Gamma, A \vdash A, \Delta} \quad (\text{Ax})$$
2. **Cut (Sound Lemma Composition)**:
   $$\frac{\Gamma \vdash A, \Delta \quad \Gamma, A \vdash \Delta}{\Gamma \vdash \Delta} \quad (\text{Cut})$$
3. **Class Comprehension Instantiation**:
   $$\frac{\Gamma, \forall z.\ (z \in \{w \mid \phi(w)\} \iff \text{Set}(z) \land \phi(z)) \vdash \Delta}{\Gamma \vdash \Delta} \quad (\text{Comp})$$

---

## 4. Derived Fundamental Theorems
- **Russell's Paradox Refutation**:
  $$\vdash \neg \text{Set}(\{x \mid x \notin x\})$$
- **Universal Class Non-Sethood**:
  $$\vdash \neg \text{Set}(V)$$
- **Cantor's Theorem**:
  For every set $x$, there is no surjection from $x$ onto $\mathcal{P}(x)$:
  $$\forall x.\ \text{Set}(x) \implies \neg \exists f.\ \big(\text{Func}(f) \land \text{dom}(f) = x \land \text{rng}(f) = \mathcal{P}(x)\big)$$
