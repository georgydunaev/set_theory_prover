/- formal/lean/ContinuumHypothesis/Injections.lean
What the formulas for ordered pairs, ω and injections say under forcing, and names of reals. -/
import ContinuumHypothesis.Axioms

namespace ContinuumHypothesis

open Forcing
variable {P : Type} [Forcing P]

/-! ### Pairs -/

def upair (a b : Name P) : Name P := .range fun i : Bool => cond i a b
/-- the ordered pair of Kuratowski -/
def opair (a b : Name P) : Name P := upair (upair a a) (upair a b)

theorem memF_upair {z a b : Name P} {p : P} : memF z (upair a b) p ↔ Dense p (fun q => eqF z a q ∨ eqF z b q) := by
  rw [upair, memF_range]
  constructor
  · exact fun h => h.imp fun _ _ ⟨i, e⟩ => by cases i; exact .inr e; exact .inl e
  · exact fun h => h.imp fun _ _ e => e.elim (fun e => ⟨true, e⟩) (fun e => ⟨false, e⟩)

theorem eqF_upair_iff {z a b : Name P} {p : P} : eqF z (upair a b) p ↔
    ∀ x q, q ≼ p → (memF x z q ↔ Dense q (fun r => eqF x a r ∨ eqF x b r)) := by
  constructor
  · exact fun h x q hq => ⟨fun k => memF_upair.1 (memF_congr_right (eqF_mono hq h) k),
      fun k => memF_congr_right (eqF_symm _ (eqF_mono hq h)) (memF_upair.2 k)⟩
  · exact fun h => eqF_ext fun x q hq => (h x q hq).trans memF_upair.symm

theorem upair_congr {a b c d : Name P} {p : P} (h : eqF a c p) (k : eqF b d p) : eqF (upair a b) (upair c d) p := by
  refine eqF_upair_iff.2 fun x q hq => memF_upair.trans ⟨fun m => m.imp fun r hr o => ?_, fun m => m.imp fun r hr o => ?_⟩
  · exact o.imp (fun e => eqF_trans _ e (eqF_mono (trans hr hq) h)) (fun e => eqF_trans _ e (eqF_mono (trans hr hq) k))
  · exact o.imp (fun e => eqF_trans _ e (eqF_symm _ (eqF_mono (trans hr hq) h)))
      (fun e => eqF_trans _ e (eqF_symm _ (eqF_mono (trans hr hq) k)))

theorem opair_congr {a b c d : Name P} {p : P} (h : eqF a c p) (k : eqF b d p) : eqF (opair a b) (opair c d) p :=
  upair_congr (upair_congr h h) (upair_congr h k)

theorem upair_inj {a b c d : Name P} {p : P} (h : eqF (upair a b) (upair c d) p) :
    Dense p (fun q => (eqF a c q ∧ eqF b d q) ∨ (eqF a d q ∧ eqF b c q)) := by
  have left : ∀ a b : Name P, memF a (upair a b) p := fun a b => mem_range (fun i : Bool => cond i a b) true p
  have right : ∀ a b : Name P, memF b (upair a b) p := fun a b => mem_range (fun i : Bool => cond i a b) false p
  have h' := eqF_symm _ h
  have h1 := memF_upair.1 (memF_congr_right h (left a b))
  have h2 := memF_upair.1 (memF_congr_right h (right a b))
  have h3 := memF_upair.1 (memF_congr_right h' (left c d))
  have h4 := memF_upair.1 (memF_congr_right h' (right c d))
  refine h1.bind fun q1 l1 o1 => Dense.bind (h2.mono l1) fun q2 l2 o2 => Dense.bind (h3.mono (trans l2 l1)) fun q3 l3 o3 =>
    Dense.imp (h4.mono (trans l3 (trans l2 l1))) fun q l4 o4 => ?_
  replace o1 := o1.imp (eqF_mono (trans l4 (trans l3 l2))) (eqF_mono (trans l4 (trans l3 l2)))
  replace o2 := o2.imp (eqF_mono (trans l4 l3)) (eqF_mono (trans l4 l3))
  replace o3 := o3.imp (eqF_mono l4) (eqF_mono l4)
  rcases o1 with o1 | o1
  · rcases o2 with o2 | o2
    · refine .inl ⟨o1, ?_⟩
      rcases o4 with o4 | o4
      · exact eqF_trans _ o2 (eqF_trans _ (eqF_symm _ o1) (eqF_symm _ o4))
      · exact eqF_symm _ o4
    · exact .inl ⟨o1, o2⟩
  · rcases o3 with o3 | o3
    · refine .inl ⟨eqF_symm _ o3, ?_⟩
      rcases o2 with o2 | o2
      · exact eqF_trans _ o2 (eqF_trans _ o3 o1)
      · exact o2
    · exact .inr ⟨o1, eqF_symm _ o3⟩

theorem opair_inj {a b c d : Name P} {p : P} (h : eqF (opair a b) (opair c d) p) : eqF a c p ∧ eqF b d p := by
  have : Dense p (fun q => eqF a c q ∧ eqF b d q) := by
    refine (upair_inj h).bind fun q _ o => ?_
    rcases o with ⟨o1, o2⟩ | ⟨o1, o2⟩
    · refine (upair_inj o1).bind fun r hr k => ?_
      have ac : eqF a c r := k.elim And.left And.left
      refine (upair_inj (eqF_mono hr o2)).imp fun s hs k => ?_
      rcases k with k | k
      · exact k
      · exact ⟨eqF_mono hs ac, eqF_trans _ k.2 (eqF_trans _ (eqF_symm _ (eqF_mono hs ac)) k.1)⟩
    · refine (upair_inj o1).bind fun r hr k => ?_
      have acd : eqF a c r ∧ eqF a d r := k.elim (fun k => k) (fun k => ⟨k.2, k.1⟩)
      refine (upair_inj (eqF_mono hr o2)).imp fun s hs k => ?_
      have bc : eqF b c s := k.elim And.right And.right
      exact ⟨eqF_mono hs acd.1, eqF_trans _ bc (eqF_trans _ (eqF_symm _ (eqF_mono hs acd.1)) (eqF_mono hs acd.2))⟩
  exact ⟨(eqF_regular _ _).bind this fun _ _ h => h.1, (eqF_regular _ _).bind this fun _ _ h => h.2⟩

theorem forces_isPair {e : Nat → Name P} {z x y : Nat} {p : P} :
    forces (.isPair z x y) e p ↔ eqF (e z) (upair (e x) (e y)) p := by
  simp only [Fm.isPair, forces_all, forces_iff, forces_mem, forces_or, forces_eq, cons_zero, cons_succ]
  exact eqF_upair_iff.symm

theorem forces_isOPair {e : Nat → Name P} {z x y : Nat} {p : P} :
    forces (.isOPair z x y) e p ↔ eqF (e z) (opair (e x) (e y)) p := by
  simp only [Fm.isOPair, forces_ex, forces_and, forces_isPair, cons_zero, cons_succ]
  constructor
  · intro h
    refine (eqF_regular _ _).bind h fun q _ ⟨s, k⟩ => (eqF_regular _ _).bind k fun r _ ⟨t, hs, ht, hz⟩ => ?_
    exact eqF_trans _ hz (upair_congr hs ht)
  · intro h
    exact dense_of fun q hq => ⟨_, dense_of fun r hr => ⟨_, eqF_refl _ _, eqF_refl _ _, eqF_mono (trans hr hq) h⟩⟩

theorem forces_opairIn {e : Nat → Name P} {x y g : Nat} {p : P} :
    forces (.opairIn x y g) e p ↔ memF (opair (e x) (e y)) (e g) p := by
  simp only [Fm.opairIn, forces_exIn, forces_isOPair, cons_zero, cons_succ]
  exact ⟨fun h => (memF_regular _ _).bind h fun q _ ⟨z, hz, e⟩ => memF_congr_left e hz,
    fun h => dense_of fun q hq => ⟨_, memF_mono hq h, eqF_refl _ _⟩⟩

/-! ### Injections -/

/-- g is an injection from a to b -/
structure IsInj (g a b : Name P) (p : P) : Prop where
  total : ∀ x q, q ≼ p → memF x a q → Dense q (fun r => ∃ y, memF y b r ∧ memF (opair x y) g r)
  func : ∀ x y z q, q ≼ p → memF (opair x y) g q → memF (opair x z) g q → eqF y z q
  inj : ∀ x y z q, q ≼ p → memF (opair x z) g q → memF (opair y z) g q → eqF x y q

theorem forces_injects {e : Nat → Name P} {a b : Nat} {p : P} :
    forces (.injects a b) e p ↔ Dense p (fun q => ∃ g, IsInj g (e a) (e b) q) := by
  simp only [Fm.injects, forces_ex, forces_and, forces_allIn, forces_exIn, forces_all, forces_imp, forces_opairIn,
    forces_eq, cons_zero, cons_succ]
  constructor
  · exact fun h => h.imp fun q _ ⟨g, h1, h2, h3⟩ => ⟨g, h1, fun x y z r hr k l => h2 x y z r hr ⟨k, l⟩,
      fun x y z r hr k l => h3 x y z r hr ⟨k, l⟩⟩
  · exact fun h => h.imp fun q _ ⟨g, h⟩ => ⟨g, h.total, fun x y z r hr k => h.func x y z r hr k.1 k.2,
      fun x y z r hr k => h.inj x y z r hr k.1 k.2⟩

/-- The injection that sends u i to v i, for the i in w. -/
theorem isInj_mk {I : Type} (u v : I → Name P) (w : I → Down P) {a b : Name P} {p : P}
    (total : ∀ x q, q ≼ p → memF x a q → Dense q (fun r => ∃ i, (w i).has r ∧ eqF x (u i) r ∧ memF (v i) b r))
    (func : ∀ i j q, q ≼ p → (w i).has q → (w j).has q → eqF (u i) (u j) q → eqF (v i) (v j) q)
    (inj : ∀ i j q, q ≼ p → (w i).has q → (w j).has q → eqF (v i) (v j) q → eqF (u i) (u j) q) :
    IsInj (.mk I (fun i => opair (u i) (v i)) w) a b p where
  total x q hq hx := (total x q hq hx).imp fun r _ ⟨i, hi, ex, hv⟩ =>
    ⟨v i, hv, dense_of fun s hs => ⟨i, (w i).mono hs hi, opair_congr (eqF_mono hs ex) (eqF_refl _ _)⟩⟩
  func x y z q hq h k := by
    refine (eqF_regular _ _).bind h fun r hr ⟨i, hi, ei⟩ => (eqF_regular _ _).bind (memF_mono hr k) fun s hs ⟨j, hj, ej⟩ => ?_
    have ⟨e1, e2⟩ := opair_inj (eqF_mono hs ei)
    have ⟨e3, e4⟩ := opair_inj ej
    exact eqF_trans _ e2 (eqF_trans _ (func i j s (trans hs (trans hr hq)) ((w i).mono hs hi) hj
      (eqF_trans _ (eqF_symm _ e1) e3)) (eqF_symm _ e4))
  inj x y z q hq h k := by
    refine (eqF_regular _ _).bind h fun r hr ⟨i, hi, ei⟩ => (eqF_regular _ _).bind (memF_mono hr k) fun s hs ⟨j, hj, ej⟩ => ?_
    have ⟨e1, e2⟩ := opair_inj (eqF_mono hs ei)
    have ⟨e3, e4⟩ := opair_inj ej
    exact eqF_trans _ e1 (eqF_trans _ (inj i j s (trans hs (trans hr hq)) ((w i).mono hs hi) hj
      (eqF_trans _ (eqF_symm _ e2) e4)) (eqF_symm _ e3))

/-! ### ω and the reals -/

theorem num_mem {m n : Nat} (h : m < n) (p : P) : memF (num m) (num n) p := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    refine memF_succ.2 (dense_of fun q hq => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact .inl (memF_mono hq (ih h))
    · exact .inr (h ▸ eqF_refl _ _)

theorem num_inj {m n : Nat} {p : P} (h : eqF (num m) (num n) p) : m = n := by
  rcases Nat.lt_trichotomy m n with l | l | l
  · exact (not_mem_self _ _ (memF_congr_left h (num_mem l p)) |>.elim)
  · exact l
  · exact (not_mem_self _ _ (memF_congr_left (eqF_symm _ h) (num_mem l p)) |>.elim)

theorem forces_isOmega {e : Nat → Name P} {w : Nat} {p : P} (h : forces (.isOmega w) e p) : eqF (e w) omega p := by
  simp only [Fm.isOmega, Fm.sub, forces_and, forces_all, forces_imp, forces_inductive, forces_allIn, forces_mem,
    cons_zero, cons_succ] at h
  obtain ⟨⟨h0, hs⟩, least⟩ := h
  refine eqF_ext fun z q hq => ⟨least omega p (refl p) (omega_inductive p) z q hq, fun k => ?_⟩
  refine (memF_regular _ _).bind (memF_range.1 k) fun r hr ⟨n, en⟩ => memF_congr_left (eqF_symm _ en) ?_
  have : ∀ n, memF (num n) (e w) p := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact hs _ p (refl p) ih
  exact memF_mono (trans hr hq) (this n)

/-- sets of natural numbers -/
abbrev Real : Type := Nat → Prop

/-- the name of the set x -/
def chk (x : Real) : Name P := .mk Nat num fun n => ⟨fun _ => x n, fun _ h => h⟩

theorem mem_chk {x : Real} {n : Nat} {p : P} : memF (num n) (chk x) p ↔ x n := by
  constructor
  · intro h
    obtain ⟨_, _, m, hm, e⟩ := h p (refl p)
    exact num_inj e ▸ hm
  · exact fun h => dense_of fun q _ => ⟨n, h, eqF_refl _ _⟩

theorem chk_inj {x y : Real} {p : P} (h : eqF (chk x) (chk y) p) : x = y :=
  funext fun _ => propext ⟨fun k => mem_chk.1 (memF_congr_right h (mem_chk.2 k)),
    fun k => mem_chk.1 (memF_congr_right (eqF_symm _ h) (mem_chk.2 k))⟩

theorem chk_sub (x : Real) {z : Name P} {p : P} (h : memF z (chk x) p) : memF z omega p :=
  memF_range.2 (Dense.imp h fun _ _ ⟨n, _, e⟩ => ⟨n, e⟩)

/-- descending sequences of conditions have lower bounds -/
def Closed (P : Type) [Forcing P] : Prop := ∀ s : Nat → P, (∀ n, s (n + 1) ≼ s n) → ∃ q, ∀ n, q ≼ s n

/-- A closed order adds no set of natural numbers. -/
theorem exists_real (cl : Closed P) {y : Name P} {p : P} (h : ∀ z q, q ≼ p → memF z y q → memF z omega q) :
    Dense p (fun q => ∃ x, eqF y (chk x) q) := by
  intro q hq
  have step : ∀ (n : Nat) (r : P), ∃ s, s ≼ r ∧ (memF (num n) y s ∨ ∀ t, t ≼ s → ¬ memF (num n) y t) := by
    intro n r
    by_cases k : ∃ s, s ≼ r ∧ memF (num n) y s
    · obtain ⟨s, hs, m⟩ := k
      exact ⟨s, hs, .inl m⟩
    · exact ⟨r, refl r, .inr fun t ht m => k ⟨t, ht, m⟩⟩
  let next : Nat → P → P := fun n r => Classical.choose (step n r)
  have hnext := fun n r => Classical.choose_spec (step n r)
  let s : Nat → P := fun n => Nat.rec q next n
  obtain ⟨r, hr⟩ := cl s fun n => (hnext n (s n)).1
  refine ⟨r, hr 0, fun n => memF (num n) y r, eqF_ext fun z t ht => ⟨fun k => ?_, fun k => ?_⟩⟩
  · refine (memF_regular _ _).bind (memF_range.1 (h z t (trans ht (trans (hr 0) hq)) k)) fun u hu ⟨n, en⟩ => ?_
    refine memF_congr_left (eqF_symm _ en) (mem_chk.2 ?_)
    rcases (hnext n (s n)).2 with m | m
    · exact memF_mono (hr (n + 1)) m
    · exact (m u (trans (trans hu ht) (hr (n + 1))) (memF_congr_left en (memF_mono hu k))).elim
  · exact (memF_regular _ _).bind k fun u hu ⟨n, hn, en⟩ => memF_congr_left (eqF_symm _ en) (memF_mono (trans hu ht) hn)

end ContinuumHypothesis
