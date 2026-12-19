/- formal/lean/ContinuumHypothesis/Axioms.lean
Every axiom of ZFC is forced by every condition, for every forcing order. -/
import ContinuumHypothesis.Forcing
import ContinuumHypothesis.WellOrder

namespace ContinuumHypothesis

open Forcing
variable {P : Type} [Forcing P]

def Down.top : Down P := ⟨fun _ => True, fun _ h => h⟩
def Down.ofRegular (X : P → Prop) (h : Regular X) : Down P := ⟨X, h.mono⟩

/-- the name of the set of all values of f -/
def Name.range {A : Type} (f : A → Name P) : Name P := .mk A f fun _ => Down.top

theorem memF_mk {x : Name P} {A : Type} {f : A → Name P} {w : A → Down P} {p : P} :
    memF x (.mk A f w) p ↔ Dense p (fun r => ∃ a, (w a).has r ∧ eqF x (f a) r) := Iff.rfl

theorem memF_range {A : Type} {f : A → Name P} {x : Name P} {p : P} :
    memF x (.range f) p ↔ Dense p (fun r => ∃ a, eqF x (f a) r) := by
  simp [Name.range, memF_mk, Down.top]

theorem mem_range {A : Type} (f : A → Name P) (a : A) (p : P) : memF (f a) (.range f) p :=
  memF_range.2 (dense_of fun _ _ => ⟨a, eqF_refl _ _⟩)

theorem memF_mono {x y : Name P} {p q : P} (h : q ≼ p) (k : memF x y p) : memF x y q := (memF_regular x y).mono h k

/-- the extensions of a family of names that satisfy X -/
def Name.sep (a : Name P) (X : Name P → P → Prop) (hX : ∀ x, Regular (X x)) : Name P :=
  .mk a.Idx a.el fun i => ⟨fun p => (a.wt i).has p ∧ X (a.el i) p, fun h k => ⟨(a.wt i).mono h k.1, (hX _).mono h k.2⟩⟩

theorem memF_sep {a : Name P} {X : Name P → P → Prop} {hX : ∀ x, Regular (X x)}
    (cX : ∀ {x y p}, eqF x y p → X x p → X y p) {x : Name P} {p : P} :
    memF x (a.sep X hX) p ↔ memF x a p ∧ X x p := by
  constructor
  · intro h
    exact ⟨Dense.imp h fun q _ ⟨i, hi, e⟩ => ⟨i, hi.1, e⟩,
      (hX x).bind h fun q _ ⟨i, hi, e⟩ => cX (eqF_symm _ e) hi.2⟩
  · intro ⟨h, k⟩
    exact Dense.imp h fun q hq ⟨i, hi, e⟩ => ⟨i, ⟨hi, cX e ((hX x).mono hq k)⟩, e⟩

/-- No set is an element of itself, and there are minimal elements. -/
theorem foundation_aux (X : Name P → P → Prop) (mX : ∀ {x p q}, q ≼ p → X x p → X x q)
    (cX : ∀ {x y p}, eqF x y p → X x p → X y p) (p : P)
    (h : ∀ u q, q ≼ p → X u q → ∃ r, r ≼ q ∧ Dense r (fun s => ∃ x, memF x u s ∧ X x s)) (x : Name P) :
    ∀ q, q ≼ p → ¬ X x q := by
  induction x with
  | mk A f w ih =>
    intro q hq k
    obtain ⟨r, hr, d⟩ := h _ q hq k
    obtain ⟨s, hs, x, hx, kx⟩ := d r (refl r)
    obtain ⟨t, ht, a, _, e⟩ := hx s (refl s)
    exact ih a t (trans ht (trans hs (trans hr hq))) (cX e (mX ht kx))

theorem not_mem_self (x : Name P) (p : P) : ¬ memF x x p := by
  refine foundation_aux (fun x q => memF x x q) memF_mono (fun e h => memF_congr_right e (memF_congr_left e h)) p
    (fun u q _ k => ⟨q, refl q, dense_of fun r hr => ⟨u, memF_mono hr k, memF_mono hr k⟩⟩) x p (refl p)

/-! ### The natural numbers -/

/-- x ∪ {x} -/
def Name.succ (x : Name P) : Name P := .mk (Option x.Idx) (fun | none => x | some i => x.el i)
  (fun | none => Down.top | some i => x.wt i)

theorem memF_succ {x y : Name P} {p : P} : memF x y.succ p ↔ Dense p (fun q => memF x y q ∨ eqF x y q) := by
  constructor
  · intro h
    refine Dense.imp h fun q _ ⟨i, hi, e⟩ => ?_
    cases i with
    | none => exact .inr e
    | some i => exact .inl (memF_congr_left (eqF_symm _ e) (memF_el y i hi))
  · intro h
    refine Dense.bind h fun q _ k => ?_
    rcases k with k | k
    · exact Dense.imp k fun r _ ⟨i, hi, e⟩ => ⟨some i, hi, e⟩
    · exact dense_of fun r hr => ⟨none, trivial, eqF_mono hr k⟩

def num : Nat → Name P
  | 0 => .range Empty.elim
  | n + 1 => (num n).succ

def omega : Name P := .range num

theorem not_mem_empty (x : Name P) (p : P) : ¬ memF x (num 0) p := by
  intro h
  obtain ⟨_, _, a, _⟩ := h p (refl p)
  exact a.elim

/-! ### The axioms -/

theorem forces_isSucc {e : Nat → Name P} {s x : Nat} {p : P} :
    forces (.isSucc s x) e p ↔ eqF (e s) (e x).succ p := by
  simp only [Fm.isSucc, forces_all, forces_iff, forces_mem, forces_or, forces_eq, cons_zero, cons_succ]
  constructor
  · exact fun h => eqF_ext fun z q hq => (h z q hq).trans memF_succ.symm
  · exact fun h z q hq => ⟨fun k => memF_succ.1 (memF_congr_right (eqF_mono hq h) k),
      fun k => memF_congr_right (eqF_symm _ (eqF_mono hq h)) (memF_succ.2 k)⟩

theorem forces_empty {e : Nat → Name P} {x : Nat} {p : P} : forces (.empty x) e p ↔ eqF (e x) (num 0) p := by
  simp only [Fm.empty, forces_all, forces_neg, forces_mem, cons_zero, cons_succ]
  constructor
  · exact fun h => eqF_ext fun z q hq => ⟨fun k => (h z q hq k).elim, fun k => (not_mem_empty _ _ k).elim⟩
  · exact fun h z q hq k => not_mem_empty _ _ (memF_congr_right (eqF_mono hq h) k)

theorem forces_inductive {e : Nat → Name P} {w : Nat} {p : P} : forces (.inductive_ w) e p ↔
    memF (num 0) (e w) p ∧ ∀ x q, q ≼ p → memF x (e w) q → memF x.succ (e w) q := by
  simp only [Fm.inductive_, forces_and, forces_exIn, forces_allIn, forces_empty, forces_isSucc, cons_zero, cons_succ]
  constructor
  · exact fun ⟨h, k⟩ => ⟨(memF_regular _ _).bind h fun q _ ⟨x, hx, e⟩ => memF_congr_left e hx,
      fun x q hq hx => (memF_regular _ _).bind (k x q hq hx) fun r _ ⟨y, hy, e⟩ => memF_congr_left e hy⟩
  · exact fun ⟨h, k⟩ => ⟨dense_of fun q hq => ⟨_, memF_mono hq h, eqF_refl _ _⟩,
      fun x q hq hx => dense_of fun r hr => ⟨_, memF_mono hr (k x q hq hx), eqF_refl _ _⟩⟩

theorem succ_congr {x y : Name P} {p : P} (h : eqF x y p) : eqF x.succ y.succ p := by
  refine eqF_ext fun z q hq => ?_
  rw [memF_succ, memF_succ]
  exact ⟨fun d => d.imp fun r hr k => k.imp (memF_congr_right (eqF_mono (trans hr hq) h))
      fun k => eqF_trans _ k (eqF_mono (trans hr hq) h),
    fun d => d.imp fun r hr k => k.imp (memF_congr_right (eqF_symm _ (eqF_mono (trans hr hq) h)))
      fun k => eqF_trans _ k (eqF_symm _ (eqF_mono (trans hr hq) h))⟩

theorem omega_inductive (p : P) : memF (num 0) (omega (P := P)) p ∧
    ∀ x q, q ≼ p → memF x omega q → memF x.succ (omega (P := P)) q := by
  refine ⟨mem_range num 0 p, fun x q _ h => ?_⟩
  refine memF_range.2 ((memF_range.1 h).imp fun r _ ⟨n, e⟩ => ⟨n + 1, succ_congr e⟩)

theorem zfc_forced {φ : Fm} (h : ZFC φ) (e : Nat → Name P) (p : P) : forces φ e p := by
  cases h with
  | extensionality =>
    simp only [forces_all, forces_imp, forces_iff, forces_mem, forces_eq, cons_zero, cons_succ]
    exact fun a b q _ h => eqF_ext h
  | foundation =>
    simp only [forces_all, forces_imp, forces_ex, forces_exIn, forces_neg, forces_and, forces_mem, cons_zero, cons_succ]
    intro a q _ h r hr
    refine Classical.byContradiction fun n => ?_
    obtain ⟨s, hs, u, hu⟩ := h r hr
    refine foundation_aux (fun x q => memF x a q) memF_mono memF_congr_left r (fun u t ht hu => ?_) u s hs hu
    refine Classical.byContradiction fun m => n ⟨t, ht, u, hu, fun v hv d => m ⟨v, hv, d⟩⟩
  | pairing =>
    simp only [forces_all, forces_ex, forces_and, forces_mem, cons_zero, cons_succ]
    intro a b
    exact dense_of fun q _ => ⟨.range fun i : Bool => cond i a b, mem_range (fun i : Bool => cond i a b) true q,
      mem_range (fun i : Bool => cond i a b) false q⟩
  | union =>
    simp only [forces_all, forces_ex, forces_allIn, forces_mem, cons_zero, cons_succ]
    intro a
    refine dense_of fun q _ => ⟨.range fun i : (Σ i : a.Idx, (a.el i).Idx) => (a.el i.1).el i.2, ?_⟩
    intro y r _ hy x s hs hx
    refine memF_range.2 (Dense.bind (memF_mono hs hy) fun t ht ⟨i, _, e⟩ => ?_)
    exact Dense.imp (memF_congr_right e (memF_mono ht hx)) fun u _ ⟨j, _, e'⟩ => ⟨⟨i, j⟩, e'⟩
  | power_set =>
    simp only [Fm.sub, forces_all, forces_ex, forces_allIn, forces_imp, forces_mem, cons_zero, cons_succ]
    intro a
    refine dense_of fun q _ => ⟨.range fun w : a.Idx → Down P => .mk a.Idx a.el w, fun x r _ h => ?_⟩
    refine memF_range.2 (dense_of fun s hs => ⟨fun i => .ofRegular _ (memF_regular (a.el i) x), ?_⟩)
    refine eqF_ext fun z t ht => ⟨fun k => ?_, fun k => ?_⟩
    · exact Dense.imp (h z t (trans ht hs) k) fun u hu ⟨i, _, e⟩ => ⟨i, memF_congr_left e (memF_mono hu k), e⟩
    · exact (memF_regular _ _).bind k fun u _ ⟨i, hi, e⟩ => memF_congr_left (eqF_symm _ e) hi
  | infinity =>
    simp only [forces_ex, forces_inductive, cons_zero]
    exact dense_of fun q _ => ⟨omega, omega_inductive q⟩
  | separation φ =>
    simp only [forces_all, forces_ex, forces_iff, forces_and, forces_mem, forces_ren, cons_zero, cons_succ]
    intro a
    let X : Name P → P → Prop := fun x => forces φ (cons x (cons a e))
    have cX : ∀ {x y p}, eqF x y p → X x p → X y p := fun h => forces_congr φ fun n => by
      cases n with | zero => exact h | succ n => exact eqF_refl _ _
    refine dense_of fun q _ => ⟨a.sep X fun x => forces_regular φ _, fun x r _ => ?_⟩
    refine (memF_sep cX).trans (and_congr_right fun _ => ?_)
    have : (fun n => cons x (cons (a.sep X fun x => forces_regular φ _) (cons a e)) (cons 0 (fun n => n + 2) n))
        = cons x (cons a e) := by funext n; cases n <;> rfl
    rw [this]
  | replacement φ =>
    simp only [forces_all, forces_imp, forces_ex, forces_iff, forces_allIn, forces_exIn, forces_eq, forces_ren, cons_zero, cons_succ]
    intro a q _ h
    let X : Name P → Name P → P → Prop := fun y x => forces φ (cons y (cons x (cons a e)))
    let f : a.Idx × P → Name P := fun i => @Classical.epsilon _ ⟨a⟩ fun y => X y (a.el i.1) i.2
    refine dense_of fun r hr => ⟨.range f, fun x s hs hx => ?_⟩
    have env : ∀ (b x y : Name P), (fun n => cons y (cons x (cons b (cons a e))) (cons 0 (cons 1 fun n => n + 3) n))
        = cons y (cons x (cons a e)) := by intro b x y; funext n; rcases n with _ | _ | n <;> rfl
    have env' : ∀ (x y z : Name P), (fun n => cons z (cons y (cons x (cons a e))) (cons 0 (fun n => n + 2) n))
        = cons z (cons x (cons a e)) := by intro x y z; funext n; rcases n with _ | _ | n <;> rfl
    simp only [env]
    simp only [env'] at h
    refine Dense.bind hx fun t ht ⟨i, hi, ei⟩ => ?_
    refine Dense.imp (h x t (trans ht (trans hs hr)) (memF_mono ht hx)) fun u hu ⟨y, hy⟩ => ?_
    have h1 : X y x u := (hy y u (refl u)).2 (eqF_refl _ _)
    have h2 : X y (a.el i) u := forces_congr φ (fun n => by
      rcases n with _ | _ | n
      · exact eqF_refl _ _
      · exact eqF_mono hu ei
      · exact eqF_refl _ _) h1
    have h3 : X (f (i, u)) (a.el i) u := Classical.epsilon_spec (p := fun y => X y (a.el i) u) ⟨y, h2⟩
    refine ⟨f (i, u), mem_range f _ _, forces_congr φ (fun n => by
      rcases n with _ | _ | n
      · exact eqF_refl _ _
      · exact eqF_symm _ (eqF_mono hu ei)
      · exact eqF_refl _ _) h3⟩
  | choice =>
    simp only [forces_all, forces_imp, forces_ex, forces_iff, forces_allIn, forces_and, forces_neg, forces_mem, forces_eq, cons_zero, cons_succ]
    intro a q _ ⟨h, k⟩
    let D := Σ i : a.Idx, (a.el i).Idx
    let v : D → Name P := fun d => (a.el d.1).el d.2
    obtain ⟨le, anti, least⟩ := WellOrder.exists_wellorder D
    -- d is the first index of an element of x
    let First : D → Name P → P → Prop := fun d x r => memF (v d) x r ∧ ∀ d' s, s ≼ r → memF (v d') x s → le d d'
    have mF : ∀ {d x r s}, s ≼ r → First d x r → First d x s :=
      fun hs h => ⟨memF_mono hs h.1, fun d' t ht => h.2 d' t (trans ht hs)⟩
    have cF : ∀ {d x y r}, eqF x y r → First d x r → First d y r :=
      fun e h => ⟨memF_congr_right e h.1, fun d' s hs m => h.2 d' s hs (memF_congr_right (eqF_symm _ (eqF_mono hs e)) m)⟩
    let c : Name P := .mk D v fun d => ⟨fun r => ∃ x, memF x a r ∧ First d x r,
      fun hr ⟨x, hx, hf⟩ => ⟨x, memF_mono hr hx, mF hr hf⟩⟩
    refine dense_of fun r hr => ⟨c, fun x s hs hx => ?_⟩
    have hsq := trans hs hr
    intro t ht
    -- the least index that some extension of t puts into x
    obtain ⟨t', ht', z, hz⟩ := h x s hsq hx t ht
    obtain ⟨t1, ht1, i, _, ei⟩ := hx t' (trans ht' ht)
    obtain ⟨t2, ht2, j, _, ej⟩ := memF_congr_right ei (memF_mono ht1 hz) t1 (refl t1)
    have hz2 : memF (v ⟨i, j⟩) x t2 := memF_congr_left ej (memF_mono (trans ht2 ht1) hz)
    obtain ⟨d, ⟨u, hu, hd⟩, hmin⟩ := least (fun d => ∃ u, u ≼ t ∧ memF (v d) x u)
      ⟨⟨i, j⟩, t2, trans ht2 (trans ht1 ht'), hz2⟩
    have hf : First d x u := ⟨hd, fun d' s hs m => hmin d' ⟨s, trans hs hu, m⟩⟩
    have hxu : memF x a u := memF_mono (trans hu ht) hx
    refine ⟨u, hu, v d, fun y u1 hu1 => ⟨fun ⟨hy, hc⟩ => ?_, fun ey => ?_⟩⟩
    · refine (eqF_regular _ _).bind hc fun u2 hu2 ⟨d', ⟨x', hx', hf'⟩, e'⟩ => ?_
      have hu2' := trans hu2 hu1
      -- x and x' have the element y in common, so they are equal
      have exx : eqF x x' u2 := by
        refine (eqF_regular _ _).dense fun u3 hu3 => ?_
        refine Classical.byContradiction fun n => ?_
        refine k x u3 (trans hu3 (trans hu2' (trans hu (trans ht hsq)))) (memF_mono (trans hu3 hu2') hxu)
          x' u3 (refl u3) (memF_mono hu3 hx') u3 (refl u3) (fun w hw ew => n ⟨w, hw, ew⟩) u3 (refl u3) ?_
        exact dense_of fun w hw => ⟨y, memF_mono (trans hw (trans hu3 hu2)) hy,
          memF_congr_left (eqF_symm _ (eqF_mono (trans hw hu3) e')) (memF_mono (trans hw hu3) hf'.1)⟩
      have g := cF (eqF_symm _ exx) hf'
      have : d' = d := anti _ _ (g.2 d u2 (refl u2) (mF hu2' hf).1) ((mF hu2' hf).2 d' u2 (refl u2) g.1)
      exact this ▸ e'
    · have hm := memF_congr_left (eqF_symm _ ey) (memF_mono hu1 hd)
      refine ⟨hm, dense_of fun u2 hu2 => ⟨d, ⟨x, memF_mono (trans hu2 hu1) hxu, mF (trans hu2 hu1) hf⟩, eqF_mono hu2 ey⟩⟩

end ContinuumHypothesis
