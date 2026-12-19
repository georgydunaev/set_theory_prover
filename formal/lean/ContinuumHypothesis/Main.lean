/- formal/lean/ContinuumHypothesis/Main.lean
The continuum hypothesis is forced by the order of words, so ZFC + CH is consistent.

The idea. Let S be a set of reals that is not countable in the extension. A letter l of the generic word is a *hit* for
s ∈ S if the word before l forces s ∈ S and contains the value s, and no shorter part of it does. So s determines l. Since S is
not countable, every real x is the value of a hit. The map from x to the s of its first hit is an injection. -/
import ContinuumHypothesis.Words

namespace ContinuumHypothesis

open Forcing Word

/-- x is the value of a letter of w -/
def Value (w : Word) (x : Real) : Prop := ∃ t, w.le (t, x) (t, x)

theorem Value.mono {p q : Word} (h : q ≼ p) {x : Real} : Value p x → Value q x := fun ⟨t, k⟩ => ⟨t, keep h k⟩

section
variable (S : Name Word)

def Known (w : Word) (s : Real) : Prop := memF (chk s) S w ∧ Value w s
/-- s is known at w and at no proper part of w -/
def First (w : Word) (s : Real) : Prop := Known S w s ∧ ∀ l, w.le l l → ¬ Known S (w.cut l) s
def IsHit (w : Word) (l : Letter) : Prop := w.le l l ∧ ∃ s, First S (w.cut l) s
noncomputable def target (w : Word) (l : Letter) : Real := Classical.epsilon (First S (w.cut l))
/-- s is the real of the first hit with the value x -/
def Sends (x s : Real) (w : Word) : Prop :=
  ∃ l, l.2 = x ∧ IsHit S w l ∧ (∀ m, m.2 = x → IsHit S w m → w.le l m) ∧ s = target S w l

variable {S}

theorem Known.mono {p q : Word} (h : q ≼ p) {s : Real} (k : Known S p s) : Known S q s := ⟨memF_mono h k.1, k.2.mono h⟩

theorem IsHit.target {w : Word} {l : Letter} (h : IsHit S w l) : First S (w.cut l) (target S w l) :=
  Classical.epsilon_spec h.2

theorem isHit_ext {p q : Word} (h : q ≼ p) {l : Letter} (hl : p.le l l) : IsHit S q l ↔ IsHit S p l := by
  unfold IsHit
  rw [cut_ext h hl]
  exact and_congr_left fun _ => ⟨fun _ => hl, fun _ => keep h hl⟩

theorem Sends.mono {p q : Word} (h : q ≼ p) {x s : Real} (k : Sends S x s p) : Sends S x s q := by
  obtain ⟨l, hx, hl, min, hs⟩ := k
  refine ⟨l, hx, (isHit_ext h hl.1).2 hl, fun m hm hit => ?_, by rw [hs, target, target, cut_ext h hl.1]⟩
  refine ((q.total (keep h hl.1) hit.1)).elim id fun k => ?_
  have k' := (h m l hl.1).1 k
  have := min m hm ((isHit_ext h (p.dom k').1).1 hit)
  exact (h l m (p.dom k').1).2 this

theorem Sends.func {w : Word} {x s s' : Real} (h : Sends S x s w) (k : Sends S x s' w) : s = s' := by
  obtain ⟨l, hx, hl, min, rfl⟩ := h
  obtain ⟨l', hx', hl', min', rfl⟩ := k
  rw [w.anti (min l' hx' hl') (min' l hx hl)]

/-- two letters that are hits for the same real are equal -/
theorem first_unique {w : Word} {l m : Letter} {s : Real} (hl : w.le l l) (hm : w.le m m)
    (h : First S (w.cut l) s) (k : First S (w.cut m) s) : l = m := by
  have main : ∀ {l m : Letter}, w.le l m → First S (w.cut l) s → First S (w.cut m) s → l = m := by
    intro l m lm h k
    refine Classical.byContradiction fun ne => k.2 l ⟨(w.dom lm).1, lm, ne⟩ ?_
    rw [cut_cut w lm ne]
    exact h.1
  rcases w.total hl hm with lm | ml
  · exact main lm h k
  · exact (main ml k h).symm

theorem Sends.inj {w : Word} {x y s : Real} (h : Sends S x s w) (k : Sends S y s w) : x = y := by
  obtain ⟨l, rfl, hl, _, e⟩ := h
  obtain ⟨m, rfl, hm, _, e'⟩ := k
  have h1 := hl.target
  have h2 := hm.target
  rw [← e] at h1
  rw [← e'] at h2
  rw [first_unique hl.1 hm.1 h1 h2]

theorem Sends.mem {w : Word} {x s : Real} (h : Sends S x s w) : memF (chk s) S w := by
  obtain ⟨l, _, hl, _, rfl⟩ := h
  exact memF_mono (ext_cut w l) hl.target.1.1

/-- If some s that is no value of p can be put into S, then every real is sent somewhere. -/
theorem exists_sends {p q : Word} {s : Real} (hq : q ≼ p) (hs : memF (chk s) S q) (new : ¬ Value p s) (x : Real) :
    ∃ r, r ≼ p ∧ ∃ s', Sends S x s' r := by
  -- a word with a hit of value x has a first one
  have first : ∀ r : Word, (∃ l, l.2 = x ∧ IsHit S r l) → ∃ s', Sends S x s' r := by
    intro r ⟨l, hl, hit⟩
    obtain ⟨m, ⟨h1, h2⟩, _, h3⟩ := r.least (fun l => l.2 = x ∧ IsHit S r l) ⟨l, ⟨hl, hit⟩, hit.1⟩
    exact ⟨_, m, h1, h2, fun k hk hk' => h3 k ⟨hk, hk'⟩ hk'.1, rfl⟩
  -- a word below p at which s is known for the first time
  have : ∃ w : Word, w ≼ p ∧ First S w s := by
    obtain ⟨t, ht⟩ := q.exists_new s
    let q' := q.snoc (t, s) ht
    have hq' : q' ≼ q := snoc_ext _ _ _
    have known : Known S q' s := ⟨memF_mono hq' hs, t, snoc_mem _ _ _⟩
    by_cases k : ∃ l, Known S (q'.cut l) s ∧ q'.le l l
    · obtain ⟨l, h1, h2, h3⟩ := q'.least (fun l => Known S (q'.cut l) s) k
      refine ⟨q'.cut l, ?_, h1, fun m hm hm' => ?_⟩
      · have hp := trans hq' hq
        have nl : ¬ p.le l l := fun hl => new (Value.mono (ext_cut p l) (cut_ext hp hl ▸ h1.2))
        intro a b hb
        have hb' := keep hp hb
        have bl : q'.le b l := (q'.total hb' h2).resolve_right fun k => nl (p.dom ((hp l b hb).1 k)).1
        exact ⟨fun h => (hp a b hb).1 h.1, fun h => ⟨(hp a b hb).2 h, bl, fun e => nl (e ▸ hb)⟩⟩
      · rw [cut_cut q' hm.2.1 hm.2.2] at hm'
        exact hm.2.2 (q'.anti hm.2.1 (h3 m hm' hm.1))
    · exact ⟨q', trans hq' hq, known, fun l hl h => k ⟨l, h, hl⟩⟩
  obtain ⟨w, hw, hf⟩ := this
  obtain ⟨t, ht⟩ := w.exists_new x
  refine ⟨w.snoc (t, x) ht, trans (snoc_ext _ _ _) hw, first _ ⟨(t, x), rfl, snoc_mem _ _ _, s, ?_⟩⟩
  rw [snoc_cut]
  exact hf

end

theorem forces_isPower {e : Nat → Name Word} {a x : Nat} {p : Word} : forces (.isPower a x) e p ↔
    ∀ y q, q ≼ p → (memF y (e a) q ↔ ∀ z r, r ≼ q → memF z y r → memF z (e x) r) := by
  simp only [Fm.isPower, Fm.sub, forces_all, forces_iff, forces_mem, forces_allIn, cons_zero, cons_succ]

/-- Every word forces CH. -/
theorem CH_forced (e : Nat → Name Word) (p : Word) : forces .CH e p := by
  simp only [Fm.CH, Fm.sub, forces_all, forces_imp, forces_and, forces_or, forces_isPower, forces_injects, forces_allIn,
    forces_mem, cons_zero, cons_succ]
  intro w R q _ ⟨hw, hR⟩ S r hr hS
  have ew : eqF w omega q := forces_isOmega hw
  -- an element of R is a real of the ground
  have real : ∀ y t, t ≼ r → memF y R t → Dense t (fun u => ∃ x, eqF y (chk x) u) := fun y t ht hy =>
    exists_real Word.closed fun z u hu hz =>
      memF_congr_right (eqF_mono (trans hu (trans ht hr)) ew) ((hR y t (trans ht hr)).1 hy z u hu hz)
  intro t ht
  by_cases c : ∃ u, u ≼ t ∧ ∀ v s, v ≼ u → memF (chk s) S v → Value u s
  · -- S consists of values of u, so it is countable
    obtain ⟨u, hu, hv⟩ := c
    have hur := trans hu ht
    refine ⟨u, hu, .inl (dense_of fun u' hu' => ?_)⟩
    obtain ⟨c, hc⟩ := u.count
    let code : Real → Nat := fun s => c (Classical.epsilon fun t => u.le (t, s) (t, s), s)
    have inj : ∀ s s', Value u s → Value u s' → code s = code s' → s = s' := fun s s' h h' k =>
      congrArg Prod.snd (hc _ _ (Classical.epsilon_spec (p := fun t => u.le (t, s) (t, s)) h)
        (Classical.epsilon_spec (p := fun t => u.le (t, s') (t, s')) h') k)
    refine ⟨_, isInj_mk (I := Real) chk (fun s => num (code s)) (fun s => ⟨fun _ => Value u s, fun _ h => h⟩) ?_ ?_ ?_⟩
    · intro x v hv' hx
      have hvr := trans hv' (trans hu' hur)
      refine (real x v hvr (hS x v hvr hx)).imp fun v' hv'' ⟨s, es⟩ => ⟨s, ?_, es, ?_⟩
      · exact hv v' s (trans hv'' (trans hv' hu')) (memF_congr_left es (memF_mono hv'' hx))
      · exact memF_congr_right (eqF_symm _ (eqF_mono (trans hv'' (trans hvr hr)) ew)) (mem_range num _ _)
    · intro s s' v _ _ _ h
      rw [chk_inj h]
      exact eqF_refl _ _
    · intro s s' v _ h h' k
      rw [inj s s' h h' (num_inj k)]
      exact eqF_refl _ _
  · refine ⟨t, refl t, .inr (dense_of fun u hu => ?_)⟩
    refine ⟨_, isInj_mk (I := Real × Real) (fun i => chk i.1) (fun i => chk i.2)
      (fun i => ⟨Sends S i.1 i.2, fun h k => Sends.mono h k⟩) ?_ ?_ ?_⟩
    · intro y v hv hy
      refine (real y v (trans hv (trans hu ht)) hy).bind fun v1 hv1 ⟨x, ex⟩ => ?_
      intro v2 hv2
      have : ∃ v s, v ≼ v2 ∧ memF (chk s) S v ∧ ¬ Value v2 s := Classical.byContradiction fun n =>
        c ⟨v2, trans hv2 (trans hv1 (trans hv hu)), fun v s h1 h2 => Classical.byContradiction fun h3 => n ⟨v, s, h1, h2, h3⟩⟩
      obtain ⟨v3, s, h1, h2, h3⟩ := this
      obtain ⟨v4, h4, s', h5⟩ := exists_sends h1 h2 h3 x
      exact ⟨v4, h4, (x, s'), h5, eqF_mono (trans h4 hv2) ex, h5.mem⟩
    · intro i j v _ h k e
      rw [(chk_inj e ▸ h : Sends S j.1 i.2 v).func k]
      exact eqF_refl _ _
    · intro i j v _ h k e
      rw [h.inj (chk_inj e ▸ k : Sends S j.1 i.2 v)]
      exact eqF_refl _ _

/-- ZFC with the continuum hypothesis is consistent. -/
theorem consistent_ZFC_CH : Consistent (plus ZFC .CH) :=
  consistent_of_forced Word.empty fun _ h e p => h.elim (fun h => zfc_forced h e p) fun h => h ▸ CH_forced e p

/-- ZFC does not refute the continuum hypothesis. -/
theorem ZFC_not_proves_not_CH : ¬ Provable ZFC (.neg .CH) := fun h =>
  soundness (fun _ h e p => zfc_forced h e p) h (fun _ => omega) Word.empty Word.empty (refl _) (CH_forced _ _)

end ContinuumHypothesis
