/- formal/lean/ContinuumHypothesis/Words.lean
The forcing order: countable well-ordered sets of letters, ordered by end-extension. A letter is a pair (t, x) of
reals; x is its value, and t makes it possible to use the same value again. -/
import ContinuumHypothesis.Injections

namespace ContinuumHypothesis

abbrev Letter : Type := Real × Real

/-- A countable well-ordered set of letters; `le x x` says that x is in it. -/
structure Word where
  le : Letter → Letter → Prop
  dom : ∀ {x y}, le x y → le x x ∧ le y y
  anti : ∀ {x y}, le x y → le y x → x = y
  trans : ∀ {x y z}, le x y → le y z → le x z
  least : ∀ S : Letter → Prop, (∃ x, S x ∧ le x x) → ∃ m, S m ∧ le m m ∧ ∀ y, S y → le y y → le m y
  count : ∃ c : Letter → Nat, ∀ x y, le x x → le y y → c x = c y → x = y

namespace Word

theorem ext {v w : Word} (h : ∀ x y, v.le x y ↔ w.le x y) : v = w := by
  have : v.le = w.le := funext fun x => funext fun y => propext (h x y)
  cases v; cases w; cases this; rfl

theorem total (w : Word) {x y : Letter} (hx : w.le x x) (hy : w.le y y) : w.le x y ∨ w.le y x := by
  obtain ⟨m, hm, _, l⟩ := w.least (fun z => z = x ∨ z = y) ⟨x, .inl rfl, hx⟩
  rcases hm with rfl | rfl
  · exact .inl (l y (.inr rfl) hy)
  · exact .inr (l x (.inl rfl) hx)

/-- q extends p at the end: below the letters of p nothing is new -/
instance : Forcing Word where
  ext q p := ∀ x y, p.le y y → (q.le x y ↔ p.le x y)
  refl _ _ _ _ := Iff.rfl
  trans h k x y hy := (h x y ((k y y hy).2 hy)).trans (k x y hy)

theorem keep {p q : Word} (h : q ≼ p) {x : Letter} (hx : p.le x x) : q.le x x := (h x x hx).2 hx

/-- the part of w below the letter l -/
def cut (w : Word) (l : Letter) : Word where
  le x y := w.le x y ∧ w.le y l ∧ y ≠ l
  dom {x y} h := ⟨⟨(w.dom h.1).1, w.trans h.1 h.2.1, fun e => h.2.2 (w.anti h.2.1 (e ▸ h.1))⟩, (w.dom h.1).2, h.2⟩
  anti h k := w.anti h.1 k.1
  trans h k := ⟨w.trans h.1 k.1, k.2⟩
  least S hS := by
    obtain ⟨x, hx, h⟩ := hS
    obtain ⟨m, ⟨h1, h2⟩, h3, h4⟩ := w.least (fun z => S z ∧ w.le z l ∧ z ≠ l) ⟨x, ⟨hx, h.2⟩, h.1⟩
    exact ⟨m, h1, ⟨h3, h2⟩, fun y hy hy' => ⟨h4 y ⟨hy, hy'.2⟩ hy'.1, hy'.2⟩⟩
  count := by
    obtain ⟨c, hc⟩ := w.count
    exact ⟨c, fun x y hx hy => hc x y hx.1 hy.1⟩

theorem ext_cut (w : Word) (l : Letter) : w ≼ w.cut l := fun _ _ hy => ⟨fun h => ⟨h, hy.2⟩, fun h => h.1⟩

theorem cut_ext {p q : Word} (h : q ≼ p) {l : Letter} (hl : p.le l l) : q.cut l = p.cut l :=
  ext fun x y => by
    constructor
    · intro k
      have := (h y l hl).1 k.2.1
      exact ⟨(h x y (p.dom this).1).1 k.1, this, k.2.2⟩
    · intro k
      exact ⟨(h x y (p.dom k.1).2).2 k.1, (h y l hl).2 k.2.1, k.2.2⟩

theorem cut_cut (w : Word) {l m : Letter} (h : w.le l m) (ne : l ≠ m) : (w.cut m).cut l = w.cut l :=
  (cut_ext (w.ext_cut m) ⟨(w.dom h).1, h, ne⟩).symm

/-- w with the new letter l at the end -/
def snoc (w : Word) (l : Letter) (new : ¬ w.le l l) : Word where
  le x y := w.le x y ∨ (y = l ∧ (w.le x x ∨ x = l))
  dom {x y} h := by
    rcases h with h | ⟨rfl, h⟩
    · exact ⟨.inl (w.dom h).1, .inl (w.dom h).2⟩
    · exact ⟨h.imp id fun e => ⟨e, .inr e⟩, .inr ⟨rfl, .inr rfl⟩⟩
  anti {x y} h k := by
    rcases h with h | ⟨rfl, h⟩
    · rcases k with k | ⟨rfl, _⟩
      · exact w.anti h k
      · exact (new (w.dom h).1).elim
    · rcases k with k | ⟨rfl, _⟩
      · exact (new (w.dom k).1).elim
      · rfl
  trans {x y z} h k := by
    rcases k with k | ⟨rfl, k⟩
    · rcases h with h | ⟨rfl, _⟩
      · exact .inl (w.trans h k)
      · exact (new (w.dom k).1).elim
    · refine .inr ⟨rfl, ?_⟩
      rcases h with h | ⟨_, h⟩
      · exact .inl (w.dom h).1
      · exact h
  least S hS := by
    by_cases k : ∃ x, S x ∧ w.le x x
    · obtain ⟨m, h1, h2, h3⟩ := w.least S k
      refine ⟨m, h1, .inl h2, fun y hy hy' => ?_⟩
      rcases hy' with hy' | ⟨rfl, _⟩
      · exact .inl (h3 y hy hy')
      · exact .inr ⟨rfl, .inl h2⟩
    · have only : ∀ x, S x → (w.le x x ∨ (x = l ∧ (w.le x x ∨ x = l))) → x = l := fun x hx h =>
        h.elim (fun h => (k ⟨x, hx, h⟩).elim) And.left
      obtain ⟨x, hx, h⟩ := hS
      have e := only x hx h
      exact ⟨x, hx, h, fun y hy hy' => .inr ⟨only y hy hy', .inr e⟩⟩
  count := by
    obtain ⟨c, hc⟩ := w.count
    have mem : ∀ x, (w.le x x ∨ (x = l ∧ (w.le x x ∨ x = l))) → x ≠ l → w.le x x := fun _ h n => h.elim id fun h => (n h.1).elim
    classical
    refine ⟨fun x => if x = l then 0 else c x + 1, fun x y hx hy h => ?_⟩
    by_cases ex : x = l <;> by_cases ey : y = l
    · rw [ex, ey]
    · simp [ex, ey] at h
    · simp [ex, ey] at h
    · simp only [ex, ey, ite_false] at h
      exact hc x y (mem x hx ex) (mem y hy ey) (Nat.succ.inj h)

theorem snoc_ext (w : Word) (l : Letter) (new : ¬ w.le l l) : w.snoc l new ≼ w := fun _ _ hy =>
  ⟨fun h => h.elim id fun h => (new (h.1 ▸ hy)).elim, .inl⟩

theorem snoc_mem (w : Word) (l : Letter) (new : ¬ w.le l l) : (w.snoc l new).le l l := .inr ⟨rfl, .inr rfl⟩

theorem snoc_cut (w : Word) (l : Letter) (new : ¬ w.le l l) : (w.snoc l new).cut l = w := ext fun x y => by
  constructor
  · rintro ⟨h | h, _, n⟩
    · exact h
    · exact (n h.1).elim
  · intro h
    have hy := (w.dom h).2
    exact ⟨.inl h, .inr ⟨rfl, .inl hy⟩, fun e => new (e ▸ hy)⟩

/-- Cantor: for every value x there is a letter with this value that is not in w. -/
theorem exists_new (w : Word) (x : Real) : ∃ t, ¬ w.le (t, x) (t, x) := by
  refine Classical.byContradiction fun n => ?_
  have all : ∀ t, w.le (t, x) (t, x) := fun t => Classical.byContradiction fun h => n ⟨t, h⟩
  obtain ⟨c, hc⟩ := w.count
  let d : Real := fun k => ∃ t, c (t, x) = k ∧ ¬ t k
  have : ¬ d (c (d, x)) := fun h => by
    obtain ⟨t, ht, k⟩ := h
    have e : t = d := congrArg Prod.fst (hc _ _ (all t) (all d) ht)
    exact k (e.symm ▸ ⟨t, ht, k⟩)
  exact this ⟨d, rfl, this⟩

def empty : Word where
  le _ _ := False
  dom h := h.elim
  anti h := h.elim
  trans h := h.elim
  least _ h := by obtain ⟨_, _, h⟩ := h; exact h.elim
  count := ⟨fun _ => 0, fun _ _ h => h.elim⟩

theorem square_inj {a b c d : Nat} (h : (a + b) * (a + b) + a = (c + d) * (c + d) + c) : a = c ∧ b = d := by
  have lt : ∀ {a b c d : Nat}, a + b < c + d → (a + b) * (a + b) + a < (c + d) * (c + d) + c := by
    intro a b c d h
    have h1 : (a + b + 1) * (a + b + 1) ≤ (c + d) * (c + d) := Nat.mul_le_mul h h
    have h2 : (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + (a + b) + (a + b) + 1 := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    omega
  have e : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with l | l | l
    · have := lt l; omega
    · exact l
    · have := lt l; omega
  rw [e] at h
  omega

theorem closed : Closed Word := by
  intro s hs
  have down : ∀ m n, m ≤ n → s n ≼ s m := fun m n h => by
    induction h with
    | refl => exact Forcing.refl _
    | step _ ih => exact Forcing.trans (hs _) ih
  -- a relation of the union is already decided where its right side is
  have loc : ∀ {x y n}, (∃ k, (s k).le x y) → (s n).le y y → (s n).le x y := by
    intro x y n ⟨k, hk⟩ hy
    rcases Nat.le_total n k with h | h
    · exact (down n k h x y hy).1 hk
    · exact (down k n h x y ((s k).dom hk).2).2 hk
  let u : Word := {
    le := fun x y => ∃ k, (s k).le x y
    dom := fun ⟨k, h⟩ => ⟨⟨k, ((s k).dom h).1⟩, k, ((s k).dom h).2⟩
    anti := fun {x y} h ⟨k, hk⟩ => (s k).anti (loc h ((s k).dom hk).1) hk
    trans := fun {x y z} h ⟨k, hk⟩ => ⟨k, (s k).trans (loc h ((s k).dom hk).1) hk⟩
    least := fun S ⟨x, hx, n, hn⟩ => by
      obtain ⟨m, h1, h2, h3⟩ := (s n).least S ⟨x, hx, hn⟩
      refine ⟨m, h1, ⟨n, h2⟩, fun y hy ⟨k, hk⟩ => ?_⟩
      rcases Nat.le_total k n with h | h
      · exact ⟨n, h3 y hy (keep (down k n h) hk)⟩
      · by_cases hyn : (s n).le y y
        · exact ⟨n, h3 y hy hyn⟩
        · refine ⟨k, ((s k).total (keep (down n k h) h2) hk).resolve_right fun l => hyn ?_⟩
          exact ((s n).dom ((down n k h y m h2).1 l)).1
    count := by
      let c : Nat → Letter → Nat := fun n => Classical.choose (s n).count
      have hc := fun n => Classical.choose_spec (s n).count
      let r : Letter → Nat := fun x => Classical.epsilon fun n => (s n).le x x
      have hr : ∀ x, (∃ n, (s n).le x x) → (s (r x)).le x x := fun x h => Classical.epsilon_spec h
      refine ⟨fun x => (r x + c (r x) x) * (r x + c (r x) x) + r x, fun x y hx hy h => ?_⟩
      obtain ⟨h1, h2⟩ := square_inj h
      have hy' := hr y hy
      rw [← h1] at h2 hy'
      exact hc _ x y (hr x hx) hy' h2 }
  exact ⟨u, fun n x y hy => ⟨fun h => loc h hy, fun h => ⟨n, h⟩⟩⟩

end Word

end ContinuumHypothesis
