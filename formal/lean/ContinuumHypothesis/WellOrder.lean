/- formal/lean/ContinuumHypothesis/WellOrder.lean
Zermelo's theorem: on every type there is an antisymmetric relation for which every nonempty set has a least element. -/

namespace ContinuumHypothesis.WellOrder

variable {D : Type} (c : (D → Prop) → D)

def next (X : D → Prop) : D → Prop := fun x => X x ∨ x = c (fun y => ¬ X y)

/-- the least family of sets that is closed under `next` and unions -/
inductive Tower : (D → Prop) → Prop
  | next {X} : Tower X → Tower (next c X)
  | union (F : (D → Prop) → Prop) : (∀ X, F X → Tower X) → Tower (fun x => ∃ X, F X ∧ X x)

def Sub (X Y : D → Prop) : Prop := ∀ x, X x → Y x

theorem Sub.antisymm {X Y : D → Prop} (h : Sub X Y) (k : Sub Y X) : X = Y :=
  funext fun x => propext ⟨h x, k x⟩

/-- what lies properly below X is at least one step below -/
def Good (X : D → Prop) : Prop := ∀ Y, Tower c Y → Sub Y X → ¬ Sub X Y → Sub (next c Y) X

theorem Good.compare {X : D → Prop} (g : Good c X) {Y : D → Prop} (t : Tower c Y) : Sub Y X ∨ Sub (next c X) Y := by
  induction t with
  | @next Y t ih =>
    rcases ih with h | h
    · by_cases k : Sub X Y
      · exact .inr (by rw [h.antisymm k]; exact fun _ hx => hx)
      · exact .inl (g Y t h k)
    · exact .inr fun x hx => .inl (h x hx)
  | union F _ ih =>
    by_cases k : ∃ Y, F Y ∧ Sub (WellOrder.next c X) Y
    · obtain ⟨Y, hY, h⟩ := k
      exact .inr fun x hx => ⟨Y, hY, h x hx⟩
    · exact .inl fun x ⟨Y, hY, hx⟩ => ((ih Y hY).resolve_right fun h => k ⟨Y, hY, h⟩) x hx

theorem Tower.good {X : D → Prop} (t : Tower c X) : Good c X := by
  induction t with
  | @next X _ ih =>
    intro Y tY h k
    rcases ih.compare c tY with l | l
    · by_cases m : Sub X Y
      · rw [l.antisymm m]; exact fun _ hx => hx
      · exact fun x hx => .inl (ih Y tY l m x hx)
    · exact (k l).elim
  | union F hF ih =>
    intro Y tY h k
    have : ∃ X, F X ∧ ¬ Sub (WellOrder.next c X) Y := Classical.byContradiction fun n => k fun x ⟨X, hX, hx⟩ =>
      (Classical.byContradiction fun m => n ⟨X, hX, m⟩ : Sub (WellOrder.next c X) Y) x (.inl hx)
    obtain ⟨X, hX, hn⟩ := this
    have l := ((ih X hX).compare c tY).resolve_right hn
    by_cases m : Sub X Y
    · have e := l.antisymm m
      subst e
      have : ∃ Z, F Z ∧ ¬ Sub Z Y := Classical.byContradiction fun n => k fun x ⟨Z, hZ, hx⟩ =>
        (Classical.byContradiction fun m => n ⟨Z, hZ, m⟩ : Sub Z Y) x hx
      obtain ⟨Z, hZ, hn'⟩ := this
      have := ((ih Y hX).compare c (hF Z hZ)).resolve_left hn'
      exact fun x hx => ⟨Z, hZ, this x hx⟩
    · exact fun x hx => ⟨X, hX, ih X hX Y tY l m x hx⟩

theorem exists_wellorder (D : Type) : ∃ le : D → D → Prop,
    (∀ x y, le x y → le y x → x = y) ∧ ∀ S : D → Prop, (∃ x, S x) → ∃ m, S m ∧ ∀ y, S y → le m y := by
  by_cases ne : Nonempty D
  · let c : (D → Prop) → D := fun X => @Classical.epsilon D ne X
    have hc : ∀ X : D → Prop, (∃ x, X x) → X (c X) := fun X h => Classical.epsilon_spec_aux ne X h
    let le : D → D → Prop := fun x y => ∀ X, Tower c X → X y → X x
    have key : ∀ S : D → Prop, (∃ x, S x) → ∃ m, S m ∧ (∀ y, S y → le m y) ∧
        ∃ U, Tower c U ∧ U m ∧ ∀ y, S y → U y → y = m := by
      intro S ⟨s, hs⟩
      let U : D → Prop := fun x => ∃ X, (Tower c X ∧ ∀ y, X y → ¬ S y) ∧ X x
      have tU : Tower c U := .union _ fun X h => h.1
      have dU : ∀ y, U y → ¬ S y := fun y ⟨X, h, hy⟩ => h.2 y hy
      have hm : S (c fun y => ¬ U y) := by
        refine Classical.byContradiction fun n => ?_
        have : U (c fun y => ¬ U y) := by
          refine ⟨next c U, ⟨tU.next, fun y hy => ?_⟩, .inr rfl⟩
          rcases hy with hy | hy
          · exact dU y hy
          · exact hy ▸ n
        exact hc (fun y => ¬ U y) ⟨s, fun h => dU s h hs⟩ this
      refine ⟨_, hm, fun y hy X tX hX => ?_, next c U, tU.next, .inr rfl, fun y hy h => ?_⟩
      · rcases (tU.good c).compare c tX with h | h
        · exact (dU y (h y hX) hy).elim
        · exact h _ (.inr rfl)
      · exact h.resolve_left fun h => dU y h hy
    refine ⟨le, fun x y h k => ?_, fun S hS => ?_⟩
    · obtain ⟨m, hm, _, U, tU, hU, u⟩ := key (fun z => z = x ∨ z = y) ⟨x, .inl rfl⟩
      rcases hm with rfl | rfl
      · exact (u y (.inr rfl) (k U tU hU)).symm
      · exact u x (.inl rfl) (h U tU hU)
    · obtain ⟨m, hm, l, _⟩ := key S hS
      exact ⟨m, hm, l⟩
  · exact ⟨fun _ _ => True, fun x => (ne ⟨x⟩).elim, fun _ ⟨x, _⟩ => (ne ⟨x⟩).elim⟩

end ContinuumHypothesis.WellOrder
