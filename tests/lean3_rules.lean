/- tests/lean3_rules.lean: what Lean 3 accepts of the rules compared in docs/reference/rules/lean_rules.tex, section
   Comparison. No test suite runs it, because Lean is not a part of the project.
   Run: lean tests/lean3_rules.lean      with Lean 3 (community version). An example without an error is accepted. -/
universes u v
example (p : Prop) (a b : p) : a = b := rfl                       -- control: accepted
example (a b : ℕ) : a = b := rfl                                  -- control: refused
example (p : ℕ × ℕ) : p = (p.1, p.2) := rfl                       -- refused
example (a b : unit) : a = b := rfl                               -- refused
example (a b : Prop) (h : a ∧ b) (f : a → b → ℕ) : @and.rec a b ℕ f h = f h.1 h.2 := rfl      -- refused
example (a : ℕ) (h : a = a) (x : ℕ) : @eq.rec ℕ a (λ _, ℕ) x a h = x := rfl                  -- accepted
example (A : Sort (max u v)) : Sort (max v u) := A                -- accepted
example (A : Sort (imax u (imax u v))) : Sort (imax u v) := A     -- refused
example (p : Prop) (R : p → p → Prop) : Prop := quot R            -- accepted: a quotient of a proposition is one
inductive indexed : ℕ → Prop | mk (n : ℕ) (h : n = n) : indexed n
inductive tree | node : list tree → tree
#check @acc.rec        -- into every universe
#check @indexed.rec    -- into every universe
#check @tree.rec       -- made by the program, not a recursor of the pedestal
