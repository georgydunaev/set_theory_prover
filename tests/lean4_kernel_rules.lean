/- tests/lean4_kernel_rules.lean: what the kernel of Lean 4 accepts of the rules compared in
   docs/reference/rules/lean_rules.tex, section Comparison. No test suite runs it, because Lean is not a part of the project.
   Run: lean tests/lean4_kernel_rules.lean      with each version of Lean 4 that is to be compared.
   `#equal "text" binders ⊢ a ≡ b` gives the kernel the theorem a = b with the proof Eq.refl a, without the elaborator's
   own test of equality, and prints YES or no. The first two lines are controls: YES, no. -/
import Lean
open Lean Meta Elab Command
set_option linter.unusedVariables false
elab "#equal " n:str bs:bracketedBinder* " ⊢ " a:term " ≡ " b:term : command => liftTermElabM do
  let (ty, v) ← Term.elabBinders bs fun xs => do
    let x ← Term.elabTerm a none; Term.synthesizeSyntheticMVarsNoPostponing
    let y ← Term.elabTermEnsuringType b (some (← inferType x)); Term.synthesizeSyntheticMVarsNoPostponing
    return (← mkForallFVars xs (← mkEq x y), ← mkLambdaFVars xs (← mkEqRefl x))
  let ty ← instantiateMVars ty; let v ← instantiateMVars v
  if ty.hasMVar || v.hasMVar then throwError "metavariables left in {n.getString}"
  let ds := (collectLevelParams {} ty).params.toList
  match (← getEnv).addDeclCore 0 1000 (.thmDecl { name := `zz, levelParams := ds, type := ty, value := v }) none with
  | .ok _ => logInfo m!"YES {n.getString}"
  | .error e => logInfo m!"no  {n.getString}   [{((← (e.toMessageData {}).toString).take 45).toString}]"
#equal "control: two proofs" (p : Prop) (a b : p) ⊢ a ≡ b
#equal "control: two numbers" (a b : Nat) ⊢ a ≡ b
#equal "a pair is made of its projections" (p : Nat × Nat) ⊢ p ≡ (p.1, p.2)
#equal "two elements of Unit" (a b : Unit) ⊢ a ≡ b
#equal "two functions into Unit" (f g : Nat → Unit) ⊢ f ≡ g
#equal "And.rec on a variable" (a b : Prop) (h : a ∧ b) (f : a → b → Nat) ⊢ (And.rec (motive := fun _ => Nat) f h) ≡ (f h.1 h.2)
#equal "Eq.rec on a variable" (a : Nat) (h : a = a) (x : Nat) ⊢ (Eq.rec (motive := fun _ _ => Nat) x h) ≡ x
#equal "a product computed" ⊢ (123456789 * 987654321 : Nat) ≡ 121932631112635269
#equal "a string literal" ⊢ "ab" ≡ (String.ofList ['a', 'b'])

set_option inductive.autoPromoteIndices false in      -- else the index becomes a parameter
/-- The proposition whose argument occurs in its index. -/
inductive Indexed : Nat → Prop | mk (n : Nat) (h : n = n) : Indexed n
/-- A type nested in lists. -/
inductive Tree | node : List Tree → Tree

/-- Into which universes the recursor eliminates. -/
def eliminates (type : Name) : CoreM Unit := do
  let r ← getConstInfoRec (type ++ `rec)
  let t ← getConstInfo type
  logInfo m!"{type} is eliminated into {if r.levelParams.length > t.levelParams.length then "every universe" else "Prop"}"
#eval eliminates ``False
#eval eliminates ``And
#eval eliminates ``Eq
#eval eliminates ``Acc
#eval eliminates ``Indexed
#eval eliminates ``Exists
#check @Quot
#eval show CoreM Unit from do logInfo m!"motives of the recursor of a nested type: {(← getConstInfoRec ``Tree.rec).numMotives}"

/-- Are two levels equal for the kernel? -/
def level (text : String) (a b : Level) : CoreM Unit := do
  let t := mkApp3 (mkConst ``Eq [.succ (.succ a)]) (.sort (.succ a)) (.sort a) (.sort b)
  let v := mkApp2 (mkConst ``Eq.refl [.succ (.succ a)]) (.sort (.succ a)) (.sort a)
  let r := (← getEnv).addDeclCore 0 1000 (.thmDecl { name := `zz, levelParams := [`u, `v], type := t, value := v }) none
  logInfo m!"{if r matches .ok _ then "YES" else "no "} {text}"
#eval level "max u v = max v u" (.max (.param `u) (.param `v)) (.max (.param `v) (.param `u))
#eval level "imax u (imax u v) = imax u v" (.imax (.param `u) (.imax (.param `u) (.param `v))) (.imax (.param `u) (.param `v))
