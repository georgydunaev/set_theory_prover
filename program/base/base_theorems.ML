(* program/base/base_theorems.ML: the theorem on which the proof searches and the reader of BASE are built, and the labels
   "discouraged" of the theorems in theories/*.base. Load after base_deduction.ML and shared/libs/discouraged_usage.ML.
   Untrusted: the theorem comes from the axioms and rules of BasePedestal.
   Design and axiom choices: base_pedestal.ML.dev.md. *)

structure BaseTheorems =
struct
  local
    open BaseLanguage BaseDeduction
    structure K = BasePedestal
  in
    (* |- all x. x in {y | F(y)} <-> isSet x and F(x):  the two axioms of comprehension in one *)
    val comprehension : K.thm =
      let
        val (x, t) = (v "x", class "y" (mF (v "y")))
        val (is_in, has) = (assume (mem x t), assume (conj (set x) (mF x)))
        val elim = conjI (exI "y" (mem x (v "y")) t is_in) (impE (allE x (axiom "comprehension_elim")) is_in)
        val intro = impE (impE (allE x (axiom "comprehension_intro")) (conjE1 has)) (conjE2 has)
      in theorem (allI "x" (conjI (impI (mem x t) elim) (impI (conj (set x) (mF x)) intro))) end
  end
  (* the theorems of BASE whose use in new proofs is discouraged (decision systems/discouraged-usage); tests/base_labels.ML *)
  val discouraged : (string * DiscouragedUsage.Advice) list =
    [("russell_class_is_proper", { reason = DiscouragedUsage.Demonstration, use = [], allowed = [] })]
end;
