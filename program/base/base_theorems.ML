(* program/base/base_theorems.ML: the few theorems of BASE. Load after base_deduction.ML and
   shared/libs/discouraged_usage.ML. Untrusted: every thm comes from
   the axioms and rules of BasePedestal.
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
  local
    open BaseLanguage BaseDeduction
    structure K = BasePedestal
    val (c, x) = (v "c", v "x")
    (* |- all x. x in {x | p} <-> isSet x and p:  comprehension for the formula p *)
    fun members x p = of_thm (K.inst_meta "F" [x] p comprehension)

    (* For every formula F, {y | F(y)} is the only class whose elements are the sets x with F(x). *)
    val class_term_unique =
      let
        val t = class "y" (mF (v "y"))
        val p = all "x" (iff (mem x c) (conj (set x) (mF x)))
        val (in_c, in_t) = (allE x (assume p), allE x (of_thm comprehension))
        fun via a from to = impI (mem x a) (impE (conjE2 to) (impE (conjE1 from) (assume (mem x a))))
        val same = allI "x" (conjI (via c in_c in_t) (via t in_t in_c))
      in allI "c" (impI p (impE (allE t (allE c (axiom "extensionality"))) same)) end

    val empty_is_empty =
      allI "x" (impI (mem x empty) (conjE2 (impE (conjE1 (allE x (members "x" Bot))) (assume (mem x empty)))))

    val universal_class_members =
      let val truth = impI Bot (assume Bot)
      in allI "x" (impI (set x) (impE (conjE2 (allE x (members "x" (neg Bot)))) (conjI (assume (set x)) truth))) end

    (* Russell's class is proper, so comprehension needs its premise isSet x *)
    val russell_class_is_proper =
      let
        val r = class "x" (neg (mem x x))
        val rr = allE r (members "x" (neg (mem x x)))
        val out = impI (mem r r) (impE (conjE2 (impE (conjE1 rr) (assume (mem r r)))) (assume (mem r r)))
      in impI (set r) (impE out (impE (conjE2 rr) (conjI (assume (set r)) out))) end
  in
    val theorems : (string * K.thm) list = List.map (fn (n, s) => (n, theorem s))
      [("class_term_unique", class_term_unique),
       ("empty_is_empty", empty_is_empty),
       ("universal_class_members", universal_class_members),
       ("russell_class_is_proper", russell_class_is_proper)]
    (* the theorems of BASE whose use in new proofs is discouraged (decision systems/discouraged-usage); tests/base_labels.ML *)
    val discouraged : (string * DiscouragedUsage.Advice) list =
      [("russell_class_is_proper", { reason = DiscouragedUsage.Demonstration, use = [], allowed = [] })]
  end
end;
