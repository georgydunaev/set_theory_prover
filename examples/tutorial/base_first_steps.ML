(* examples/tutorial/base_first_steps.ML: the BASE session of docs/explain/tutorials/base_tutorial.tex.
   Run: cd program && poly -q --use ../examples/tutorial/base_first_steps.ML </dev/null
   (tools/build_tutorials.sh captures the lines between the two markers). *)
use "shared/libs/000_use_all_libs.ML";
use "shared/libs/display_name.ML";
use "shared/libs/marked_names.ML";
use "base/base_pedestal.ML";
use "base/base_deduction.ML";
use "base/base_theorems.ML";
use "base/base_print.ML";
use "base/base_trees.ML";
use "base/base_prover.ML";
use "base/class_prover.ML";
use "base/base_library.ML";
use "base/base_syntax.ML";
use "base/base_reader.ML";
structure K = BasePedestal;
open BaseLanguage BaseDeduction;
val show = fn s => print (BasePrint.sequent s ^ "\n");
val show_thm = fn th => show (of_thm th);
val (a, b, x) = (v "a", v "b", v "x");
val _ = print "=====BEGIN\n";

(* a proof in the pedestal: |- P --> P, for every formula P *)
val _ =
  let
    val PP = Imp (mP, mP)
    val w1 = K.inst_meta "Q" [] mP (K.axiom "weakening")
    val w2 = K.inst_meta "Q" [] PP (K.axiom "weakening")
    val fr = K.inst_meta "R" [] mP (K.inst_meta "Q" [] PP (K.axiom "frege"))
    val id = K.mp (K.mp fr w2) w1
  in show_thm id; show_thm (K.inst_meta "P" [] (mem a b) id) end;

(* comprehension for one formula: F(x) becomes "x is not an element of x" *)
val _ = show_thm (K.inst_meta "F" ["x"] (neg (mem x x)) BaseTheorems.comprehension);

(* a set a is an element of {a, b} *)
val _ =
  let
    val pairs = of_thm (K.inst_meta "F" ["x"] (disj (eq x a) (eq x b)) BaseTheorems.comprehension)
    val left = impI (neg (eq a a)) (raa (eq a b) (impE (assume (neg (eq a a))) (refl a)))
    val member = impE (conjE2 (allE a pairs)) (conjI (assume (set a)) left)
  in
    show member;
    show (allI "a" (allI "b" (impI (set a) member)));
    (* allI refuses to generalise a name that is free in a hypothesis *)
    show (allI "a" member) handle BASE msg => print ("refused: " ^ msg ^ "\n")
  end;

(* an axiom, and a theorem of the library *)
val _ = show_thm (K.axiom "union_set");
val _ = show_thm (#2 (valOf (List.find (fn (n, _) => n = "russell_class_is_proper") (BaseReader.added_by "base/theories/basic.base"))));
val _ = print "=====END\n";
