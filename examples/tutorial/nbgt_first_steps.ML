(* examples/tutorial/nbgt_first_steps.ML: the NBGT session of docs/explain/tutorials/nbgt_tutorial.tex.
   Run: cd program && poly -q --use ../examples/tutorial/nbgt_first_steps.ML </dev/null
   (tools/build_tutorials.sh captures the lines between the two markers). *)
use "shared/libs/000_use_all_libs.ML";
use "shared/libs/display_name.ML";
use "shared/libs/marked_names.ML";
use "nbgt/nbgt_pedestal.ML";
use "nbgt/nbgt_deduction.ML";
use "nbgt/nbgt_print.ML";
use "nbgt/nbgt_reader.ML";
use "nbgt/nbgt_theorems.ML";
structure K = NBGTPedestal;
open NBGTLanguage NBGTDeduction;
val show_thm = fn th => print (NBGTPrint.theorem th ^ "\n");
val show = fn s => print (NBGTPrint.sequent s ^ "\n");
val (a, b, c) = (v "a", v "b", v "c");
val _ = print "=====BEGIN\n";

(* a proof in the pedestal: |- p --> p *)
val _ =
  let
    val p = mem a b
    val id = K.mp (K.mp (K.frege p (Imp (p, p)) p) (K.weakening p (Imp (p, p)))) (K.weakening p p)
  in show_thm id end;

(* equality is transitive: rewrite a = a twice *)
val _ =
  let
    val ab = assume (eq a b)
    val bc = assume (eq b c)
    val ac = subst "x" (eq a (v "x")) bc (subst "x" (eq a (v "x")) ab (refl a))
    val trans = allI "a" (allI "b" (allI "c" (impI (eq a b) (impI (eq b c) ac))))
  in show ac; show trans end;

(* allI refuses to generalise a variable that is free in a hypothesis *)
val _ = ignore (allI "a" (assume (eq a b))) handle NBGT msg => print ("refused: " ^ msg ^ "\n");

(* an axiom and a theorem of the library *)
val _ = show_thm (K.axiom "pairing");
(* an axiom is about a term: global choice at the term {a, b} *)
val _ = show (allE (upair a b) (axiom "global_choice"));
val _ = show_thm (#2 (hd (List.filter (fn (n, _) => n = "no_self_member") NBGTTheorems.theorems)));
val _ = print "=====END\n";
