(* examples/tutorial/nbgt_first_steps.ML: the NBGT session of docs/tutorials/nbgt_tutorial.tex.
   Run: cd program && poly -q --use ../examples/tutorial/nbgt_first_steps.ML </dev/null
   (tools/build_tutorials.sh captures the lines between the two markers). *)
use "libs/000_use_all_libs.ML";
use "nbgt/nbgt_kernel.ML";
use "nbgt/nbgt_theorems.ML";
use "nbgt/nbgt_print.ML";
open NBGTLanguage NBGTKernel;
val show = fn th => print (NBGTPrint.theorem th ^ "\n");
val _ = print "=====BEGIN\n";

(* equality is transitive: rewrite a = a twice *)
val _ =
  let
    val ab = assume (eq "a" "b")
    val bc = assume (eq "b" "c")
    val ac = subst "x" (eq "a" "x") bc (subst "x" (eq "a" "x") ab (refl "a"))
    val trans = allI "a" (allI "b" (allI "c" (impI (eq "a" "b") (impI (eq "b" "c") ac))))
  in show ac; show trans end;

(* the kernel refuses to generalise a variable that is free in a hypothesis *)
val _ = ignore (allI "a" (assume (eq "a" "b"))) handle NBGT msg => print ("refused: " ^ msg ^ "\n");

(* an axiom and a theorem of the library *)
val _ = show (axiom "pairing");
val _ = show (#2 (hd (List.filter (fn (n, _) => n = "no_self_member") NBGTTheorems.theorems)));
val _ = print "=====END\n";
