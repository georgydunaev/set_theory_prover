(* The LaTeX that TreePrinter.latex writes for the book: a formula variable whose name is the ASCII form of its letter, the
   sort that the pedestal calls Truth, and a leaked machine name, which must stay visible to
   tests/test_generated_latex_identifiers.py. Needs no library. Run by tests/test_display_names.py. *)
use "shared/html/html_common.ML";
use "mktd1/site/mktd1_symbol_words.ML";
use "mktd1/site/mktd1_linked_text.ML";
use "mktd1/site/derivation_names.ML";
use "mktd1/site/mktd1_tree_printer.ML";
local
  val failures = ref 0
  fun latex f =
    let val old = !show_types
    in show_types := false;
       TreePrinter.latex (TreePrinter.capture (fn () => Truth.Expression.dStr dStr_init f)) before show_types := old end
  fun same (f, wanted) =
    let val written = latex f
    in if written = wanted then ()
       else (failures := !failures + 1; print ("latex_names FAILED: " ^ written ^ " and not " ^ wanted ^ "\n")) end
  fun all name ty f = EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (zero_name name, ty), f)))))
  fun quoted name = EAnti (EVar (zero_name name))
  fun plain name = EVar (zero_name name)
  fun both f g = EInject (HP (TpConj [f, g]))
  val phi = "\\boldsymbol{\\varphi}"
  val _ = same (all "phi" TTruth_Expression (both (quoted "phi") (quoted "psi")),
                "(\\forall (" ^ phi ^ " :\\mathsf{Fm} )([\\![  " ^ phi ^ "  ]\\!] \\land [\\![  \\boldsymbol{\\psi}  ]\\!] ))")
  val _ = same (all g_math_bold_small_phi TTruth_Expression (quoted g_math_bold_small_phi),
                "(\\forall (" ^ phi ^ " :\\mathsf{Fm} )[\\![  " ^ phi ^ "  ]\\!] )")
  val _ = same (all "p" TTruth (both (plain "p") (plain "p")), "(\\forall (p :\\mathsf{Bool} )(p \\land p ))")
  val _ = same (all "dg3810" TTruth (plain "dg3810"), "(\\forall (dg3810 :\\mathsf{Bool} )dg3810 )")
in
val () = if !failures = 0 then print "latex_names: OK\n" else ()
end;
