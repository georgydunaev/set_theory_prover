(* Transfinite recursion and ordinal arithmetic without choice (#8603), after mktd1/main/all.ML: the proofs of the theorems
   below, with all the theorems they cite, use neither axm_global_choice nor axm_class_epsilon. The book proves these laws
   without choice. The last check makes sure that the lists of axioms do show choice where a proof uses it. *)
local
  val choice = ["axm_global_choice", "axm_class_epsilon"]
  fun choiceIn name = List.filter (fn a => List.exists (fn c => c = a) choice) (Thm.axioms_used (Thm.prf (Thm.named_theorem name)))
  val named = ["thm_set_image", "thm_set_restriction", "thm_set_domain", "thm_dependent_type_sizes",
               "lem_union_of_approximations", "lem_recursion_approximation_glue", "lem_ordinal_recursion_approximation",
               "thm_successor_recursion_approximation", "thm_limit_recursion_approximation",
               "thm_ordinal_recursion_approximation", "thm_transfinite_recursion"]
  val arithmetic = List.filter
    (fn n => List.exists (fn p => String.isPrefix p n)
       ["thm_ordinal_iteration", "thm_ordinal_sum", "thm_ordinal_zero_sum", "thm_ordinal_subtraction", "thm_ordinal_product",
        "thm_ordinal_zero_product", "thm_ordinal_one_product", "thm_ordinal_division", "thm_ordinal_power", "thm_ordinal_one_power"])
    (Thm.named_theorems ())
  val wrong = List.mapPartial (fn n => case choiceIn n of [] => NONE | l => SOME (n ^ " uses " ^ String.concatWith ", " l))
                              (named @ arithmetic)
              @ (if length arithmetic < 50 then ["only " ^ Int.toString (length arithmetic) ^ " theorems on ordinal arithmetic found"] else [])
              @ (if choiceIn "thm_exists_via_epsilon" = ["axm_global_choice"] then [] else ["thm_exists_via_epsilon does not show its axiom"])
in
val () = List.app (fn w => print ("recursion_without_choice FAILED: " ^ w ^ "\n")) wrong
val () = if null wrong then print "recursion_without_choice: OK\n" else ()
end;
