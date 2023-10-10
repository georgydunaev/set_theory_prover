signature proverTheory =
sig
  type thm = Thm.thm
  
  val prover_grammars : type_grammar.grammar * term_grammar.grammar
(*
   [lprefix_lub] Parent theory of "prover"
   
   [misc] Parent theory of "prover"
   
   
*)
end
