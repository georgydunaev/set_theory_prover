(* The ordered pair is used through its theorems (decision mktd1/pair-interface).

   After mktd1/main/all.ML: no named theorem outside the lists below cites the definition of the Dunaev pair, or one of the two
   definitions it is made of, in its own proof. [WHY] The proofs above the interface then hold for any pair with these
   theorems, and a change of the definition repairs only the theorems named here. *)
local
  val definitions = ["def_dunaev_ordered_pair", "def_mark", "def_tagged_element", "lem_dunaev_ordered_pair_expanded"]
  (* what the other proofs may use *)
  val interface = ["thm_dunaev_first_projection", "thm_dunaev_second_projection", "thm_dunaev_opair_injective",
                   "lem_dunaev_pair_in_powers", "lem_dunaev_pair_not_empty", "lem_dunaev_pair_no_empty_member"]
  (* about the parts of the pair: its expansion, its congruences, and the projection at a tag, which lists use too *)
  val parts = ["lem_dunaev_ordered_pair_expanded", "lem_tagged_element_congruence", "lem_mark_congruence",
               "lem_dunaev_ordered_pair_congruence", "lem_tagged_projection_set", "lem_tagged_projection_set_from_union"]
  fun member l x = List.exists (fn y => y = x) l
  (* the definitions and theorems that the proof of the theorem cites itself, not through another theorem *)
  fun cited name =
    let
      val table = NodeMemo.new Thm.node_hash : (Prf, string list) NodeMemo.table
      fun go (q as Prf_id p) = NodeMemo.lookup table q (fn () =>
        case p of
            PThm_prf nm => [nm]
          | PPedestalDef_prf (nm, _) => [nm]
          | _ => List.foldl (fn (r, acc) => List.filter (not o member acc) (go r) @ acc) [] (Thm.prev_proofs q))
    in go (Thm.prf (Thm.named_theorem name)) end
  fun opens name = List.exists (member definitions) (cited name)
  val names = Thm.named_theorems ()
  val outside = List.filter (fn nm => not (member (interface @ parts) nm) andalso opens nm) names
  (* a theorem of the lists that is gone or cites no definition makes the list wrong *)
  val idle = List.filter (fn nm => not (member names nm andalso opens nm)) (List.filter (member names) (interface @ parts))
  val missing = List.filter (not o member names) interface
in
val () =
  if null outside andalso null idle andalso null missing then print "pair_interface: OK\n"
  else print ("pair_interface: FAILED  outside the interface: " ^ String.concatWith " " outside
              ^ "  cites no definition: " ^ String.concatWith " " idle ^ "  missing: " ^ String.concatWith " " missing ^ "\n")
end;
