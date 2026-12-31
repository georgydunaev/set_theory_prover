(**
  set_theory_prover/program/mktd1/site/mktd1_proof_repetitions.ML
  The repeated proof fragments of the named theorems of the MKTD1A library (#8450), by
  shared/libs/repetitions.ML. Loaded after the library (a state of tools/heap_debug.sh), run by
  tools/repetitions.py --mktd1.

  A node is a rule of a proof certificate (Prf); its key is the rule's constructor, with the name for
  a citation (PThm_prf), a definition (PPedestalDef_prf), a derived rule (PAlias_prf) and an encoded
  axiom (PEncAx_prf); its children are its subproofs. The formulas, terms and variables a rule takes
  are left out, so a fragment is a derivation up to its instance: a derived-rule helper that rebuilds
  the same derivation at every call shows as one fragment with many places.
**)

structure Mktd1ProofRepetitions =
struct
  (* [WHY] A proof whose tree (citations not expanded) has more nodes than this is left out and
     named in the report: Repetitions walks the tree, not the shared graph. *)
  val maxNodes : LargeInt.int = 400000

  fun ruleName (p as Prf_id q : Prf) : string =
    ThmWithPrf.rule_name p ^
    (case q of
         PThm_prf nm => " " ^ nm
       | PPedestalDef_prf (nm, _) => " " ^ nm
       | PAlias_prf (nm, _, _) => " " ^ nm
       | PEncAx_prf (former, _, _) => " " ^ former
       | PSlot_prf i => " " ^ Int.toString i
       | _ => "")

  (* the derivation as rule names, cut after a number of nodes *)
  fun show (p : Prf) : string =
    let
      val budget = ref 40
      fun go q =
        if !budget <= 0 then "..."
        else
          (budget := !budget - 1;
           case ThmWithPrf.prev_proofs q of
               [] => ruleName q
             | qs => ruleName q ^ "(" ^ String.concatWith ", " (List.map go qs) ^ ")")
    in go p end

  val view : Prf Repetitions.View =
    { node = fn p => SOME { key = ruleName p, own = 1, children = ThmWithPrf.prev_proofs p }, show = show }

  (* [WHY] A citation, an axiom or a slot alone is one node; only rules with subproofs are fragments *)
  fun counted (p : Prf) = not (List.null (ThmWithPrf.prev_proofs p))

  (* [WHY] rows: how many of each list are written, or NONE for all. All of them are 9000 rows, 8 MB; the first ones have
     the most rules, so they are the ones worth a lemma. *)
  fun report (rows : int option) : string list =
    let
      val names = ThmWithPrf.named_theorems ()
      val sized = List.map (fn n => (n, ThmWithPrf.prf (ThmWithPrf.named_theorem n))) names
      val (kept, skipped) = List.partition (fn (_, p) => ThmWithPrf.prf_node_count p <= LargeInt.toInt maxNodes) sized
      val { across, within } =
        Repetitions.fragments view counted (List.map (fn (n, p) => ("", n, p)) kept)
      fun strip (r : Repetitions.Row) =
        { symbols = #symbols r, example = #example r, places = List.map (fn (_, d) => ("theorem", d)) (#places r) }
      val min = Int.toString Repetitions.minSymbols
      fun first rs = case rows of SOME n => if List.length rs > n then List.take (rs, n) else rs | NONE => rs
      fun title text rs =
        text ^ ": " ^ Int.toString (List.length rs) ^
        (if List.length (first rs) < List.length rs then ", the first " ^ Int.toString (List.length (first rs)) ^ " are listed" else "")
    in
      ("Repeated proof fragments: " ^ Int.toString (List.length across) ^ " in two or more theorems, " ^
         Int.toString (List.length within) ^ " inside one; named theorems read: " ^
         Int.toString (List.length kept) ^ " of " ^ Int.toString (List.length names)) ::
      ("(a fragment: a derivation of " ^ min ^ " or more rules in the proof certificates of the named theorems, " ^
         "formulas and terms abstracted, citations by name; the most rules first)") :: "" ::
      ("Left out, more than " ^ LargeInt.toString maxNodes ^ " proof nodes: " ^
         (if List.null skipped then "none" else String.concatWith ", " (List.map #1 skipped))) :: "" ::
      title "In two or more theorems" across :: "" ::
      List.concat (List.map (Repetitions.rowLines o strip) (first across)) @
      ["", title "Inside one theorem" within, ""] @
      List.concat (List.map (Repetitions.rowLines o strip) (first within))
    end
end;
