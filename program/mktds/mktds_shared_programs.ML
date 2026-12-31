(* program/mktds/mktds_shared_programs.ML: one primitive recursive program for a large term. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_complete_induction.ML.dev.md.

   run_for of mktds_program_steps.ML writes the whole program in each step. Here a program is only known to exist, for each part of the term by
   itself, so that a step does not grow with the programs of the parts, and equal parts are used once. *)
use "mktds/mktds_explicit_proofs.ML";
use "mktds/mktds_program_steps.ML";
structure MKTDSSharedPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    val j = V "@j"
    fun left_after (u : expr) (n : int) : int = if n <= 0 then 0 else case u of
        Node (_, _, us) => List.foldl (fn (u, n) => left_after u n) (n - 1) us | _ => n - 1
    fun small n u = left_after u n > 0                                      (* u has fewer than n symbols *)
    val renamed = MKTDSArithmeticLaws.renamed
    val tree_lemmas = ref [] : (string * thm) list ref
  in
    (* |- u is a tree, from |- its parts hs are. [WHY] By one theorem for each symbol: M.tree opens each symbol down to pairs each time. *)
    fun tree_by hs u = case List.find (fn h => A.element h = u) hs of
        SOME h => h
      | NONE => (case u of
          Node (f, [], us as _ :: _) => if f = "pair" orelse f = "singleton" then M.tree (List.map (tree_by hs) (parts_of u)) u
            else let val th = (case List.find (fn (g, _) => g = f) (!tree_lemmas) of SOME (_, th) => th | NONE => add_tree_lemma f (length us))
                 in List.foldl (fn (h, th) => allInE th h) (renamed th) (List.map (tree_by hs) us) end
        | Node (_, [], []) => closed_tree u
        | _ => raise MKTDS "tree_by")
    and parts_of u = case u of Node ("pair", _, us) => us | _ => []
    and add_tree_lemma f n =
      let val xs = List.map (fn i => V ("@t" ^ Int.toString i)) (List.tabulate (n, fn i => i))
          val u = Node (f, [], List.map Var xs)
          val e = unfold (body_variables u) u
          val th = move is_tree (sym e) (tree_by (List.map (assume o is_tree o Var) xs) (definiens e))
          val th = List.foldr (fn (x, th) => allInI x M.trees th) th xs
      in (tree_lemmas := (f, th) :: !tree_lemmas; th) end
    (* |- some program has for all inputs (x1, ..., xn) the result u. hs: |- xi in trees, for variables; constants: |- c in trees, for parts of u that
       are the same for all inputs *)
    fun program_exists hs constants u =
      let
        val hx = tuple_tree hs
        val x = A.element hx
        fun name h = case A.element h of Var v => v | _ => raise MKTDS "program_exists: the inputs are variables"
        fun statement q p = List.foldr (fn (h, r) => all_in (name h) M.trees r) (computes p x q) hs
        fun closed q (r : run) = exInI j (statement q (Var j)) (#program r) (List.foldr (fn (h, th) => allInI (name h) M.trees th) (#computes r) hs)
        val known_trees = ref (hs @ constants)
        fun tree_of u = case List.find (fn h => A.element h = u) (!known_trees) of
            SOME h => h | NONE => let val h = tree_by (!known_trees) u in (known_trees := h :: !known_trees; h) end
        val table = ref [] : (expr * thm) list ref
        val own = leaves hx hs (input hx)
        fun with_runs [] use = use []
          | with_runs (u :: us) use = members (exists u, fn (hj, th) =>
              let val r = {program = hj, result = tree_of u, computes = List.foldl (fn (h, th) => allInE th h) th hs}
              in with_runs us (fn rs => use (r :: rs)) end)
        and exists u = case List.find (fn (v, _) => v = u) (!table) of
            SOME (_, th) => th
          | NONE => let val th = make u in (table := (u, th) :: !table; th) end
        (* one symbol, from the runs of its arguments *)
        and applied u (f, rs) =
          if f = "pair" then closed u (both hx (hd rs) (List.last rs)) else
          let val (hp, law) = symbol_program (f, length rs)
              val c = List.foldl (fn (r, th) => allInE th (#result r)) (renamed law) rs
          in closed u (after hx (tuple_run hx rs) (hp, tree_of u, c)) end
        and make u = case u of
            Node (f, [], us as _ :: _) =>
              if List.exists (fn h => A.element h = u) constants then closed u (constant hx (tree_of u)) else
              if closed_term u then closed u (constant hx (tree_of u)) else
              if f = "singleton" then closed u (run_for hx own constants u) else
              let fun large () = let val e = unfold (body_variables u) u in if small 100 (definiens e) then NONE else SOME e end
              in case (if f = "pair" orelse List.exists (fn (g, _) => g = f) (!symbol_programs) then NONE else large ()) of
                  NONE => with_runs us (fn rs => applied u (f, rs))
                | SOME e => with_runs [definiens e] (fn rs => let val r = hd rs in closed u
                      {program = #program r, result = tree_of u, computes = move (computes (program_of r) x) (sym e) (#computes r)} end) end
          | _ => closed u (run_for hx own constants u)
      in exists u end
  end
end;
