(* program/mktds/mktds_symbol_programs.ML: trees and runs for terms with many symbols: each symbol is opened once, for variables. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_rule_programs.ML.dev.md.

   [WHY] M.tree and run_for open the definitions down to pairs at each use, and pa_pair has its arguments more than once: for nested numbers of formulas
   this took minutes. Here a symbol f has one lemma "if a1, ..., an are trees, f(a1, ..., an) is a tree", and one program. *)
use "mktds/mktds_program_steps.ML";
structure MKTDSSymbolPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure P = MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    val trees = M.trees
    val renamed = MKTDSArithmeticLaws.renamed
  in
    val tree_lemmas = ref [] : ((string * int) * thm) list ref
    val basic = ["pair", "singleton", "empty_class"]
    fun definition u = unfold (body_variables u) u
    fun find_tree hs u = case List.find (fn h => A.element h = u) hs of SOME h => SOME h | NONE => List.find (fn h => A.element h = u) (!P.shared_trees)
    (* |- u in trees; hs: such theorems for its variables *)
    fun tree hs u = case find_tree hs u of
        SOME h => h
      | NONE => (case u of
          Node ("pair", _, [s, t]) => let val (h1, h2) = (tree hs s, tree hs t) in M.tree [h1, h2] u end
        | Node ("singleton", _, [Node ("singleton", _, [t])]) => if closed_basic u then M.tree [] u else M.tree [tree hs t] u
        | Node (f, [], us) => if List.exists (fn g => g = f) basic then M.tree hs u
                              else List.foldl (fn (v, th) => allInE th (tree hs v)) (renamed (tree_lemma (f, length us))) us
        | _ => raise MKTDS "tree: a variable without a theorem")
    and closed_basic u = case u of Node (f, [], us) => List.exists (fn g => g = f) basic andalso List.all closed_basic us | _ => false
    and tree_lemma (f, n) = case List.find (fn (k, _) => k = (f, n)) (!tree_lemmas) of
        SOME (_, th) => th
      | NONE =>
          let val xs = List.take (P.argument_names, n)
              val e = definition (Node (f, [], List.map Var xs))
              val h = tree (List.map (fn x => assume (mem (Var x) trees)) xs) (definiens e)
              val th = List.foldr (fn (x, th) => allInI x trees th) (move (fn w => mem w trees) (sym e) h) xs
          in (tree_lemmas := ((f, n), th) :: !tree_lemmas; th) end

    (* the run with the result u, from known runs, as run_for of MKTDSProgramSteps and with the same programs for symbols *)
    fun run_for hx (known : P.run list) constants u : P.run =
      case List.find (fn r => P.result_of r = u) known of
        SOME r => r
      | NONE => (case List.find (fn h => A.element h = u) constants of
          SOME h => P.constant hx h
        | NONE => if P.closed_term u then P.constant hx (tree [] u) else case u of
            Node ("pair", _, [s, t]) => P.both hx (run_for hx known constants s) (run_for hx known constants t)
          | Node ("singleton", _, [Node ("singleton", _, [t])]) =>
              let val {program, computes = c, ...} = run_for hx known constants (pair t t)
              in {program = program, result = tree (constants @ List.map #result known) u, computes =
                    move (P.computes (A.element program) (A.element hx)) (M.doubled t) c} end
          | Node (f, [], us) =>
              let val (hp, th) = symbol_program (f, length us)
                  val rs = List.map (run_for hx known constants) us
                  fun all_of [r] = r | all_of (r :: rs) = P.both hx r (all_of rs) | all_of [] = raise MKTDS "run_for"
              in P.after hx (all_of rs) (hp, tree (List.map #result rs) u, List.foldl (fn (r, th) => allInE th (#result r)) (renamed th) rs) end
          | _ => raise MKTDS "run_for: no program")
    and symbol_program (f, n) = case List.find (fn (g, _) => g = f) (!P.symbol_programs) of
        SOME (_, p) => p
      | NONE =>
          let
            val xs = List.take (P.argument_names, n)
            val hs = List.map (fn x => assume (mem (Var x) trees)) xs
            val hx = P.tuple_tree hs
            val u = Node (f, [], List.map Var xs)
            val e = definition u
            val r = run_for hx (P.leaves hx hs (P.input hx)) [] (definiens e)
            val name = "program_of_" ^ f
            val () = define_term (name, [], P.program_of r)
            val () = constructors := !constructors @ [name]
            val own = sym (unfold [] (sy name []))
            val c = move (fn w => P.computes w (A.element hx) u) own (move (fn w => P.computes (P.program_of r) (A.element hx) w) (sym e) (#computes r))
            val p = (move P.is_program own (#program r), List.foldr (fn (x, th) => allInI x trees th) c xs)
          in (P.symbol_programs := (f, p) :: !P.symbol_programs; p) end
  end
end;
