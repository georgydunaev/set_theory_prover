(* program/mktds/mktds_coded_reasons.ML: the reason "derived by" of .mktds files: a formula follows inside a coded theory d, by classical propositional
   logic, from formulas that d proves. Untrusted: every result is a value of MKTDSPedestal.thm.
   What it means for an author: docs/reference/syntaxes/mktds_file_syntax.tex; choices: mktds_reasons.ML.dev.md. *)
use "mktds/mktds_reasons.ML";
use "mktds/mktds_theory_files.ML";
use "mktds/mktds_proof_codes.ML";
structure MKTDSCodedReasons =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    val max_steps = 200000
    exception TooLong
  in
    (* ---- the search ----
       SOME t: the derivation t proves the plain formula goal from the assumptions (formula, its derivation); NONE: there is none.
       [WHY] An implication is assumed away; for another goal an assumption that ends with it is used, and at last the negation of the goal is
       assumed. This finds all classical consequences, and derivations in which each use of an assumption serves the goal. *)
    fun search assumptions goal =
      let
        val work = ref 0
        val cut = ref false
        (* the premises after which the assumption p gives goal, the shortest list first *)
        fun premises goal p =
          if p = goal then SOME [] else case p of Node ("code_imp", _, [a, b]) => Option.map (fn ps => a :: ps) (premises goal b) | _ => NONE
        fun prove depth seen known goal =
          let
            val here = (length known, goal)                (* the assumptions only grow, so their number tells whether they are the same *)
            val () = (work := !work + 1; if !work > max_steps then raise TooLong else ())
          in
            if member here seen then NONE
            else if depth = 0 then (cut := true; NONE)
            else
              let
                val seen = here :: seen
                fun use_ (p, t) = case premises goal p of
                    NONE => NONE
                  | SOME ps =>
                      let fun all_ [] f = SOME f
                            | all_ (p :: ps) f = (case prove (depth - 1) seen known p of SOME x => all_ ps (App (f, x)) | NONE => NONE)
                      in all_ ps t end
                fun first [] = NONE | first (a :: more) = (case use_ a of NONE => first more | found => found)
                fun suppose_ a goal = prove depth seen (if List.exists (fn (p, _) => p = a) known then known else (a, Hyp a) :: known) goal
              in
                case first known of
                  SOME t => SOME t
                | NONE => (case goal of
                    Node ("code_imp", _, [a, b]) => Option.map (fn t => Lam (a, t)) (suppose_ a b)
                  | _ => if goal = code_bot then NONE
                         else Option.map (fn t => App (Classical goal, Lam (oimp goal code_bot, t))) (suppose_ (oimp goal code_bot) code_bot))
              end
          end
        (* deeper and deeper, until no branch was cut *)
        fun deepen depth = (cut := false; case prove depth [] assumptions goal of
            SOME t => SOME t | NONE => if !cut then deepen (depth + 1) else NONE)
      in deepen 1 end

    (* ---- the reason ---- *)
    fun derived {known = _, opening} given goal =
      let
        val (d, p) = case goal of Node ("Proves", _, [d, p]) => (d, p) | _ => raise MKTDS "derived by: to prove must be a formula Proves(d, p)"
        (* |- isSet t from the facts: the parts of t first, then a code is a set if its parts are. sets: what is known already *)
        fun set_of t sets =
          if List.exists (fn th => concl th = set t) sets then sets
          else
            let
              val sets = case t of Node (_, [], ts) => List.foldl (fn (s, sets) => set_of s sets handle MKTDS _ => sets) sets ts | _ => sets
              val th = is_set sets t
            in (if List.exists (fn h => h = set t) (hyps th) then MKTDSReasons.by {known = [], opening = []} (sets @ given) (set t)
                else List.foldl (fn (h, th) => if List.exists (member h o hyps) (sets @ given) then th else raise MKTDS "set_of") th (hyps th)) :: sets end
        fun by_facts q = case q of
            Node ("isSet", _, [t]) => hd (set_of t [])
          | _ => MKTDSReasons.by {known = [], opening = []} given q
        (* the facts that say something about d or give a set; the premises of a fact come from the others *)
        fun members th = case concl th of
            Node ("And", _, ps) => List.concat (List.map members (List.tabulate (length ps, fn i => andE (i + 1) th)))
          | Node ("Imp", _, [a, _]) => ((members (impE th (by_facts a))) handle MKTDS _ => [])
          | _ => [th]
        val facts = List.concat (List.map members given)
        val codes = List.mapPartial (fn th => case concl th of
              Node ("Proves", _, [e, _]) => if e = d then SOME th else NONE
            | Node ("In", _, [a, e]) => if e = d then SOME (impE (at_with [MKTDSReasons.by {known = [], opening = []} [th] (set a)] [d, a] proves_axiom) th) else NONE
            | _ => NONE) facts
        val sets = List.filter (fn th => case concl th of Node ("isSet", _, _) => true | _ => false) facts @ List.map proved_set codes
        fun opened p = plain (MKTDSReasons.opened_formula opening p)
        fun formula_of th = case concl th of Node (_, _, [_, a]) => a | _ => raise MKTDS "formula_of"
        val codes = List.map (fn th => let val q = opened (formula_of th) in (q, Known (up_to (opening @ formula_symbols) (proves d q) th)) end) codes
        val goal' = opened p
        val derivation = case search codes goal' of
            SOME t => t
          | NONE => raise MKTDS ("derived by: " ^ MKTDSPrint.scope goal' ^ " is no consequence of the formulas that the facts prove in " ^ MKTDSPrint.scope d)
          handle TooLong => raise MKTDS "derived by: the search ends without an answer; prove a part of it before"
        val th = up_to (opening @ formula_symbols) goal (derive sets d goal' derivation)
        val allowed = List.concat (List.map hyps given)
        (* what the derivation needs besides: that d is a theory, and that its formulas are sets *)
        fun close (h, th) =
          if member h allowed then th
          else impE (impI h th) (by_facts h handle MKTDS _ => raise MKTDS ("derived by: a fact is missing: " ^ MKTDSPrint.scope h))
      in List.foldl close th (hyps th) end
    val () = MKTDSReader.add_reason ("derived", derived)
    (* the laws of Proves, for steps that this reason does not make *)
    val () = List.app MKTDSTheoryFiles.give [("proves_axiom", proves_axiom), ("proves_mp", proves_mp), ("proves_is_set", proves_is_set),
      (* the codes of formulas are sets *)
      ("code_bot_is_set", set_lemma "code_bot" 0), ("code_neg_is_set", set_lemma "code_neg" 1), ("code_imp_is_set", set_lemma "code_imp" 2)]
  end
end;
