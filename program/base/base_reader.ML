(* program/base/base_reader.ML: the reader of the libraries of BASE that are written as text (theories/*.base).
   base_syntax.ML makes its declarations from the text; they are carried out here.
   Load after base_syntax.ML. Untrusted: a proof is built by BaseTrees, BaseTableau and ClassProver, so each theorem comes
   from BasePedestal. Definitions and theorems go into the tables of BaseLibrary.
   Language: base_reader.ML.dev.md; grammar: docs/reference/syntaxes/grammars/base.peg. *)

structure BaseReader =
struct
  local
    open ClassSurface BaseSyntax
    structure L = BaseLanguage
    structure D = BaseTrees
    structure H = BaseHilbert
    structure S = ClassSurface

    (* Proofs. facts: the sequents that names stand for, the latest first; lets: the local names of terms *)
    type env = {facts : (string * D.sequent) list, lets : (string * tm) list}
    fun form ({lets, ...} : env) p = H.form_of (S.put_names lets p)
    fun term_in ({lets, ...} : env) t =
      case S.put_names lets (Mem (t, t)) of Mem (u, _) => H.term_of u | _ => raise BASE "term_in"
    fun known h = List.exists (fn (k, _) => k = h) (!BaseLibrary.table)
    (* [WHY] The proof tree of each theorem that the reader has proved. A theorem of the pedestal is one step after the other, much
       longer than its tree, and MKTDS translates the trees (../mktds/mktds_from_base.ML). *)
    val trees : (string * D.sequent) list ref = ref []
    fun sequent h =
      case List.find (fn (k, _) => k = h) (!trees) of
        SOME (_, s) => s
      | NONE => (case BaseLibrary.get h of (_, SOME th) => D.of_thm th | _ => raise BASE ("the theorem " ^ h ^ " has no proof"))
    fun look ({facts, ...} : env) h =
      case List.find (fn (k, _) => k = h) facts of
        SOME (_, s) => s
      | NONE =>
          if known h then
            sequent h
          else raise BASE ("no hypothesis, theorem or axiom " ^ h)
    fun with_fact (h, s) ({facts, lets} : env) : env =
      if List.exists (fn (k, _) => k = h) facts orelse known h then raise BASE ("the name " ^ h ^ " is taken")
      else {facts = (h, s) :: facts, lets = lets}
    val shown = BasePrint.formula
    fun fresh_for p x = if L.occurs x p then fresh_for p (x ^ "'") else x

    fun infer env r =
      case r of
        Name h => look env h
      | At (h, ts) => List.foldl (fn (t, s) => D.allE (term_in env t) s) (infer env h) ts
      | Apply (f, x) =>
          let val s = infer env f in
            case D.concl s of L.Imp (p, _) => D.impE s (check env x p) | p => raise BASE ("no implication: " ^ shown p)
          end
      | Fst h => D.conjE1 (infer env h)
      | Snd h => D.conjE2 (infer env h)
      | Refl t => D.refl (term_in env t)
      | Subst (x, p, e, h) =>
          let val (s, q) = (infer env e, form env p) in
            case D.concl s of
              L.Eq (a, _) => D.subst x q s (check env h (L.subst [(x, a)] q))
            | p => raise BASE ("no equation: " ^ shown p)
          end
      | Members (t, a) =>
          (case term_in env a of
             L.Abs b =>
               let val z = fresh_for b "z"
               in D.allE (term_in env t) (D.of_thm (BasePedestal.inst_meta "F" [z] (L.instantiate (L.Free z) b) BaseTheorems.comprehension)) end
           | _ => raise BASE "comprehension: not a class term")
      | _ => raise BASE "this reason needs its statement: give it a name with have"
    (* a sequent with the conclusion goal *)
    and check env r goal =
      case (r, goal) of
        (Both (a :: rest), L.Imp (L.Imp (p, L.Imp (q, L.Bot)), L.Bot)) =>
          D.conjI (check env a p) (check env (case rest of [b] => b | _ => Both rest) q)
      | (Fn (h, a), L.Imp (p, q)) => D.impI p (check (with_fact (h, D.assume p) env) a q)
      | (Witness (t, h), L.Imp (L.All (L.Imp (b, L.Bot)), L.Bot)) =>
          let val (x, u) = (fresh_for b "x", term_in env t)
          in D.exI x (L.instantiate (L.Free x) b) u (check env h (L.instantiate u b)) end
      | (Tableau (hs, keep), _) =>
          let fun kept f = case List.find (fn a => #name a = f) L.term_abbreviations of SOME a => a | NONE => raise BASE ("no term abbreviation " ^ f)
          in BaseTableau.by (List.map kept keep) (List.map (infer env) hs) goal end
      | _ =>
          let val s = infer env r
          in if D.concl s = goal then s else raise BASE ("the reason proves " ^ shown (D.concl s) ^ ", not " ^ shown goal) end

    (* the parts h : p and k : q and ... together prove the conjunction p /\ q /\ ... *)
    fun together ps = case List.rev ps of q :: qs => List.foldl (fn (p, q) => L.conj p q) q qs | [] => raise BASE "together"
    fun forms env parts = List.map (form env o #2) parts
    fun with_parts parts s env =
      case parts of
        [] => env
      | [(h, _)] => with_fact (h, s) env
      | (h, _) :: rest => with_parts rest (D.conjE2 s) (with_fact (h, D.conjE1 s) env)

    (* run f; a refusal gets the line, unless it names one already *)
    fun on_line line f =
      f () handle L.BASE m => raise BASE (at_line line m) | H.HILBERT m => raise BASE (at_line line m)

    (* a sequent with the conclusion goal, by the lines of a proof *)
    fun prove _ _ [] = raise BASE "the proof has no end"
      | prove env goal ((n, line) :: rest) = on_line (Int.toString n) (fn () =>
        case line of
          Fix xs =>
            let
              fun fix [] p = prove env p rest
                | fix (x :: xs) (L.All b) =
                    if L.occurs x b orelse List.exists (fn (y, _) => y = x) (#lets env) then raise BASE (x ^ " is in the statement already")
                    else D.allI x (fix xs (L.instantiate (L.Free x) b))
                | fix _ p = raise BASE ("fix: not a universal formula: " ^ shown p)
            in fix xs goal end
        | Assume parts =>
            let val p = together (forms env parts) in
              case goal of
                L.Imp (q, r) =>
                  if p <> q then raise BASE ("the premise is " ^ shown q) else D.impI p (prove (with_parts parts (D.assume p) env) r rest)
              | _ => raise BASE ("assume: not an implication: " ^ shown goal)
            end
        | Let (x, t) =>
            let
              val {facts, lets} = env
              val t = case S.put_names lets (Mem (t, t)) of Mem (u, _) => u | _ => t
              val _ = if L.occurs x goal orelse List.exists (fn (y, _) => y = x) lets
                         orelse List.exists (fn (_, s) => List.exists (L.occurs x) (D.concl s :: D.hyps s)) facts
                      then raise BASE (x ^ " is used already") else ()
            in prove {facts = facts, lets = (x, t) :: lets} goal rest end
        | Have (parts, how) => prove (with_parts parts (proved env (together (forms env parts)) how) env) goal rest
        | Obtain (x, parts, r) =>
            let
              val p = together (forms env parts)
              val s = check env r (L.ex x p)
            in D.exE x p s (prove (with_parts parts (D.assume p) env) goal rest) end
        | Show r => check env r goal)
    and proved env p (By r) = check env r p
      | proved env p (Lines ls) = prove env p ls

    val lemmas : string list ref = ref []         (* the theorems declared with the word lemma *)
    val files : string list ref = ref []          (* the files that have been read *)

    fun new_name c = if known c then raise BASE ("the name " ^ c ^ " is taken") else ()
    fun theorem (c, p, how) =
      let
        val _ = new_name c
        val q = statement (c, p)
      in
        case how of
          Search (cited, unfolded) =>     (* ClassProver adds the theorem itself *)
            let val cited = String.concatWith " " cited
            in if List.null unfolded then BaseLibrary.prove c cited p
               else BaseLibrary.unfold_all (String.concatWith " " ("Subclass" :: unfolded)) c cited p end
        | Proof how => let val s = proved {facts = [], lets = []} q how in BaseLibrary.add c p (D.theorem s); trees := (c, s) :: !trees end
      end
    fun declare folder d =
      case d of
        Use f => read_once (folder ^ f)
      | Axiom (c, p) => (new_name c; BaseLibrary.axiom c p)
      | Define (f, ps, t) => BaseLibrary.define_term f ps t
      | Predicate (P, ps, p) => BaseLibrary.define_pred P ps p
      | Theorem t => theorem t
      | Lemma (t as (c, _, _)) => (theorem t; lemmas := c :: !lemmas)
    and read_text folder text = List.app (fn (line, d) => on_line line (fn () => declare folder d)) (BaseSyntax.read text)
    and read_once path =
      if List.exists (fn f => f = path) (!files) then () else
      let
        val file = TextIO.openIn path
        val text = TextIO.inputAll file before TextIO.closeIn file
        val _ = files := path :: !files
        val name_of = List.last (String.fields (fn c => c = #"/") path)
      in read_text (String.substring (path, 0, String.size path - String.size name_of)) text
         handle L.BASE m => raise BASE (if String.isSubstring ".base, line " m then m else name_of ^ ", " ^ m) end
  in
    (* read a file with those it uses, each once; read a text whose files are in a folder *)
    val read = read_once
    val read_text = read_text
    (* a theorem that has been read, as a sequent without hypotheses *)
    val sequent = sequent
    (* the theorems without the lemmas and the axioms, in the order of the files *)
    fun theorems () =
      List.filter (fn (n, _) => not (List.exists (fn l => l = n) (!lemmas) orelse List.exists (fn (a, _) => a = n) L.axioms))
        (BaseLibrary.theorems ())
    (* read a file; the theorems that this has added *)
    fun added_by path = let val known = List.length (theorems ()) in read path; List.drop (theorems (), known) end
  end
end;
