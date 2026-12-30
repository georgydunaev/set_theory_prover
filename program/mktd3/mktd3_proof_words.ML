(* program/mktd3/mktd3_proof_words.ML: the definitions, axioms and proofs of the MKTD3 library as text for the proof checker that is
   written as a theory file (program/obt/checkers/mktd3_checker.obt, format: mktd3_checker.obt.dev.md). Load after
   library/verified_theorems.ML and obt/checkers/proof_words.ML. Untrusted: the checker checks the proofs, and
   tools/check_mktd3_in_obt.py compares what it prints with the lines written here from the records. *)

structure Mktd3ProofWords =
struct
  local
    open DependentSyntax DependentDefinitions
    exception WORDS of string

    (* the number of binders between the variable x and its binder; l: the variables of the binders around it, the last one first *)
    fun index x l =
      let fun go _ [] = raise WORDS ("a variable without a binder: " ^ x)
            | go i (y :: r) = if x = y then i else go (i + 1) r
      in go 0 l end

    (* a term by its root and its parts, as in the checker: one part after the other, the term that is taken apart last *)
    datatype 'a root = Bound of int | Name of string | Number of string * IntInf.int | Root of string * 'a list
    fun parts f l t =
      let
        fun g u = f l u
        fun under x u = f (x :: l) u
        fun root w us = Root (w, List.map g us)
      in
        case t of
          Var x => Bound (index x l)
        | Const c => if c = "fst" orelse c = "snd" then raise WORDS "a projection that is not applied" else Name c
        | Universe n => Number ("large", n)
        | SmallUniverse n => Number ("small", n)
        | NatLit n => Number ("lit", n)
        | TProp => Root ("Prop", [])
        | TSet => Root ("SetSort", [])
        | TClass => Root ("Class", [])
        | TNat => Root ("Nat", [])
        | Pi (x, a, b) => Root ("pi", [g a, under x b])
        | Sigma (x, a, b) => Root ("sigma", [g a, under x b])
        | Lam (x, a, b) => Root ("lam", [g a, under x b])
        | Let (x, a, u, b) => Root ("let", [g a, g u, under x b])
        | App (App (Const "fst", _), _) => raise WORDS "a projection of a function"
        | App (u, v) => root "app" [u, v]
        | Id (a, u, v) => root "id" [a, u, v]
        | TSum (a, b) => root "sum" [a, b]
        | TTree a => root "tree" [a]
        | TW (a, b) => root "w" [a, b]
        | TList a => root "list" [a]
        | Pair (a, b) => root "pair" [a, b]
        | Refl a => root "refl" [a]
        | Succ a => root "succ" [a]
        | InL (a, b, u) => root "inl" [a, b, u]
        | InR (a, b, u) => root "inr" [a, b, u]
        | Leaf (a, u) => root "leaf" [a, u]
        | Branch (a, u, v) => root "branch" [a, u, v]
        | Sup (a, b, u, s) => root "sup" [a, b, u, s]
        | Nil a => root "nil" [a]
        | Cons (a, u, v) => root "cons" [a, u, v]
        | Fst u => root "fst" [u]
        | Snd u => root "snd" [u]
        | Transport (a, p, u, v, e, q) => root "transport" [a, p, u, v, q, e]
        | NatRec (p, b, s, u) => root "nat_rec" [p, b, s, u]
        | SumRec (a, b, p, u, v, s) => root "sum_rec" [a, b, p, u, v, s]
        | TreeRec (a, p, u, b, s) => root "tree_rec" [a, p, u, b, s]
        | WRec (a, b, p, e, u) => root "w_rec" [a, b, p, e, u]
        | ListRec (a, p, b, s, u) => root "list_rec" [a, p, b, s, u]
      end
  in
    fun term l t =
      case parts term l t of
        Bound i => ProofWords.number "bound" [ProofWords.digits (IntInf.fromInt i)]
      | Name c => ProofWords.number "const" [ProofWords.name c]
      | Number (w, n) => ProofWords.number w [ProofWords.digits n]
      | Root (w, us) => ProofWords.number w us

    fun show l t =
      case parts show l t of
        Bound i => Int.toString i
      | Name c => "'" ^ c
      | Number (w, n) => "(" ^ w ^ " " ^ IntInf.toString n ^ ")"
      | Root (w, []) => w
      | Root (w, us) => "(" ^ String.concatWith " " (w :: us) ^ ")"

    (* What the checker reads: the instruction, the name, the type, and the definition or the proof, as closed terms *)
    type entry = {instruction : string, name : string, statement : Term, body : Term option}

    fun axiomEntry (name, a) : entry = {instruction = "axiom", name = name, statement = a, body = NONE}
    fun theoremEntry (name, a, t) : entry = {instruction = "theorem", name = name, statement = a, body = SOME t}

    fun definitionEntry d : entry =
      let
        val types = case d of DefMemberTyped (_, tys, _) => TClass :: tys | DefType (_, tys, _) => tys
                            | _ => List.map (fn _ => TClass) (definitionParams d)
        val instruction = case d of DefMember _ => "member" | DefMemberTyped _ => "member" | DefPairMember _ => "pairMember" | _ => "define"
      in
        {instruction = instruction, name = definitionHead d, statement = DependentTypeChecker.definitionType d,
         body = SOME (List.foldr (fn ((x, a), t) => Lam (x, a, t)) (definitionBody d) (ListPair.zip (definitionParams d, types)))}
      end

    (* What the checker knows from the start, and the definitions with which its text begins (firstDefinitions) *)
    val builtIn = ["False", "false_intro", "false_elim", "In"]
    val first = ["isSet", "Or", "Kappa", "EmptySet", "BinUnion", "Singleton", "UPair", "set1", "set2", "TaggedElement", "Mark", "DOPair", "Succ", "isIndClass"]

    fun entryNamed (entries : entry list) c = List.find (fn e => #name e = c) entries
    fun named (e : entry) = constsOf (#statement e) @ (case #body e of SOME t => constsOf t | NONE => [])

    (* The entries with the names, each after those that it names; known: the names that need no entry *)
    fun closure entries known names : entry list =
      let
        val written = ref known
        val result = ref []
        fun visit c =
          if List.exists (fn c' => c' = c) (!written) then ()
          else case entryNamed entries c of
                 NONE => ()
               | SOME e => (written := c :: !written; List.app visit (named e); result := e :: !result)
      in List.app visit names; List.rev (!result) end

    fun sorted (entries : entry list) = closure entries builtIn (first @ List.map #name entries)

    fun library () : entry list =
      let
        val definitions = List.map definitionEntry (definitionTable ())
        val axioms = List.mapPartial (fn (n, a) => if List.exists (fn d : entry => #name d = n) definitions then NONE else SOME (axiomEntry (n, a)))
                       VerifiedTheorems.globalTheoremContext
        val theorems = List.map (fn r : VerifiedTheorems.TheoremRecord => theoremEntry (#name r, #statement r, #proofProgram r)) VerifiedTheorems.allTheorems
      in sorted (definitions @ axioms @ theorems) end

    fun isFirst (e : entry) = List.exists (fn c => c = #name e) first

    fun write out (entries : entry list) =
      ProofWords.write out (fn _ => ("keepTerm", "term"))
        (List.map (fn e => (term [] (#statement e) :: (case #body e of SOME t => [term [] t] | NONE => []), "'" ^ #name e ^ " " ^ #instruction e)) entries)

    (* The line that the checker has to print for an entry *)
    fun line (e : entry) =
      #instruction e ^ " " ^ #name e ^ " : " ^ show [] (#statement e) ^
      (case #body e of SOME t => if #instruction e = "theorem" then "" else " := " ^ show [] t | NONE => "") ^ "\n"

    fun export folder (entries : entry list) =
      let
        fun file name f = let val out = TextIO.openOut (folder ^ "/" ^ name) in f out; TextIO.closeOut out end
        val (definitions, rest) = List.partition isFirst entries
      in
        file "proofs.txt" (fn out => write out rest);
        file "theorems.txt" (fn out => (List.app (fn e => TextIO.output (out, line e)) (definitions @ rest); TextIO.output (out, "end\n")))
      end
  end
end;
