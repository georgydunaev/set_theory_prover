(* tests/mktd2_checker_cases.ML: random types and terms of MKTD3 with the verdict of the strict rules of MKTD2 (DependentTypeChecker.strictSchema,
   MKTD2Classification), for tests/test_mktd2_checker.py. Load after mktd2/mktd2_proof_words.ML. A case is a line "=== strict LABEL" or
   "=== broken LABEL: REASON" and the text for the checker, whose last entry is the case. *)
structure Mktd2CheckerCases =
struct
  local
    open DependentSyntax DependentSubstitution DependentDefinitions
    structure T = DependentTypeChecker
    structure W = Mktd3ProofWords
    val library = VerifiedTheorems.globalTheoremContext
    val seed = ref (IntInf.fromInt 20261231)
    fun pick n = (seed := (!seed * 1103515245 + 12345) mod 2147483648; IntInf.toInt ((!seed div 1024) mod IntInf.fromInt n))
    fun one l = List.nth (l, pick (length l))
    val names = ref 0
    fun new () = (names := !names + 1; "%" ^ Int.toString (!names))
    exception Nothing
    fun app2 c a b = App (App (Const c, a), b)
    fun sortOf ctx a = SOME (T.sortOf (ctx @ library) a) handle T.TypeError _ => NONE
    fun inferred ctx t = SOME (T.infer (ctx @ library) t) handle T.TypeError _ => NONE

    (* symbols without all their arguments *)
    val symbols = List.mapPartial (fn t => Option.map (fn a => (t, DependentEval.eval [] a)) (inferred [] t))
                    [Const "isSet", Const "Singleton", App (Const "Subclass", Const "EmptySet"), App (Const "BinUnion", Const "omega")]

    (* A random type in the context ctx. Most are strict; the types of symbols and of families of large types are not. *)
    fun typ k ctx =
      if k = 0 orelse pick 4 = 0 then
        case pick 14 of
          0 => TSet | 1 => TNat | 2 => TProp | 3 => SmallUniverse (IntInf.fromInt (pick 2)) | 4 => Universe (IntInf.fromInt (pick 2)) | 5 => TNat
        | n => if n < 9 then TClass else typeVariable ctx
      else
        case pick 14 of
          0 => Id (TClass, term (k - 1) ctx TClass, term (k - 1) ctx TClass)
        | 1 => TSum (typ (k - 1) ctx, typ (k - 1) ctx) | 2 => TList (typ (k - 1) ctx) | 3 => TTree (typ (k - 1) ctx)
        | 4 => let val a = typ (k - 1) ctx in TW (a, family (k - 1) ctx a) end
        | 5 => Sigma (under k ctx) | 6 => if pick 2 = 0 then Sigma (under k ctx) else Pi (new (), TClass, one [TProp, TClass, Universe 0])
        | 7 => app2 "In" (term (k - 1) ctx TClass) (term (k - 1) ctx TClass)
        | 8 => app2 (one ["Subclass", "Iff"]) (term (k - 1) ctx TClass) (term (k - 1) ctx TClass)
        | _ => Pi (under k ctx)
    and under k ctx = let val (x, a) = (new (), typ (k - 1) ctx) in (x, a, typ (k - 1) ((x, a) :: ctx)) end
    and family k ctx a = let val x = new () in Lam (x, a, typ k ((x, a) :: ctx)) end
    (* a variable that is a type, also a family of types with an argument *)
    and typeVariable ctx =
      let
        fun use (x, a) = case DependentEval.eval [] a of
                           Universe _ => [Var x] | SmallUniverse _ => [Var x] | TProp => [Var x]
                         | Pi (_, TClass, Universe _) => [App (Var x, Const "EmptySet")] | Pi (_, TClass, TProp) => [App (Var x, Const "EmptySet")]
                         | _ => []
      in case List.concat (List.map use ctx) of [] => TClass | l => one l end

    (* a random term of the type a *)
    and term k ctx a =
      let
        val a = DependentEval.eval [] a
        val variables = List.mapPartial (fn (x, b) => if alphaEq a (DependentEval.eval [] b) then SOME (Var x) else NONE) ctx
                        @ List.mapPartial (fn (c, b) => if alphaEq a b then SOME c else NONE) symbols
        fun made () =
          case a of
            Pi (x, b, c) => let val y = new () in Lam (y, b, term (k - 1) ((y, b) :: ctx) (subst x (Var y) c)) end
          | Sigma (x, b, c) => let val u = term (k - 1) ctx b in Pair (u, term (k - 1) ctx (subst x u c)) end
          | TSum (b, c) => if pick 2 = 0 then InL (b, c, term (k - 1) ctx b) else InR (b, c, term (k - 1) ctx c)
          | TList b => if pick 2 = 0 then Nil b else Cons (b, term (k - 1) ctx b, term (k - 1) ctx a)
          | TTree b => if pick 2 = 0 then Leaf (b, term (k - 1) ctx b) else Branch (b, term (k - 1) ctx a, term (k - 1) ctx a)
          | TW (b, f) => let val (u, y) = (term (k - 1) ctx b, new ()) in Sup (b, f, u, Lam (y, App (f, u), term (k - 1) ((y, App (f, u)) :: ctx) a)) end
          | Id (_, u, _) => Refl u
          | TNat => if pick 2 = 0 then NatLit (IntInf.fromInt (pick 3)) else Succ (term (k - 1) ctx TNat)
          | TClass => if pick 2 = 0 then Const (one ["EmptySet", "ON", "omega"]) else App (Const "Singleton", term (k - 1) ctx TClass)
          | TProp => typ (Int.max (k - 1, 0)) ctx
          | Universe _ => typ (Int.max (k - 1, 0)) ctx
          | SmallUniverse _ => one [TNat, TProp, TList TNat, Pi (new (), TNat, TProp)]
          | _ => raise Nothing
        (* the same value in another way: a function that is applied, a definition, a projection, a recursor *)
        fun around () =
          case pick 7 of
            0 => let val (x, b) = (new (), typ (k - 1) ctx) in App (Lam (x, b, term (k - 1) ((x, b) :: ctx) a), term (k - 1) ctx b) end
          | 1 => let val (x, b) = (new (), typ (k - 1) ctx) in Let (x, b, term (k - 1) ctx b, term (k - 1) ((x, b) :: ctx) a) end
          | 2 => Fst (Pair (term (k - 1) ctx a, term (k - 1) ctx (typ (k - 1) ctx)))
          | 3 => Snd (Pair (term (k - 1) ctx (typ (k - 1) ctx), term (k - 1) ctx a))
          | 4 => NatRec (Lam (new (), TNat, a), term (k - 1) ctx a, Lam (new (), TNat, Lam (new (), a, term (k - 1) ctx a)), term (k - 1) ctx TNat)
          | 5 => let val b = typ (k - 1) ctx
                 in ListRec (b, Lam (new (), TList b, a), term (k - 1) ctx a, Lam (new (), b, Lam (new (), TList b, Lam (new (), a, term (k - 1) ctx a))), term (k - 1) ctx (TList b)) end
          | _ => let val (b, c) = (typ (k - 1) ctx, typ (k - 1) ctx)
                 in SumRec (b, c, Lam (new (), TSum (b, c), a), Lam (new (), b, term (k - 1) ctx a), Lam (new (), c, term (k - 1) ctx a), term (k - 1) ctx (TSum (b, c))) end
      in
        if k < ~3 then raise Nothing
        else if not (null variables) andalso pick 3 > 0 then one variables
        else if k > 0 andalso pick 5 = 0 then around () else made ()
      end

    fun size t = let val n = ref 0 in ignore (mapTerm (fn _ => (n := !n + 1; NONE)) t); !n end
    fun verdict l = case l of [] => "strict " | v :: _ => "broken " ^ v

    (* the terms with a type, and the verdict on them, by the kind of the entry *)
    fun theorem () =
      let val t = term 3 [] (typ 3 [])
      in Option.map (fn a => (W.theoremEntry ("case", a, t), #2 (T.strictSchema library a) @ #2 (T.strictSchema library t))) (inferred [] t) end
    fun ofType a = case MKTD2Classification.classifyConstant a of MKTD2Classification.NotStrict v => [v] | _ => []
    fun axiom () = let val a = typ 4 [] in Option.map (fn _ => (W.axiomEntry ("case", a), ofType a)) (sortOf [] a) end
    fun definition () =
      let
        val t = term 3 [] (typ 3 [])
        fun body ctx (Lam (x, a, b)) = body ((x, a) :: ctx) b
          | body ctx b = T.strictViolations (ctx @ library) b
      in Option.map (fn a => ({instruction = "define", name = "case", statement = a, body = SOME t} : W.entry, ofType a @ body [] t)) (inferred [] t) end
    val entries = Mktd2ProofWords.library ()
    val given = W.builtIn @ List.map #name (List.filter W.isFirst entries)
  in
    fun write file n =
      let
        val out = TextIO.openOut file
        fun case_of i =
          let val (kind, f) = one [("theorem", theorem), ("axiom", axiom), ("definition", definition)]
          in
            case f () handle Nothing => NONE | T.TypeError _ => NONE of
              NONE => case_of i
            | SOME (e : W.entry, l) =>
                if size (#statement e) + (case #body e of SOME t => size t | NONE => 0) > 400 then case_of i
                else (TextIO.output (out, "=== " ^ verdict l ^ " (" ^ kind ^ " " ^ Int.toString i ^ ")\n"); W.write out (W.closure entries given (W.named e) @ [e]))
          end
      in List.app case_of (List.tabulate (n, fn i => i)); TextIO.closeOut out end
  end
end;
