(* The last premise of Loeb's theorem is DerivesClosure, stated inside the theory (GitHub #111). Here are the theorems of T that it needs; the program
   of step 4.5 derives them from the list l too, in mktd1_loeb_second_list.ML, and mktd1_loeb_premise.ML puts them together there.
     lem_inside_step_I      for all W: if Provable(W,c1), ..., S1(W), ..., then S(W), one for each predicate S in the premise DerivesClosure,
     lem_inside_code_I      for all W: if Provable(W,c'), then Provable(W,c), where c' is the closed formula c written with pairs, the empty set and tags.
   D3 gives "c' is provable" inside the theory, since the code term of c' is made of these. *)
structure ClosureInsideExperiment =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxNameKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit
       SyntaxMemberKit SyntaxRelationMemberKit SyntaxAxiomStepKit SyntaxProvabilityCodeKit
  fun arguments vals = map (fn EInject (HLO (VClass t)) => t | _ => err "an argument that is no class term") vals
  fun leftOf eq = #1 (dest_eq (concl eq)) and sideOf eq = #2 (dest_eq (concl eq))
  fun isRefl eq = leftOf eq = sideOf eq
  fun numbered prefix ths = map (fn (i,th) => ThmWithPrf.name_theorem (prefix ^ Int.toString i) th) (SyntaxStepShapeKit.indexed ths)
  fun isTag t = List.exists (fn k => t = num k) (List.tabulate (lastTag,fn k => k + 1))
  (* the next form of a code that is no pair, down to the empty set and the tags *)
  fun definition t =
    if t = emp orelse isTag t then NONE else
    if t = num 0 then SOME (Thm.PedestalDef (hd numeral_certs) []) else case t of
      EInject (HC (CpSymbol (symbol,_,vals))) =>
        let val ts = arguments vals in
          case (ts,if length ts = 1 then List.find (fn k => bits_in_front k (hd ts) = t) (List.tabulate (16,fn k => k)) else NONE) of
            ([n],SOME k) => SOME (bitsEqual k n)
          | _ => SOME (unf (certOf symbol) ts) end
    | _ => err "a closed formula with a variable"
  fun hash t =
    let fun go 0 _ = 0w1
          | go d t = let val (a,b) = pairParts t in go (d - 1) a * 0w31 + go (d - 1) b * 0w1000003 + 0w7 end
              handle NotAPair => (case t of
                EInject (HC (CpSymbol (s,_,vals))) =>
                  List.foldl (fn (v,h) => h * 0w1009 + go (d - 1) v) (CharVector.foldl (fn (c,h) => h * 0w33 + Word.fromInt (ord c)) 0w5 s) (arguments vals)
              | _ => 0w3)
    in Word.toInt (Word.mod (go 14 t,0w65536)) end
  val count = ref 0
in
  val nextForm = definition
  (* a function of terms that calls itself, with a table of its values *)
  fun tabulated step =
    let
      val table = Array.array (65536,[]) : (Class.Expression * Thm) list Array.array
      fun go t = let val i = hash t in case List.find (fn (u,_) => u = t) (Array.sub (table,i)) of
          SOME (_,th) => th
        | NONE => let val th = step go t in Array.update (table,i,(t,th) :: Array.sub (table,i)); th end end
    in go end
  (* |- t = t', where t' is written with pairs, the empty set and tags. One named theorem for each part, so nothing is proved twice. *)
  val writtenOut = tabulated (fn go => fn t =>
    let
      val eq = let val (a,b) = pairParts t val (ea,eb) = (go a,go b)
               in if isRefl ea andalso isRefl eb then eqRefl [] t
                  else use (use (allE lem_dunaev_pair_equal [a,b,sideOf ea,sideOf eb]) ea) eb end
        handle NotAPair => (case definition t of SOME def => eqTrans def (go (sideOf def)) | NONE => eqRefl [] t)
    in if isRefl eq then eq else (count := !count + 1; ThmWithPrf.name_theorem ("lem_written_code_" ^ Int.toString (!count)) eq) end)

  fun pairTerm first second =
    ruleAt pairPlace [setOfCodeTerm first,setOfCodeTerm second,codeTermOf first,codeTermOf second] [first,second]
  (* |- (the name, its code term) in CodeTermPairs *)
  val nameTermFact = SyntaxCodeSubstitutionKit.remembered (fn name =>
    let
      val eq = writtenOut name
      fun term s = if s = emp then ruleAt 0 [] [] else if s = num 1 then tagTerm 1 else let val (a,b) = pairParts s in pairTerm (term a) (term b) end
      val fact = term (sideOf eq)
    in rw (eqSym eq) (isCodeTerm (name,codeTermOf fact)) fact end)
  (* f: for all n1, ..., nk, if these are code terms of k names, then the premises for n1, ..., nk.  The names, and these premises at their code terms *)
  fun names f =
    let
      fun strip f = case f of EInject (HP (TpFora _)) => strip (#2 (dest_fora f)) | _ => #1 (dest_impl f)
      fun go f = case f of EInject (HP (TpConj [a,b])) => go a @ go b | _ => [#1 (pairParts (#1 (dest_in f)))]
    in go (strip f) end
  fun atNames f = #2 (dest_impl (concl (allE (Ident Fau f) (map (codeTermOf o nameTermFact) (names f)))))
  (* the premises that the premise f consists of: closed formulas and predicates *)
  fun leaves f = case f of
      EInject (HP (TpConj [a,b])) => leaves a @ leaves b
    | EInject (HP (TpFora _)) => leaves (atNames f)
    | _ => [f]
  (* f from its leaves: leaf p is a proof of the leaf p. A set has one code term, so n1, ..., nk are the ones that nameTermFact gives. *)
  fun build leaf f = case f of
      EInject (HP (TpConj [a,b])) => both (build leaf a) (build leaf b)
    | EInject (HP (TpFora _)) =>
        let
          val known = map nameTermFact (names f)
          val gl = gl_of (leaf (hd (leaves f)))
          fun at' ns = dest_impl (concl (allE (Ident Fau f) ns))
          fun letters f ns k = case f of
              EInject (HP (TpFora _)) => let val (v,g) = dest_fora f in generalize v (fn n => letters g (n :: ns) k) end
            | _ => k (List.rev ns)
        in letters f [] (fn ns => suppose gl (#1 (at' ns)) (fn h =>
            let
              val same = ListPair.map (fn (m,k) => sameTerm m (at k h)) (ClosureKit.splitAnd (length known) h,known)
              (* done: the code terms in place of the first letters *)
              fun back done [] = at (build leaf (#2 (at' (List.rev done)))) h
                | back done (e :: es) = rw (eqSym e) (#2 (at' (List.rev done @ List.drop (ns,length done)))) (back (sideOf e :: done) es)
            in back [] same end)) end
    | _ => leaf f
  fun certainly f = case f of EInject (HP (TpSymbol (symbol,_,vals))) => (symbol,arguments vals) | _ => err "a premise of another form"
  fun isProvable f = #1 (certainly f) = "Provable"
  fun premisesOf f = rhsOf (unf (certOf (#1 (certainly f))) (#2 (certainly f)))

  (* the predicates in DerivesClosure(W), each one after those that it consists of, and the closed formulas *)
  val W = vari "W"
  val (predicates,codes) =
    let
      fun add x l = if List.exists (fn y => y = x) l then l else l @ [x]
      fun visit (f,(ps,cs)) =
        if isProvable f then (ps,add (List.nth (#2 (certainly f),1)) cs)
        else if List.exists (fn g => g = f) ps then (ps,cs) else let val (ps,cs) = List.foldl visit (ps,cs) (leaves (premisesOf f)) in (add f ps,cs) end
    in visit (derivesClosure (EVar W),([],[])) end
  val stepTheorems = numbered "lem_inside_step_" (map (fn f =>
    let
      val iff = unf (certOf (#1 (certainly f))) (#2 (certainly f)) val given = leaves (rhsOf iff)
      fun go gl [] = bwd iff (build (fn p => hyp gl p) (rhsOf iff)) | go gl (p :: ps) = impI (go (p :: gl) ps)
    in allI W (go [] given) end) predicates)
  val codeTheorems = numbered "lem_inside_code_" (map (fn c =>
    let val eq = writtenOut c
    in allI W (suppose [] (provable (EVar W,sideOf eq)) (fn h => rw (eqSym eq) (provable (EVar W,c)) h)) end) codes)
  (* the pairs of the empty set and the tags with their code terms; the other rule is that for pairs *)
  val basePairs = List.mapPartial (fn {letters = 0,result,...} => SOME (result []) | _ => NONE) codeTermRules
end
end;
