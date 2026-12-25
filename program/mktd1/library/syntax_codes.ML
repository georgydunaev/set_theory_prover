(* Codes of syntax in V_omega, GitLab #8263 (plan 10, step 2).

   The codes are those of the Enc equations (rule EncAx, mktd1/kernel/06_definitions.ML): a code is the
   Kuratowski pair <tag, arguments>, the tag is a numeral set0, set1, ..., a list is a nested pair ending in the empty set, and a
   name is the list of its bits, 8 for each character.

   V_omega contains the empty set and every numeral and is closed under successor and Kuratowski pairs.
   VariableCodes, TermCodes and FormulaCodes: the last two are defined together with the class
   ArgumentCodes of the lists of terms, as the least classes closed under the formation steps
   (SyntaxClosed).  [WHY] Least classes, not a recursion on omega: the induction principle is then the
   definition itself, and closure needs no bound on the depth of a code.
   [WHY] A symbol step takes any name and any list of terms.  Which symbols have a definition, with which number of
   arguments, belongs to the axioms of T and so to Prf_T (step 3).
   Unique reading is lem_kuratowski_pair_injective with lem_kuratowski_pair_not_empty and, for two tags,
   lem_member_not_equal at memberOfNumeral.  [WHY] No theorem says at once that all tags differ: it would be one
   conjunction over all pairs of tags (#8536). *)
structure SyntaxCodeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit
in
  (* V_omega, the class of hereditarily finite sets. It is no class-universe (thm_hf_not_class_universe). *)
  val hf = EInject (CHValOf (eVStageGraph, om))
  fun kpair (a,b) = COPairKuratowski (a,b)
  fun num k = set_numeral (IntInf.fromInt k)                                             (* k is a place in numeral_certs *)
  val omegaClosed = fwd (freshAll (Thm.KernelDef def_inductive_class_cert [vX,va]) [om]) thm_3_59_omega_inductive
  val successorDef = Thm.KernelDef def_successor_cert [va]
  fun toSuccessor a goal th = rw (eqSym (freshAll successorDef [a])) goal th             (* a u {a} becomes Succ(a) in goal *)
  val lem_member_of_successor = DefGen.verify "lem_member_of_successor"
    (allI va (impI (toSuccessor (EVar va) (In (EVar va) (ord_succ_of (EVar va))) (selfInSucc (Ident Fau (Set (EVar va)))))))
  val lem_member_in_successor = DefGen.verify "lem_member_in_successor"
    (allI vb (allI va (impI (toSuccessor (EVar va) (In (EVar vb) (ord_succ_of (EVar va)))
      (oldInSucc (Ident Fau (In (EVar vb) (EVar va))))))))
  fun selfInSuccessor s = use (freshAll lem_member_of_successor [valOf (setPart (concl s))]) s         (* a set ==> a in Succ(a) *)
  fun oldInSuccessor m = let val (x,a) = dest_in (concl m) in use (freshAll lem_member_in_successor [x,a]) m end
  fun succIn m = use (allE (andE2 omegaClosed) [#1 (dest_in (concl m))]) m               (* n in omega ==> succ n in omega *)
  (* th says goal with the right side of the definition of setk instead of setk *)
  fun toNumeral k goal th = rw (eqSym (Thm.KernelDef (List.nth (numeral_certs,k)) [])) goal th
  fun numeralInOmega k = toNumeral k (In (num k) om) (if k = 0 then andE1 omegaClosed else succIn (numeralInOmega (k - 1)))
  (* |- seti in setk, for i < k *)
  fun memberOfNumeral i k = toNumeral k (In (num i) (num k))
    (if i = k - 1 then selfInSuccessor (in_set (numeralInOmega i)) else oldInSuccessor (memberOfNumeral i (k - 1)))
  fun classConstant name = EInject (HC (CpSymbol (name,false,[])))
  val nameCodes = classConstant "NameCodes"
  val variableCodes = classConstant "VariableCodes"
  val termCodes = classConstant "TermCodes"
  val formulaCodes = classConstant "FormulaCodes"
  val argumentCodes = classConstant "ArgumentCodes"
  (* the codes <b,n> with a bit b and n in N *)
  fun oneBitLonger n = EInject (HC (CpSymbol ("OneBitLonger",false,[lo n])))
  fun nameClosed n = EInject (HP (TpSymbol ("isNameClosed",false,[lo n])))
  fun syntaxClosed (t,f,l) = EInject (HP (TpSymbol ("SyntaxClosed",false,[lo t,lo f,lo l])))

  (* A formation step: for all codes of the sorts in domain, the shape filled with them has the sort result. *)
  datatype sort = Term | Formula | Arguments | Name | Var
  datatype shape = Part of int | Tag of int | Empty | Pair of shape * shape
  type step = {domain: sort list, shape: shape, result: sort}
  fun fill parts (Part i) = List.nth (parts,i)
    | fill _ (Tag k) = num k
    | fill _ Empty = emp
    | fill parts (Pair (a,b)) = kpair (fill parts a,fill parts b)
  fun conjAll [] = err "empty conjunction"
    | conjAll [p] = p
    | conjAll (p :: ps) = And p (conjAll ps)
  fun stepFormula classOf names {domain,shape,result} =
    let
      val vs = List.take (names,length domain)
      val conclusion = In (fill (map EVar vs) shape) (classOf result)
      val body = if null vs then conclusion
        else Impl (conjAll (ListPair.map (fn (v,s) => In (EVar v) (classOf s)) (vs,domain))) conclusion
    in List.foldr (fn (v,f) => Fa v f) body vs end

  (* the tag of a former is its place in enc_formers, as in EncAx *)
  fun tagOf former =
    let fun at (_,[]) = err ("no former " ^ former) | at (k,f :: fs) = if f = former then k else at (k + 1,fs)
    in at (0,enc_formers) end
  local
    fun parts n = List.foldr Pair (Part (n - 1)) (List.tabulate (n - 1,Part))
    fun step result (former,domain) =
      {domain = domain, shape = Pair (Tag (tagOf former),if null domain then Empty else parts (length domain)), result = result}
    (* let and explicit substitution take a term or a formula as value *)
    fun binding former body = [(former,[Var,Term,body]),(former,[Var,Formula,body])]
  in
    val formulaSteps = map (step Formula)
      ([("bot",[]),("top",[]),("neg",[Formula])]
       @ map (fn former => (former,[Formula,Formula])) ["impl","and","or","iff"]
       @ [("in",[Term,Term]),("formula_variable",[Name]),("forall",[Var,Formula]),("exists",[Var,Formula]),
          ("predicate",[Name,Arguments]),("formula_binder",[Name,Var,Formula]),("formula_conditional",[Formula,Formula,Formula])]
       @ binding "formula_substitution" Formula @ binding "formula_let" Formula)
    val termSteps = map (step Term)
      ([("variable",[Name]),("comprehension",[Var,Formula]),("set_epsilon",[Var,Formula]),("class_epsilon",[Var,Formula]),
        ("operator",[Name,Arguments]),("class_binder",[Name,Var,Formula]),("class_conditional",[Formula,Term,Term])]
       @ binding "class_substitution" Term @ binding "class_let" Term)
    val argumentSteps =
      [{domain = [], shape = Empty, result = Arguments},
       {domain = [Term,Arguments], shape = Pair (Part 0,Part 1), result = Arguments}]
    val syntaxSteps : step list = formulaSteps @ termSteps @ argumentSteps
    val _ = List.app (fn former =>
      if List.exists (fn {shape = Pair (Tag k,_),...} => k = tagOf former | _ => false) syntaxSteps then ()
      else err ("the former " ^ former ^ " of EncAx has no formation step")) enc_formers
    val variableShape = Pair (Tag (tagOf "variable"),Part 0)
    fun variableCode n = fill [n] variableShape
  end
  fun sortClass (t,_,_) Term = t
    | sortClass (_,f,_) Formula = f
    | sortClass (_,_,l) Arguments = l
    | sortClass _ Name = nameCodes
    | sortClass _ Var = variableCodes
  val leastClasses = (termCodes,formulaCodes,argumentCodes)
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit
  fun longer 0 N = N | longer k N = oneBitLonger (longer (k - 1) N)
in
  val def_one_bit_longer_cert = KernelDefinitions.new_class_definition {
    name = "def_one_bit_longer", params = [vN], extra_bound = [vz,vb,vn],
    lhs = fn [N] => oneBitLonger N | _ => err "OneBitLonger arity",
    rhs = fn [N] => (fn [z,b,n] => CKappa (ClassBound z (Ex b (Ex n
        (And (And (In (EVar b) (num 2)) (In (EVar n) N)) (Eq (EVar z) (kpair (EVar b,EVar n)))))))
      | _ => err "OneBitLonger binders") | _ => err "OneBitLonger argument"
  }
  (* a character has 8 bits *)
  val def_name_closed_cert = KernelDefinitions.new_pred_definition {
    name = "def_name_closed", params = [vN], extra_bound = [],
    lhs = fn [N] => nameClosed N | _ => err "isNameClosed arity",
    rhs = fn [N] => (fn _ => And (In emp N) (Sub (longer 8 N) N)) | _ => err "isNameClosed argument"
  }
  val def_name_codes_cert = KernelDefinitions.new_class_definition {
    name = "def_name_codes", params = [], extra_bound = [vn,vN],
    lhs = fn [] => nameCodes | _ => err "NameCodes arity",
    rhs = fn [] => (fn [n,N] => CKappa (ClassBound n (Fa N (Impl (nameClosed (EVar N)) (In (EVar n) (EVar N)))))
      | _ => err "NameCodes binders") | _ => err "NameCodes argument"
  }
  val def_variable_codes_cert = KernelDefinitions.new_class_definition {
    name = "def_variable_codes", params = [], extra_bound = [vx,vn],
    lhs = fn [] => variableCodes | _ => err "VariableCodes arity",
    rhs = fn [] => (fn [x,n] => CKappa (ClassBound x
        (Ex n (And (In (EVar n) nameCodes) (Eq (EVar x) (variableCode (EVar n))))))
      | _ => err "VariableCodes binders") | _ => err "VariableCodes argument"
  }
  val def_syntax_closed_cert = KernelDefinitions.new_pred_definition {
    name = "def_syntax_closed", params = [vT,vF,vL], extra_bound = [va,vb,vd],
    lhs = fn [T,F,L] => syntaxClosed (T,F,L) | _ => err "SyntaxClosed arity",
    rhs = fn [T,F,L] => (fn names => conjAll (map (stepFormula (sortClass (T,F,L)) names) syntaxSteps))
      | _ => err "SyntaxClosed arguments"
  }
  fun leastSyntaxClass (name,symbol,sort) = KernelDefinitions.new_class_definition {
    name = name, params = [], extra_bound = [vx,vT,vF,vL],
    lhs = fn [] => symbol | _ => err (name ^ ": arity"),
    rhs = fn [] => (fn [x,T,F,L] =>
        let val classes = (EVar T,EVar F,EVar L)
        in CKappa (ClassBound x (Fa T (Fa F (Fa L (Impl (syntaxClosed classes) (In (EVar x) (sortClass classes sort))))))) end
      | _ => err (name ^ ": binders")) | _ => err (name ^ ": argument")
  }
  val def_term_codes_cert = leastSyntaxClass ("def_term_codes",termCodes,Term)
  val def_formula_codes_cert = leastSyntaxClass ("def_formula_codes",formulaCodes,Formula)
  val def_argument_codes_cert = leastSyntaxClass ("def_argument_codes",argumentCodes,Arguments)
end;

(* ---- V_omega ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit VonNeumannStageKit OrdinalIterationKit StageMemberKit SyntaxCodeKit
  val subject = OrdinalArithmeticKit.subject
  val omOn = OrdinalArithmeticKit.omOn
  fun onOf nIn = inOn nIn (at omOn nIn)
  (* m : x in V_omega ==> k (n in omega) (x c= V(n)) *)
  fun bounded m k = leave omOn m (fn _ => k)
  (* n in omega, x c= V(n), x set ==> x in V(succ n) *)
  fun nextStage nIn sub setX = enter (onOf (succIn nIn)) (selfInSuccessor (in_set nIn)) sub setX
  fun intoHf nIn sub setX = enter omOn nIn sub setX
  (* one stage for two members *)
  fun common ma mb k =
    bounded ma (fn nIn => fn subA =>
      bounded (at mb subA) (fn mIn => fn subB =>
        let val nIn = at nIn subB and subA = at subA subB
            val onN = onOf nIn and onM = onOf mIn
        in byCases (trichotomy onN onM)
             (fn lt => k (at mIn lt) (subTrans (at subA lt) (monotone (at onN lt) (at onM lt) (inside lt (at onM lt)))) (at subB lt))
             (fn e => k (at mIn e) (subTrans (at subA e) (monotone (at onN e) (at onM e) (eq_sub1 e))) (at subB e))
             (fn gt => k (at nIn gt) (at subA gt) (subTrans (at subB gt) (monotone (at onM gt) (at onN gt) (inside gt (at onN gt)))))
        end))
  fun pairSet sa sb =
    let val (a,b) = (valOf (setPart (concl sa)),valOf (setPart (concl sb)))
    in andE1 (use (freshAll (Mktd1Reader.theorem "thm_unordered_set_pair") [a,b]) (both sa sb)) end
  (* the members of {a,b} are a and b: from a in K and b in K to {a,b} c= K *)
  fun pairSub ma mb =
    let val (a,K) = dest_in (concl ma) and (b,_) = dest_in (concl mb)
        val g = OrdinalArithmeticKit.longest [ma,mb]
        val v = DefGen.fresh_var ()
        val m = hyp (In (EVar v) (up (a,b)) :: g) (In (EVar v) (up (a,b)))
        val either = use (freshAll (Mktd1Reader.theorem "lem_upair_member_cases") [a,b,EVar v]) m
        fun case_ x mx = let val h = Eq (EVar v) x and gh = Eq (EVar v) x :: gl_of m
                         in rw (eqSym (hyp gh h)) (In (EVar v) K) (lift gh mx) end
    in subI (up (a,b)) K v (orE either (case_ a ma) (case_ b mb)) end
  fun upairIn ma mb =
    common ma mb (fn pIn => fn subA => fn subB =>
      let val sa = at (in_set ma) subA and sb = at (in_set mb) subB
      in intoHf (succIn (at pIn subB)) (pairSub (nextStage pIn subA sa) (nextStage pIn subB sb)) (pairSet sa sb) end)
  fun kpairFrom build (a,b) goal = rw (eqSym (unf def_kuratowski_pair_cert [a,b])) goal build
in
  val thm_omega_sub_hf = DefGen.verify "thm_omega_sub_hf" (use (freshAll lem_ordinal_sub_stage [om]) omOn)

  val thm_hf_empty_member = DefGen.verify "thm_hf_empty_member" (into thm_omega_sub_hf (andE1 omegaClosed))

  val thm_hf_succ_closed = law1 "thm_hf_succ_closed" va (fn a => suppose [] (In a hf) (fn ma =>
    bounded ma (fn nIn => fn sub =>
      let val onS = onOf (succIn nIn)
          val nIn = at nIn sub and sa = at (in_set ma) sub
          val old = monotone (at (onOf nIn) sub) (at onS sub) (at (inside (selfInSuccessor (in_set nIn)) (at onS nIn)) sub)
          val self = nextStage nIn sub sa
          val v = DefGen.fresh_var ()
          val m = hyp (In (EVar v) (succ a) :: gl_of sub) (In (EVar v) (succ a))
          val S = stage (ord_succ_of (subject nIn))
          val whole = subI (succ a) S v (succCases a m (fn l => into old (into sub l))
                        (fn e => rw (eqSym e) (In (EVar v) S) (at self e)))
      in toSuccessor a (In (ord_succ_of a) hf) (intoHf (succIn nIn) whole (hereditary whole (stageSet (at onS sub)))) end)))

  val thm_hf_kuratowski_pair_closed = law2 "thm_hf_kuratowski_pair_closed" (va,vb) (fn a => fn b =>
    suppose [] (And (In a hf) (In b hf)) (fn h =>
      kpairFrom (upairIn (upairIn (andE1 h) (andE1 h)) (upairIn (andE1 h) (andE2 h))) (a,b) (In (kpair (a,b)) hf)))

  val lem_kuratowski_pair_set = law2 "lem_kuratowski_pair_set" (va,vb) (fn a => fn b =>
    suppose [] (And (Set a) (Set b)) (fn h =>
      kpairFrom (pairSet (pairSet (andE1 h) (andE1 h)) (pairSet (andE1 h) (andE2 h))) (a,b) (Set (kpair (a,b)))))

  (* a list with a member is not the empty list *)
  val lem_kuratowski_pair_not_empty = law2 "lem_kuratowski_pair_not_empty" (va,vb) (fn a => fn b =>
    suppose [] (Set a) (fn sa =>
      let val first = up (a,a)
          val m = use (freshAll (Mktd1Reader.theorem "lem_upair_member_left") [first,up (a,b)]) (pairSet sa sa)
          val m = kpairFrom m (a,b) (In first (kpair (a,b)))
          val h = Eq (kpair (a,b)) emp
          val g = h :: gl_of m
      in negI (negE (lift g (allE thm_not_in_emptyset [first])) (rw (hyp g h) (In first emp) (lift g m))) end))

  (* a member differs from the set that contains it, so smaller numerals differ from larger ones *)
  val lem_member_not_equal = law2 "lem_member_not_equal" (va,vb) (fn a => fn b =>
    suppose [] (In a b) (fn m =>
      let val h = Eq a b val g = h :: gl_of m
      in negI (absurdSelf (rw (hyp g h) (In b b) (lift g m))) end))
end;

(* ---- isNameClosed(N): a name n in N with 8 more bits is in N ---- *)
structure NameClosureKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit VonNeumannStageKit SyntaxCodeKit
  val pairSet = EqSubst.freshen lem_kuratowski_pair_set
  fun subjectOf m = #1 (dest_in (concl m))
  fun argument closed = case concl closed of
      EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass N))]))) => N | _ => err "isNameClosed"
  (* b in 2, n in M ==> <b,n> in OneBitLonger(M) *)
  fun longerI (b,n) =
    let val (vb,vn) = (subjectOf b,subjectOf n) val M = #2 (dest_in (concl n))
        val z = kpair (vb,vn)
        val rule = elem def_one_bit_longer_cert [M] z
        val body = #2 (conj (rhsOf rule))
        val (v,inner) = dest_ex body
        val atB = case Truth_Expression_subst (lo vb) Nat.zero v inner of SOME f => f | NONE => err "longerI"
        val setZ = use (allE pairSet [vb,vn]) (both (in_set b) (in_set n))
    in bwd rule (andI setZ (exI body vb (exI atB vn (andI (both b n) (eqRefl (gl_of setZ) z))))) end
in
  (* isNameClosed(N) from  empty in N  and  k [n in N,b1 in 2,...,b8 in 2] : the longer name in N *)
  fun nameClosedI gl N zero k =
    let
      val rule = unf def_name_closed_cert [N]
      val (L,_) = dest_sub (#2 (conj (rhsOf rule)))
      val v = DefGen.fresh_var ()
      (* m : t in OneBitLonger^i(N), the facts for the bits before it ==> t with these bits in front is in N *)
      fun peel 0 m bits = k (at' m m :: rev (map (at' m) bits))
        | peel i m bits =
            let val M = case #2 (dest_in (concl m)) of
                    EInject (HC (CpSymbol (_,_,[EInject (HLO (VClass M))]))) => M | _ => err "nameClosedI"
                fun front t = List.foldl (fn (b,r) => kpair (subjectOf b,r)) t bits
            in choose (andE2 (fwd (elem def_one_bit_longer_cert [M] (subjectOf m)) m)) (fn _ => fn ex =>
                 choose ex (fn _ => fn fact =>
                   rw (eqSym (andE2 fact)) (In (front (subjectOf m)) N)
                      (peel (i - 1) (andE2 (andE1 fact)) (andE1 (andE1 fact) :: bits)))) end
      and at' m th = lift (gl_of m) th
    in bwd rule (andI (lift gl zero) (subI L N v (peel 8 (hyp (In (EVar v) L :: gl) (In (EVar v) L)) []))) end
  (* closed : isNameClosed(N) gives  empty in N  and  [n in N,b1 in 2,...,b8 in 2] ==> the longer name in N *)
  fun nameClosedE closed =
    let val th = fwd (unf def_name_closed_cert [argument closed]) closed
    in (andE1 th, fn n :: bits => into (andE2 th) (List.foldr longerI n bits) | [] => err "nameClosedE") end
end
end;

(* ---- the classes of codes ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit VonNeumannStageKit SyntaxCodeKit NameClosureKit
  fun parts th = case concl th of EInject (HP (TpAnd _)) => andE1 th :: parts (andE2 th) | _ => [th]
  fun allAnd [] = err "allAnd" | allAnd [t] = t | allAnd (t :: ts) = both t (allAnd ts)
  fun numeralInHf k = into thm_omega_sub_hf (numeralInOmega k)
  (* the shape at the given parts is in V_omega, or is a set, when the parts are *)
  fun build pairLaw base facts shape =
    let fun go (Part i) = List.nth (facts,i)
          | go (Tag k) = base (numeralInHf k)
          | go Empty = base thm_hf_empty_member
          | go (Pair (p,q)) =
              let val a = go p and b = go q
              in use (allE pairLaw [shapeOf p,shapeOf q]) (both a b) end
        and shapeOf s = fill (map (fn f => #1 (part (concl f))) facts) s
        and part f = case f of EInject (HP (TpIn ab)) => ab | _ => (valOf (setPart f),emp)
    in go shape end
  val inHf = build (EqSubst.freshen thm_hf_kuratowski_pair_closed) (fn t => t)
  val isSet = build (EqSubst.freshen lem_kuratowski_pair_set) in_set
  (* prove a formation step at the classes classOf, from the facts x_i in classOf(domain i) *)
  fun proveStep gl names classOf ({domain,...} : step) k =
    let
      val vs = List.take (names,length domain)
      fun close th = List.foldr (fn (v,t) => allI v t) th vs
    in
      if null vs then k []
      else close (suppose gl (conjAll (ListPair.map (fn (v,s) => In (EVar v) (classOf s)) (vs,domain))) (fn h => k (parts h)))
    end
  fun stepAt th facts =
    if null facts then th
    else use (allE (at th (hd facts)) (map (fn f => #1 (dest_in (concl f))) facts)) (allAnd facts)

  val nameShape = List.foldr (fn (i,r) => Pair (Part i,r)) (Part 0) (List.tabulate (8,fn i => i + 1))
  (* n in NameCodes, isNameClosed(N) ==> n in N *)
  fun leaveNames m closed =
    let val (n,_) = dest_in (concl m) and N = (case concl closed of
                EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass N))]))) => N | _ => err "isNameClosed")
    in use (allE (andE2 (fwd (elem def_name_codes_cert [] n) m)) [N]) (at closed m) end
  fun setsOf facts = map in_set facts
  val names3 = [va,vb,vd]
  (* the bits 0 and 1 are members of 2, a member of omega *)
  val bitSub = inside (numeralInOmega 2) OrdinalArithmeticKit.omOn
  val numeralSub = thm_omega_sub_hf
in
  val thm_name_codes_closed = DefGen.verify "thm_name_codes_closed"
    (let
       fun least gl setX k = (* the element is in every closed N *)
         let val w = DefGen.fresh_var ()
             val x = valOf (setPart (concl setX))
             val all = allI vN (allE (allI w (suppose gl (nameClosed (EVar w)) k)) [EVar vN])
         in bwd (elem def_name_codes_cert [] x) (andI (lift gl setX) all) end
     in nameClosedI [] nameCodes
          (least [] (in_set thm_hf_empty_member) (fn c => #1 (nameClosedE c)))
          (fn facts => least (gl_of (hd facts)) (isSet (setsOf facts) nameShape)
             (fn c => #2 (nameClosedE c) (leaveNames (at (hd facts) c) c :: map (fn f => at f c) (tl facts)))) end)

  val thm_name_codes_induction = law1 "thm_name_codes_induction" vN (fn N =>
    suppose [] (nameClosed N) (fn c =>
      let val v = DefGen.fresh_var ()
      in subI nameCodes N v (leaveNames (hyp (In (EVar v) nameCodes :: gl_of c) (In (EVar v) nameCodes)) c) end))

  val lem_name_codes_in_hf = DefGen.verify "lem_name_codes_in_hf"
    (use (freshAll thm_name_codes_induction [hf])
       (nameClosedI [] hf thm_hf_empty_member (fn facts =>
          inHf (hd facts :: map (fn b => into numeralSub (into bitSub b)) (tl facts)) nameShape)))

  (* n in NameCodes ==> the code of the variable named n is in VariableCodes *)
  val lem_variable_code = law1 "lem_variable_code" vn (fn n =>
    suppose [] (In n nameCodes) (fn m =>
      let val c = variableCode n
          val rule = elem def_variable_codes_cert [] c
          val ex = #2 (conj (rhsOf rule))
      in bwd rule (andI (isSet [in_set m] variableShape) (exI ex n (andI m (eqRefl (gl_of m) c)))) end))

  val lem_variable_codes_in_hf = DefGen.verify "lem_variable_codes_in_hf"
    (let val v = DefGen.fresh_var ()
         val m = Ident Fau (In (EVar v) variableCodes)
     in subI variableCodes hf v
          (choose (andE2 (fwd (elem def_variable_codes_cert [] (EVar v)) m)) (fn _ => fn fact =>
             rw (eqSym (andE2 fact)) (In (EVar v) hf)
                (inHf [into lem_name_codes_in_hf (andE1 fact)] variableShape))) end)

  (* SyntaxClosed holds of the three least classes, so each formation step gives a code *)
  val thm_syntax_codes_closed = DefGen.verify "thm_syntax_codes_closed"
    (let
       val (T,F,L) = leastClasses
       fun certOf Term = def_term_codes_cert | certOf Formula = def_formula_codes_cert
         | certOf Arguments = def_argument_codes_cert | certOf _ = err "least class"
       fun leaveSort Name _ c m = at m c
         | leaveSort Var _ c m = at m c
         | leaveSort sort (T,F,L) c m =
             use (allE (andE2 (fwd (elem (certOf sort) [] (#1 (dest_in (concl m)))) (at m c))) [T,F,L]) c
       fun prove (i,st as {domain,shape,result} : step) =
         proveStep [] names3 (sortClass leastClasses) st (fn facts =>
           let
             val gl = if null facts then [] else gl_of (hd facts)
             val setX = isSet (setsOf facts) shape
             val x = valOf (setPart (concl setX))
             val (tv,fv,lv) = (DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var ())
             val classes = (EVar tv,EVar fv,EVar lv)
             val inside = suppose gl (syntaxClosed classes) (fn c =>
               stepAt (List.nth (parts (fwd (unf def_syntax_closed_cert [EVar tv,EVar fv,EVar lv]) c),i))
                      (ListPair.map (fn (s,m) => leaveSort s classes c m) (domain,facts)))
             val all = allI vT (allI vF (allI vL
                         (allE (allI tv (allI fv (allI lv inside))) [EVar vT,EVar vF,EVar vL])))
           in bwd (elem (certOf result) [] x) (andI (lift gl setX) all) end)
       val numbered = ListPair.zip (List.tabulate (length syntaxSteps,fn i => i),syntaxSteps)
     in bwd (unf def_syntax_closed_cert [T,F,L]) (allAnd (map prove numbered)) end)

  (* induction on codes: classes closed under the formation steps contain the codes *)
  val thm_syntax_code_induction = law3 "thm_syntax_code_induction" (vT,vF,vL) (fn T => fn F => fn L =>
    suppose [] (syntaxClosed (T,F,L)) (fn c =>
      let fun sub (cert,least,target) =
            let val v = DefGen.fresh_var ()
                val m = hyp (In (EVar v) least :: gl_of c) (In (EVar v) least)
            in subI least target v (use (allE (andE2 (fwd (elem cert [] (EVar v)) m)) [T,F,L]) (at c m)) end
      in andI (andI (sub (def_term_codes_cert,termCodes,T)) (sub (def_formula_codes_cert,formulaCodes,F)))
              (sub (def_argument_codes_cert,argumentCodes,L)) end))

  val thm_syntax_codes_in_hf = DefGen.verify "thm_syntax_codes_in_hf"
    (let
       val classes = (hf,hf,hf)
       fun raise_ Name m = into lem_name_codes_in_hf m
         | raise_ Var m = into lem_variable_codes_in_hf m
         | raise_ _ m = m
       fun prove (st as {domain,shape,...} : step) =
         proveStep [] names3 (sortClass classes) st (fn facts => inHf (ListPair.map (fn (s,m) => raise_ s m) (domain,facts)) shape)
     in use (freshAll thm_syntax_code_induction [hf,hf,hf])
          (bwd (unf def_syntax_closed_cert [hf,hf,hf]) (allAnd (map prove syntaxSteps))) end)
end;

(* [WHY] Prov_T is to be a formula of T, so the facts about codes must hold in T: InT refuses a proof that uses
   Omnis, Credo or an axiom of F only. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_omega_sub_hf,thm_hf_empty_member,thm_hf_succ_closed,thm_hf_kuratowski_pair_closed,
   lem_kuratowski_pair_not_empty,Mktd1Reader.theorem "lem_kuratowski_pair_injective",
   thm_name_codes_closed,thm_name_codes_induction,lem_variable_code,lem_variable_codes_in_hf,
   thm_syntax_codes_closed,thm_syntax_code_induction,thm_syntax_codes_in_hf];

fun one_bit_longer_def_entry_fm () = KernelDefinitions.def_formula def_one_bit_longer_cert;
fun name_closed_def_entry_fm () = KernelDefinitions.def_formula def_name_closed_cert;
fun name_codes_def_entry_fm () = KernelDefinitions.def_formula def_name_codes_cert;
fun variable_codes_def_entry_fm () = KernelDefinitions.def_formula def_variable_codes_cert;
fun syntax_closed_def_entry_fm () = KernelDefinitions.def_formula def_syntax_closed_cert;
fun term_codes_def_entry_fm () = KernelDefinitions.def_formula def_term_codes_cert;
fun formula_codes_def_entry_fm () = KernelDefinitions.def_formula def_formula_codes_cert;
fun argument_codes_def_entry_fm () = KernelDefinitions.def_formula def_argument_codes_cert;
