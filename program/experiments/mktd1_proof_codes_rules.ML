(* Rules for codes that are constants.

   A rule of SyntaxProofRuleKit speaks of written codes,  p in F /\ q in F --> <impl,<p,q>> in F.  Its named form has a letter for each written
   code and the equation of the letter as a premise,  c = <impl,<p,q>> /\ p in F /\ q in F --> c in F.
   [WHY] A constant for a code has such an equation as its definition. With the written form each use rewrites the constants into their
   definitions and back, about 400 nodes for each use of a rule; the named form is used with one instance and one detachment, and no rewriting. *)
structure SyntaxNamedCodeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
  fun no s = err ("SyntaxNamedCodeKit: " ^ s)
  (* the shape and the sorts of the code with this tag; NONE for a pair that is a list or a context *)
  fun stepAt t = List.find (fn {shape = SyntaxCodeKit.Pair (SyntaxCodeKit.Tag k,_),...} => SyntaxCodeKit.num k = t | _ => false) SyntaxCodeKit.syntaxSteps
in
  (* th, with its conclusion changed to goal, which differs from it only by the definitions of constants;
     definitionOf t: for a constant or a letter t the equation  t = written code  and the written code *)
  fun adapt definitionOf goal th =
    if concl th = goal then th else
    let
      fun term context t u th =
        if t = u then th else
        case (definitionOf t,definitionOf u) of
          (SOME (e,raw),NONE) => term context raw u (rw (at e th) (context raw) th)
        | (_,SOME (e,raw)) => let val th = term context t raw th in rw (eqSym (at e th)) (context u) th end
        | (NONE,NONE) =>
            (case (t,u) of
               (EInject h,EInject k) =>
                 (case (destCHOPair h,destCHOPair k,h,k) of
                    (SOME (a,b),SOME (c,d),_,_) => term (fn z => context (pr (c,z))) b d (term (fn z => context (pr (z,b))) a c th)
                  | (_,_,HC (CpSymbol (s,i,vals)),HC (CpSymbol (_,_,vals'))) =>
                      arguments (fn vs => context (EInject (HC (CpSymbol (s,i,vs))))) [] vals vals' th
                  | _ => no "two codes that differ")
             | _ => no "two codes that differ")
      and arguments context done (v :: vs) (w :: ws) th = (case (v,w) of
            (EInject (HLO (VClass t)),EInject (HLO (VClass u))) =>
              arguments context (done @ [w]) vs ws (term (fn z => context (done @ [lo z] @ vs)) t u th)
          | _ => no "two codes that differ")
        | arguments _ _ _ _ th = th
      fun formula context f g th = case (f,g) of
          (EInject (HP (TpIn (t,K))),EInject (HP (TpIn (u,L)))) => term (fn z => context (In u z)) K L (term (fn z => context (In z K)) t u th)
        | (EInject (HP (TpNeg f)),EInject (HP (TpNeg g))) => formula (context o Neg) f g th
        | (EInject (HP (TpSymbol (s,i,vals))),EInject (HP (TpSymbol (_,_,vals')))) =>
            arguments (fn vs => context (EInject (HP (TpSymbol (s,i,vs))))) [] vals vals' th
        | _ => no "two statements that differ"
    in formula (fn f => f) (concl th) goal th end

  (* law: |- forall letters, names. equations /\ premises --> conclusion;  written: how many letters it has before the names *)
  type rule = {law : Thm,first : int,equations : (Class.Expression * Class.Expression) list,premises : Truth.Expression list,
               conclusion : Truth.Expression,quantified : (Variable * Truth.Expression) list}
  fun split f = case f of EInject (HP (TpConj fs)) => List.concat (map split fs) | _ => [f]
  fun strip f = case f of
      EInject (HP (TpFora _)) => let val (v,g) = dest_fora f val (l,h) = strip g in ((v,g) :: l,h) end | _ => ([],f)
  fun parts th first count =
    let val (quantified,body) = strip (concl th) val (h,c) = dest_impl body
        val hs = (case h of EInject (HP (TpConj hs)) => hs | _ => no "premises")
    in {law = th,first = first,equations = map (fn EInject (HP h) => (case eqParts (EInject (HP h)) of SOME e => e | NONE => no "an equation")
                                                 | _ => no "an equation") (List.take (hs,count)),
        premises = List.drop (hs,count),conclusion = c,quantified = quantified} : rule end
  (* the named form of the theorem th : forall letters. premises --> conclusion  (or without premises) *)
  fun named name th : rule =
    let
      val (quantified,body) = strip (concl th)
      val letters = map #1 quantified
      val (ps,c) = case body of EInject (HP (TpImpl (h,c))) => (split h,c) | _ => ([],body)
      val codes = ref ([] : (Class.Expression * Class.Expression * Variable) list)
      fun letterAt i = vari ("c" ^ Int.toString i)
      (* the letter for the written code t. The outer code is entered first, so that its equation gives the values of the inner letters. *)
      fun letter t = case List.find (fn (u,_,_) => u = t) (!codes) of
          SOME (_,_,v) => EVar v
        | NONE =>
            let val v = letterAt (length (!codes) + 1)
                val _ = codes := !codes @ [(t,t,v)]
                val short = inner t
            in codes := map (fn (u,r,w) => if u = t then (u,short,w) else (u,r,w)) (!codes); EVar v end
      (* a name is not a pair; the code of a bound variable is a part of the code of its binder *)
      and inner t = case t of
          EInject h => (case destCHOPair h of
              SOME (a,b) =>
                (case stepAt a of
                   NONE => pr (component a,component b)
                 | SOME (st as {domain,...}) =>
                     let fun walk (SyntaxCodeKit.Part i,t) = if List.nth (domain,i) = SyntaxCodeKit.Var then t else component t
                           | walk (SyntaxCodeKit.Pair (a,b),t as EInject h) =
                               (case destCHOPair h of SOME (c,d) => pr (walk (a,c),walk (b,d)) | NONE => t)
                           | walk (_,t) = t
                     in if SyntaxRelationKit.isVariable st then t else walk (SyntaxRelationKit.byName st,t) end)
            | NONE => t)
        | _ => t
      and component t = case t of EInject _ => if t = emp then t else letter t | _ => t
      fun place t = case t of
          EInject h => (case (destCHOPair h,h) of
              (SOME _,_) => letter t
            | (_,HC (CpSymbol (s,i,vals))) => EInject (HC (CpSymbol (s,i,map argument vals)))
            | _ => t)
        | _ => t
      and argument v = case v of EInject (HLO (VClass t)) => lo (place t) | _ => v
      (* a pair of codes in a class of pairs stays a pair *)
      fun formula f = case f of
          EInject (HP (TpIn (t as EInject h,K as EInject (HC (CpSymbol (_,_,_ :: _)))))) =>
            (case destCHOPair h of SOME (a,b) => In (if paired K then pr (place a,place b) else letter t) (place K) | NONE => In t (place K))
        | EInject (HP (TpIn (t,K))) => In (place t) (place K)
        | EInject (HP (TpNeg f)) => Neg (formula f)
        | EInject (HP (TpSymbol (s,i,vals))) => EInject (HP (TpSymbol (s,i,map argument vals)))
        | _ => no "a premise of another form"
      and paired K = case K of
          EInject (HC (CpSymbol (s,_,_))) => List.exists (fn z => z = s) ["SubstitutionPairs","DerivableSequents"] | _ => false
      val c' = formula c val ps' = map formula ps
      val equations = map (fn (_,r,v) => (EVar v,r)) (!codes)
      val names = map (fn (_,_,v) => v) (!codes)
      val hypotheses = map (fn (a,b) => Eq a b) equations @ ps'
      val k = length letters
      val _ = if null hypotheses then no "a rule without premises" else ()
      val hypothesis = EInject (HP (TpConj hypotheses))
      val th' = law name (letters @ names) (fn ts =>
        let
          val vs = ListPair.map (fn (v,t) => (v,t)) (letters @ names,ts)
          fun at' f = List.foldl (fn ((v,t),f) => case Truth_Expression_subst (lo t) Nat.zero v f of SOME g => g | NONE => no "an instance") f vs
        in suppose [] (at' hypothesis) (fn h =>
             let
               val facts = List.tabulate (length hypotheses,fn i => conjE (i + 1) h)
               val eqs = map (fn e => let val (a,b) = dest_eq (concl e) in (a,(e,b)) end) (List.take (facts,length equations))
               val instance = allE th (List.take (ts,k))
               fun definitionOf t = Option.map #2 (List.find (fn (a,_) => a = t) eqs)
               fun premises [f] g = adapt definitionOf g f
                 | premises (f :: fs) (EInject (HP (TpConj [a,b]))) = andI (adapt definitionOf a f) (premises fs b)
                 | premises _ _ = no "premises"
               val result = if null ps then at instance h else
                 let val (p,_) = dest_impl (concl instance) in use instance (premises (List.drop (facts,length equations)) p) end
             in adapt definitionOf (at' c') result end) end)
    in parts th' k (length equations) end
  fun nameOf th = case ThmWithPrf.prf th of Prf_id (PThm_prf nm) => nm | _ => no "a rule that is no named theorem"
  val rules = ref ([] : (string * rule) list)
  (* the named form of a named theorem, made once *)
  fun ruleOf th =
    let val nm = nameOf th in case List.find (fn (n,_) => n = nm) (!rules) of
        SOME (_,r) => r
      | NONE => let val r = named (nm ^ "_named") th in rules := (nm,r) :: !rules; r end end
  (* the rule for one value of its first letter. [WHY] D is the same in the whole translation: one instance less in each use *)
  fun specialised name t ({law,first,equations,...} : rule) : rule =
    parts (ThmWithPrf.name_theorem name (allE law [t])) (first - 1) (length equations)

  (* f with the closed term t for v; a part of f without v stays the same object.
     [WHY] The pedestal's substitution copies the whole formula. A use of a rule stores its body once for each letter, and these copies
     were seven eighths of the memory of a result. The pedestal compares the instance with its own, so this function is not trusted. *)
  local
    exception Same
    exception Other
    fun list _ [] = raise Same
      | list f (x :: xs) = (case SOME (f x) handle Same => NONE of
            SOME y => y :: (list f xs handle Same => xs) | NONE => x :: list f xs)
    fun two make f (a,b) = (case SOME (f a) handle Same => NONE of
          SOME c => make c (f b handle Same => b) | NONE => make a (f b))
  in
    fun instanceAt v t f =
      let
        fun class u = case u of
            EVar w => if w = v then t else raise Same
          | EInject (HC (CpSymbol (s,i,vals))) => EInject (HC (CpSymbol (s,i,list value vals)))
          | _ => raise Other
        and value (EInject (HLO (VClass u))) = EInject (HLO (VClass (class u))) | value _ = raise Other
        fun formula f = case f of
            EInject (HP (TpIn (a,b))) => two In class (a,b)
          | EInject (HP (TpNeg p)) => Neg (formula p)
          | EInject (HP (TpConj ps)) => EInject (HP (TpConj (list formula ps)))
          | EInject (HP (TpImpl (p,q))) => two Impl formula (p,q)
          | EInject (HP (TpSymbol (s,i,vals))) => EInject (HP (TpSymbol (s,i,list value vals)))
          | EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (w,g))))) => EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (w,formula g)))))
          | _ => raise Other
      in formula f handle Same => f
           | Other => (case Truth_Expression_subst (lo t) Nat.zero v f of SOME g => g | NONE => no "an instance") end
  end
  (* the rule with the values ts of its letters and the facts for its premises; the values of the names are found from the goal and the facts.
     [WHY] In rules of the calculus, not with allE and use: a proof alias and a cut for each letter would double the nodes. *)
  fun apply definitionOf goal ({law,first,equations,premises,conclusion,quantified} : rule) ts facts =
    let
      val names = List.drop (map #1 quantified,first)
      val values = ref ([] : (Variable * Class.Expression) list)
      fun isName v = List.exists (fn w => w = v) names
      fun known v = List.find (fn (w,_) => w = v) (!values)
      fun term (p,t) = case (p,t) of
          (EVar v,_) => if isName v andalso not (Option.isSome (known v)) then values := (v,t) :: !values else ()
        | (EInject (HC (CpSymbol (_,_,ps))),EInject (HC (CpSymbol (_,_,ts)))) => ListPair.app argument (ps,ts)
        | (EInject h,EInject k) => (case (destCHOPair h,destCHOPair k) of
              (SOME (a,b),SOME (c,d)) => (term (a,c); term (b,d)) | _ => ())
        | _ => ()
      and argument (EInject (HLO (VClass p)),EInject (HLO (VClass t))) = term (p,t) | argument _ = ()
      fun formula (p,f) = case (p,f) of
          (EInject (HP (TpIn (a,b))),EInject (HP (TpIn (c,d)))) => (term (a,c); term (b,d))
        | (EInject (HP (TpNeg p)),EInject (HP (TpNeg f))) => formula (p,f)
        | (EInject (HP (TpSymbol (_,_,ps))),EInject (HP (TpSymbol (_,_,ts)))) => ListPair.app argument (ps,ts)
        | _ => ()
      val _ = if null equations then () else (formula (conclusion,goal); ListPair.app formula (premises,map concl facts))
      fun value v = case known v of SOME (_,t) => t | NONE => no "a name without a value"
      val definitions = map (fn (EVar v,raw) => (case definitionOf (value v) of
            SOME (e,t) => (term (raw,t); e) | NONE => no "a code that is no constant") | _ => no "an equation") equations
      val all = ts @ map value names
      (* the bodies of the quantifiers, each with the values before it *)
      fun go (f,[]) = let val (A,B) = dest_impl f val given = map concl (definitions @ facts)
              val _ = if A = EInject (HP (TpConj given)) then () else no ("a fact that is no premise of " ^ nameOf law)
            in ImplL (ConjR (definitions @ facts)) (Ident Fau B) end
        | go (f,t :: ts) =
            let val (v,body) = dest_fora f
                val g = instanceAt v t body
            in ForaL (mk_quote body) (lo t) v (go (g,ts)) end
      val th = Cut law (go (concl law,all))
    in if concl th = goal then th else no "another conclusion" end
end
end;

(* Names: that the code of a name is in NameCodes, and that two of them differ, with one lemma for each letter or half letter.
   [WHY] SyntaxCodeSubstitutionKit.namesDiffer opens both codes bit by bit, about 1200 nodes for a pair of names. Here the names "x_12" and "x_13"
   use the inequality of "12" and "13", which other pairs use too. *)
structure SyntaxNameStepKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxNameKit SyntaxRelationKit
  val (vm,vn,va,vb) = (vari "m",vari "n",vari "a",vari "b")
  val injective = EqSubst.freshen thm_dunaev_opair_injective
  val differentBits = use (freshAll lem_member_not_equal [num 0,num 1]) (memberOfNumeral 0 1)
  fun remember table (key : string) compute = case List.find (fn (k,_) => k = key) (!table) of
      SOME (_,v : Thm) => v | NONE => let val v = compute () in table := (key,v) :: !table; v end
  val lemmas = ref ([] : (string * Thm) list)
  fun lemma name compute = remember lemmas name (fn () => compute name)
  fun pairOf t = case t of EInject h => (case destCHOPair h of SOME ab => ab | NONE => err "pairOf") | _ => err "pairOf"
  (* e : Bits_j(m) = Bits_k(n)  ==>  the equation of the written codes *)
  fun opened (j,m) (k,n) e = eqTrans (eqSym (at (bitsEqual j m) e)) (eqTrans e (at (bitsEqual k n) e))
  (* the bits that are left ==> Bot, or  m = n  after the last *)
  fun along [] e = e
    | along ((a,b) :: bits) e =
        let val (s,t) = dest_eq (concl e) val ((p,r),(q,u)) = (pairOf s,pairOf t) val same = use (allE injective [p,r,q,u]) e
        in if a = b then along bits (andE2 same)
           else negE (at differentBits e) (if a = 0 then andE1 same else eqSym (andE1 same)) end
  fun bits j k = ListPair.zip (four_bits j,four_bits k)
  val name = Int.toString
  (* m differs from n ==> Bits_k(m) differs from Bits_k(n) *)
  fun sameStep k = lemma ("lem_name_step_" ^ name k) (fn nm => law2 nm (vm,vn) (fn m => fn n => suppose [] (Neg (Eq m n)) (fn h =>
    let val f = Eq (bits_in_front k m) (bits_in_front k n)
    in negI (let val e = hyp (f :: gl_of h) f in negE (at h e) (along (bits k k) (opened (k,m) (k,n) e)) end) end)))
  fun differentStep j k = lemma ("lem_name_step_" ^ name j ^ "_" ^ name k) (fn nm => law2 nm (vm,vn) (fn m => fn n =>
    negI (along (bits j k) (opened (j,m) (k,n) (Ident Fau (Eq (bits_in_front j m) (bits_in_front k n)))))))
  fun lastStep k = lemma ("lem_name_not_empty_" ^ name k) (fn nm => law1 nm vm (fn m =>
    let val e = Ident Fau (Eq (bits_in_front k m) emp)
        val e = eqTrans (eqSym (at (bitsEqual k m) e)) e val (a,b) = pairOf (#1 (dest_eq (concl e)))
    in negI (negE (at (freshAll lem_dunaev_pair_not_empty [a,b]) e) e) end))
  val turned = law2 "lem_name_differs_turned" (vm,vn) (fn m => fn n => suppose [] (Neg (Eq m n)) (fn h =>
    let val f = Eq n m in negI (let val e = hyp (f :: gl_of h) f in negE (at h e) (eqSym e) end) end))
  fun letterStep c = lemma ("lem_name_letter_" ^ name (ord c)) (fn nm => law1 nm vm (fn m => suppose [] (In m nameCodes) (fn h =>
    nameMemberBefore h (str c))))
  fun nibbles s = List.concat (map (fn c => [ord c div 16,ord c mod 16]) (String.explode s))
  val term = List.foldr (fn (k,n) => bits_in_front k n) emp
  val differences = Array.array (4096,[]) : (string * Thm) list Array.array
  val members = ref ([] : (string * Thm) list)
  fun shared key compute =
    let val i = CharVector.foldl (fn (c,h) => (h * 31 + ord c) mod 4096) 0 key val cell = ref (Array.sub (differences,i))
    in case List.find (fn (k,_) => k = key) (!cell) of SOME (_,v) => v
       | NONE => let val v = compute () in Array.update (differences,i,(key,v) :: Array.sub (differences,i)); v end end
  fun key ks = String.implode (map (fn k => chr (65 + k)) ks)
  fun differ (js,ks) = shared (key js ^ "/" ^ key ks) (fn () => case (js,ks) of
      (j :: js,k :: ks) => if j = k then mp (allE_raw (sameStep j) [term js,term ks]) (differ (js,ks)) else allE_raw (differentStep j k) [term js,term ks]
    | (j :: js,[]) => allE_raw (lastStep j) [term js]
    | ([],_ :: _) => mp (allE_raw turned [term ks,emp]) (differ (ks,[]))
    | ([],[]) => err "namesDiffer: the names are equal")
in
  (* |- ~ code of s = code of t *)
  fun namesDiffer (s,t) = differ (nibbles s,nibbles t)
  (* |- code of s in NameCodes *)
  fun nameMember "" = nameMemberBefore emptyName ""
    | nameMember s = remember members s (fn () =>
        let val rest = String.extract (s,1,NONE) in mp (allE_raw (letterStep (String.sub (s,0))) [nameTerm rest]) (nameMember rest) end)
  (* the same facts for constants a and b for the codes *)
  val lem_name_constant = law2 "lem_name_constant" (va,vm) (fn a => fn m => suppose [] (And (Eq a m) (In m nameCodes)) (fn h =>
    rw (eqSym (andE1 h)) (In a nameCodes) (andE2 h)))
  val lem_name_constants_differ = law "lem_name_constants_differ" [va,vb,vm,vn] (fn [a,b,m,n] =>
      suppose [] (conjAll [Eq a m,Eq b n,Neg (Eq m n)]) (fn h => case splitAnd 3 h of
        [e,f,d] => rw (eqSym f) (Neg (Eq a b)) (rw (eqSym e) (Neg (Eq a n)) d) | _ => err "names")
    | _ => err "names")
end
end;

(* The rules that the translation of proofs uses, GitLab #8555 (plan 10, step 4.5).

   lem_code_formation_<i>, lem_code_not_free_<i>, lem_code_binder_not_free_<i>, lem_code_substitution_<i>
                         the closure rule of the formation step number i of syntaxSteps, one theorem for each;
   lem_translated_...    the rules of DerivableSequents(D), and derived rules for the connectives, for every D.
   [WHY] The statements are about written codes, <tag,<part,part>>, and not about the symbols ImplicationCode(p,q): the code of a formula is
   then the same term everywhere, and it is the term that the equations of Enc give, so a proof contains no rewriting between the two.
   [WHY] One theorem for each step: the closure conditions are taken apart once, and a use costs one instance and one detachment. *)
structure SyntaxProofRuleKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxDerivationKit SyntaxRuleKit
       SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit
  fun subject m = #1 (dest_in (concl m))
  val [vf1,vf2,vf3,vf4,vf5,vf6,vf7] = map vari ["p","q","r","u","v","w","h"]
  val names = [vf1,vf2,vf3,vf4,vf5,vf6,vf7]
  fun rawDefinitions () =
    [("VariableCode",def_variable_code_cert),("MembershipCode",def_membership_code_cert),("SethoodCode",def_sethood_code_cert),
     ("SethoodName",def_sethood_name_cert),("EqualityCode",def_equality_code_cert),("EqualityName",def_equality_name_cert),
     ("ComprehensionCode",def_comprehension_code_cert),("ImplicationCode",def_implication_code_cert),("NegationCode",def_negation_code_cert),
     ("ConjunctionCode",def_conjunction_code_cert),("DisjunctionCode",def_disjunction_code_cert),("BiconditionalCode",def_biconditional_code_cert),
     ("FalsityCode",def_falsity_code_cert),("TruthCode",def_truth_code_cert),("EmptyConjunctionCode",def_empty_conjunction_code_cert),
     ("EmptyDisjunctionCode",def_empty_disjunction_code_cert),("UniversalCode",def_universal_code_cert),
     ("ExistentialCode",def_existential_code_cert)]
  (* |- t = t', where the symbols of rawDefinitions are replaced by their definitions in t' *)
  fun writtenOut t =
    let
      fun go context t th = case t of
          EInject h =>
            (case destCHOPair h of
               SOME (a,b) =>
                 let val (a,th) = go (fn u => context (pr (u,b))) a th
                     val (b,th) = go (fn u => context (pr (a,u))) b th
                 in (pr (a,b),th) end
             | NONE =>
                 (case h of
                    HC (CpSymbol (s,_,vals)) =>
                      (case List.find (fn (symbol,_) => symbol = s) (rawDefinitions ()) of
                         SOME (_,cert) =>
                           let val def = unf cert (map (fn EInject (HLO (VClass t)) => t | _ => err "writtenOut") vals)
                               val (_,u) = dest_eq (concl def)
                           in go context u (rw def (context u) th) end
                       | NONE => (t,th))
                  | _ => (t,th)))
        | _ => (t,th)
    in #2 (go (Eq t) t (eqRefl [] t)) end
  fun toWritten th = let val (t,W) = dest_in (concl th) val eq = writtenOut t in rw (at eq th) (In (#2 (dest_eq (concl eq))) W) th end
  (* th : In t' W, with t' the written form of t ==> In t W *)
  fun fromWritten t th = let val eq = writtenOut t in rw (eqSym (at eq th)) (In t (#2 (dest_in (concl th)))) th end
  fun writtenTerm t = #2 (dest_eq (concl (writtenOut t)))
  fun lawFrom name n premises prove =
    law name (List.take (names,n)) (fn ts => case premises ts of
        [] => prove ts []
      | ps => suppose [] (conjAll ps) (fn h => at (prove ts (splitAnd (length ps) h)) h))
  val formation = SyntaxClosureKit.syntaxStepsOf leastClasses thm_syntax_codes_closed
  val closedNotFree = freshAll thm_not_free_codes_closed
  val closedSubstitution = freshAll thm_substitution_pairs_closed
  fun sortFacts (st : step) ts = ListPair.map (fn (t,s) => In t (sortOf s)) (ts,#domain st)
  fun stepLaws (i,st as {domain,result,...} : step) =
    let
      val n = length domain and k = Int.toString i
      val variable = isVariable st
      val treeParts = List.filter (fn (_,s) => isTree s) (indexed domain)
      fun part ts i = List.nth (ts,i)
      val formed = lawFrom ("lem_code_formation_" ^ k) n (sortFacts st) (fn ts => fn facts =>
        let val codes = ListPair.map (fn (Var,f) => use (freshAll lem_variable_code [subject f]) f | (_,f) => f) (domain,facts)
            val th = List.nth (formation,i)
        in if null codes then th else use (allE th (map subject codes)) (joinAnd codes) end)
      fun rule y ts facts = apply (notFreeClosure y) (closedNotFree [y]) (notFreeCodes y) i ts facts
      (* the letters of the step, then the name y *)
      val notFree = lawFrom ("lem_code_not_free_" ^ k) (n + 1)
        (fn ts => let val y = part ts n in
             In y nameCodes :: sortFacts st ts @ (if variable then [Neg (Eq (hd ts) y)]
                                                  else map (fn (i,_) => In (part ts i) (notFreeCodes y)) treeParts) end)
        (fn ts => fn facts =>
          let
            val y = part ts n and sorts = List.take (tl facts,n) and others = List.drop (tl facts,n)
            val premises = if variable then others else
              ListPair.map (fn ((i,_),m) => if binds domain i then orI2 (Eq (part ts (valOf (boundLetter domain))) y) m else m) (treeParts,others)
          in rule y (List.take (ts,n)) (sorts @ premises) end)
      val binderNotFree = case boundLetter domain of
          NONE => NONE
        | SOME b =>
            let val free = List.filter (fn (i,_) => not (binds domain i)) treeParts in
              SOME (lawFrom ("lem_code_binder_not_free_" ^ k) n
                (fn ts => sortFacts st ts @ map (fn (i,_) => In (part ts i) (notFreeCodes (part ts b))) free)
                (fn ts => fn facts =>
                  let val y = part ts b and sorts = List.take (facts,n) and others = List.drop (facts,n)
                      fun premise (i,_) = if binds domain i then orI1 (In (part ts i) (notFreeCodes y)) (eqRefl (gl_of (hd facts)) y)
                                          else valOf (List.find (fn m => subject m = part ts i) others)
                  in rule y ts (sorts @ map premise treeParts) end))
            end
      val m = length treeParts
      val place = List.foldl (fn (st,k) => if isVariable st then k + 2 else k + 1) 0 (List.take (syntaxSteps,i))
      val substitution =
        if variable orelse m = 0 then NONE else SOME (lawFrom' (i,st,place,n,m))
    in {formed = formed,notFree = notFree,binderNotFree = binderNotFree,substitution = substitution} end
  (* the parts, the images of the parts that are trees; the facts: their sorts, the pairs, and for a binder y: y is not x and not free in s *)
  and lawFrom' (i,st as {domain,...} : step,place,n,m) =
    let
      val treeParts = List.filter (fn (_,s) => isTree s) (indexed domain)
      val bound = boundLetter domain
      val [x,s] = [vari "x",vari "s"]
      val letters = List.take (names,n + m)
    in
      law ("lem_code_substitution_" ^ Int.toString i) (x :: s :: letters) (fn x :: s :: ts =>
        let
          val (ps,qs) = (List.take (ts,n),List.drop (ts,n))
          val images = ListPair.map (fn ((i,k),q) => (i,k,q)) (treeParts,qs)
          val premises = sortFacts st ps @ map (fn (_,k,q) => In q (sortOf k)) images
            @ map (fn (i,_,q) => In (pr (List.nth (ps,i),q)) (substitutionPairs (x,s))) images
            @ (case bound of NONE => [] | SOME b => let val y = List.nth (ps,b) in [Neg (Eq y x),In s (notFreeCodes y)] end)
        in suppose [] (conjAll premises) (fn h =>
             let
               val facts = splitAnd (length premises) h
               val sorts = List.take (facts,n + m)
               val pairs = List.take (List.drop (facts,n + m),m)
               fun member ((i,_,q),f) =
                 if not (binds domain i) then f else
                   let val [different,free] = List.drop (facts,n + m + m)
                       val y = List.nth (ps,valOf bound) and p = List.nth (ps,i)
                   in orI2 (And (Eq y x) (Eq q p)) (andI different (andI f (orI2 (In p (notFreeCodes x)) free))) end
             in apply (substitutionClosure (x,s)) (closedSubstitution [x,s]) (substitutionPairs (x,s)) place ts
                  (sorts @ ListPair.map member (images,pairs)) end) end
        | _ => err "lawFrom'")
    end
in
  val writtenTerm = writtenTerm
  val stepRules = Vector.fromList (map stepLaws (indexed syntaxSteps))
  (* x a name, s a term: <variable x, s> is in SubstitutionPairs(x,s) *)
  val lem_code_substitution_variable = law2 "lem_code_substitution_variable" (vari "x",vari "s") (fn x => fn s =>
    suppose [] (And (In x nameCodes) (In s termCodes)) (fn h =>
      let fun place (_,[]) = err "variable step"
            | place (k,st :: rest) = if isVariable st andalso #result st = Term then k else place (if isVariable st then k + 2 else k + 1,rest)
      in apply (substitutionClosure (x,s)) (closedSubstitution [x,s]) (substitutionPairs (x,s)) (place (0,syntaxSteps)) [] (splitAnd 2 h) end))

  (* ---- the rules for sequents ---- *)
  local
    val vD = vari "D"
    val (F,G) = (formulaCodes,contextCodes)
    fun by lemma ts facts = use (freshAll lemma ts) (joinAnd facts)
    fun implF pF qF = by thm_implication_code_is_formula [subject pF,subject qF] [pF,qF]
    fun longer D pF gF = (* <p,g> is a context *)
      apply (conjunction contextRules (fn W => unf def_context_closed_cert [W])) thm_context_codes_closed contextCodes 1 [subject pF,subject gF] [pF,gF]
    fun first pF gF =
      apply (conjunction contextMemberRules (fn W => unf def_context_member_closed_cert [W])) thm_context_member_pairs_closed contextMemberPairs 0
        [subject pF,subject gF] [pF,gF]
    fun detach D gF pF qF d1 d2 = by SyntaxCalculusKit.lem_derivable_by_detachment [D,subject gF,subject pF,subject qF] [gF,pF,qF,d1,d2]
    fun discharge D gF pF qF d = by SyntaxCalculusKit.lem_derivable_by_discharge [D,subject gF,subject pF,subject qF] [gF,pF,qF,d]
    fun include' D gF hF pF inclusion d = by SyntaxCalculusKit.lem_derivable_by_inclusion [D,subject gF,subject hF,subject pF] [gF,hF,pF,inclusion,d]
    (* |- goal, a formula of And, Or, equations t = t and the given facts *)
    exception Unproved
    fun auto facts goal =
      case List.find (fn f => concl f = goal) facts of SOME f => f | NONE =>
        (case goal of
           EInject (HP (TpConj [a,b])) => andI (auto facts a) (auto facts b)
         | EInject (HP (TpDisj [a,b])) => (orI1 b (auto facts a) handle Unproved => orI2 a (auto facts b))
         | _ => (case eqParts goal of
                   SOME (a,b) => if a = b then eqRefl (gl_of (hd facts)) a else raise Unproved
                 | NONE => raise Unproved))
    fun witnessed facts goal [] = auto facts goal
      | witnessed facts goal (t :: ts) =
          let val (v,f) = dest_ex goal
              val inner = case Truth_Expression_subst (lo t) Nat.zero v f of SOME g => g | NONE => err "witnessed"
          in exI goal t (witnessed facts inner ts) end
    fun byDefinition cert z ts facts = let val iff = unf cert [z] in bwd iff (witnessed facts (rhsOf iff) ts) end
    fun logical z th = bwd (unf def_logical_axiom_cert [z]) (auto [th] (rhsOf (unf def_logical_axiom_cert [z])))
    fun propositional cert z ts facts =
      let val iff = unf def_propositional_axiom_cert [z]
      in logical z (bwd iff (auto [byDefinition cert z ts facts] (rhsOf iff))) end
    fun axiomAt D gF z ax =
      by SyntaxCalculusKit.lem_derivable_by_axiom [D,subject gF,z] [gF,use (freshAll thm_logical_axiom_is_formula [z]) ax,orI1 (In z D) ax]
    val connectives = [(def_implication_axiom_cert,implicationAxiom),(def_conjunction_axiom_cert,conjunctionAxiom),
                       (def_disjunction_axiom_cert,disjunctionAxiom),(def_negation_axiom_cert,negationAxiom),
                       (def_biconditional_axiom_cert,biconditionalAxiom)]
    (* the axiom number k of the group number i, in the context g, with the formula facts of its three letters; its formula fact *)
    fun schema D gF (i,k) letterFacts =
      let val (cert,(_,forms)) = List.nth (connectives,i)
          val ts = map subject letterFacts
          val z = codeOf ts (List.nth (forms,k))
          val ax = propositional cert z ts letterFacts
      in axiomAt D gF z ax end
    fun formFact facts form =
      let val ts = map subject facts
          fun two th (a,b) = by th [codeOf ts a,codeOf ts b] [formFact facts a,formFact facts b]
          fun constant th = lift (gl_of (hd facts)) th
      in case form of
           Letter i => List.nth (facts,i) | Falsity => constant thm_falsity_code_is_formula | Truth' => constant thm_truth_code_is_formula
         | NoConjunct => constant thm_empty_conjunction_code_is_formula | NoDisjunct => constant thm_empty_disjunction_code_is_formula
         | Not a => by thm_negation_code_is_formula [codeOf ts a] [formFact facts a]
         | Implies ab => two thm_implication_code_is_formula ab | Both' ab => two thm_conjunction_code_is_formula ab
         | Either' ab => two thm_disjunction_code_is_formula ab | Equivalent ab => two thm_biconditional_code_is_formula ab end
    val (P,Q,R) = (Letter 0,Letter 1,Letter 2)
    fun used forms = 
      let fun go form = case form of Letter i => i + 1 | Not a => go a | Implies ab => two ab | Both' ab => two ab | Either' ab => two ab
                          | Equivalent ab => two ab | _ => 0
          and two (a,b) = Int.max (go a,go b)
      in List.foldl Int.max 0 (map go forms) end
    fun three facts = List.take (facts @ [hd facts,hd facts],3)
    fun sequentIn D (g,p) = In (pr (g,p)) (derivableSequents D)
    (* From sequents with the conclusions of premises (each with one more formula in its context or not) the conclusion, by an axiom.
       The premises are g is a context, the letters are formulas, the sequents. *)
    fun derived name (premises,conclusion) prove =
      let val n = used (conclusion :: List.concat (map (fn (NONE,f) => [f] | (SOME e,f) => [e,f]) premises))
      in law ("lem_translated_" ^ name) (vD :: vg :: List.take (names,n)) (fn D :: g :: ts =>
           let
             fun codes (NONE,f) = (g,codeOf ts f) | codes (SOME e,f) = (pr (codeOf ts e,g),codeOf ts f)
             fun sequent c = let val (g,p) = codes c in sequentIn D (g,p) end
             fun written c = let val (g,p) = codes c in sequentIn D (writtenTerm g,writtenTerm p) end
             val ps = In g G :: map (fn t => In t F) ts @ map written premises
           in suppose [] (conjAll ps) (fn h =>
                let
                  val facts = splitAnd (length ps) h
                  val sequents = ListPair.map (fn (c,th) => fromWritten (subject (Ident Fau (sequent c))) th) (premises,List.drop (facts,n + 1))
                in toWritten (prove D (hd facts) (List.take (List.tl facts,n)) sequents) end) end
         | _ => err "derived") end
    (* the axiom applied to the sequents; one with a formula more in its context is discharged first *)
    fun byAxiom name (i,k) assigned (premises,conclusion) = derived name (premises,conclusion) (fn D => fn gF => fn facts => fn sequents =>
      let
        val letters = map (formFact facts) assigned
        val fact = formFact facts
        fun premise ((NONE,f),d) = (fact f,d)
          | premise ((SOME e,f),d) = (fact (Implies (e,f)),discharge D gF (fact e) (fact f) d)
        val given = ListPair.map premise (premises,sequents)
        val start = schema D gF (i,k) (three letters)
        val (_,forms) = #2 (List.nth (connectives,i))
        (* the formula of the axiom, an implication for each premise *)
        fun go (d,_,[]) = d
          | go (d,form as Implies (_,rest),(pF,e) :: more) = go (detach D gF pF (formFact (three letters) rest) d e,rest,more)
          | go _ = err "byAxiom"
      in go (start,List.nth (forms,k),given) end)
  in
    val lem_translated_and_first = byAxiom "and_first" (1,0) [P,Q] ([(NONE,Both' (P,Q))],P)
    val lem_translated_and_second = byAxiom "and_second" (1,1) [P,Q] ([(NONE,Both' (P,Q))],Q)
    val lem_translated_and_pair = byAxiom "and_pair" (1,2) [P,Q] ([(NONE,P),(NONE,Q)],Both' (P,Q))
    val lem_translated_or_first = byAxiom "or_first" (2,0) [P,Q] ([(NONE,P)],Either' (P,Q))
    val lem_translated_or_second = byAxiom "or_second" (2,1) [P,Q] ([(NONE,Q)],Either' (P,Q))
    val lem_translated_or_cases = byAxiom "or_cases" (2,2) [P,Q,R] ([(SOME P,R),(SOME Q,R),(NONE,Either' (P,Q))],R)
    val lem_translated_or_none = byAxiom "or_none" (2,3) [P] ([(NONE,NoDisjunct)],P)
    val lem_translated_neg_elim = byAxiom "neg_elim" (3,0) [P] ([(NONE,Not P),(NONE,P)],Falsity)
    val lem_translated_falsity = byAxiom "falsity" (3,2) [P] ([(NONE,Falsity)],P)
    val lem_translated_iff_forward = byAxiom "iff_forward" (4,0) [P,Q] ([(NONE,Equivalent (P,Q)),(NONE,P)],Q)
    val lem_translated_iff_backward = byAxiom "iff_backward" (4,1) [P,Q] ([(NONE,Equivalent (P,Q)),(NONE,Q)],P)
    val lem_translated_neg_intro = derived "neg_intro" ([(SOME P,Falsity)],Not P) (fn D => fn gF => fn facts => fn [d] =>
        let val fact = formFact facts val pF = fact P
            val hF = longer D pF gF
            val opposite = detach D hF (fact Falsity) (fact (Not Falsity)) (schema D hF (3,2) (three [fact (Not Falsity)])) d
            val ax = schema D gF (3,1) (three [pF,fact Falsity])
            val one = detach D gF (fact (Implies (P,Falsity))) (fact (Implies (Implies (P,Not Falsity),Not P))) ax (discharge D gF pF (fact Falsity) d)
        in detach D gF (fact (Implies (P,Not Falsity))) (fact (Not P)) one (discharge D gF pF (fact (Not Falsity)) opposite) end
      | _ => err "neg_intro")
    val lem_translated_detach = derived "detach" ([(NONE,Implies (P,Q)),(NONE,P)],Q) (fn D => fn gF => fn [pF,qF] => fn [d,e] =>
      detach D gF pF qF d e | _ => err "detach")
    val lem_translated_discharge = derived "discharge" ([(SOME P,Q)],Implies (P,Q)) (fn D => fn gF => fn [pF,qF] => fn [d] =>
      discharge D gF pF qF d | _ => err "discharge")
    val lem_translated_assume = derived "assume" ([],Implies (P,P)) (fn D => fn gF => fn [pF] => fn _ =>
      discharge D gF pF pF (by SyntaxCalculusKit.lem_derivable_by_assumption [D,pr (subject pF,subject gF),subject pF] [longer D pF gF,pF,first pF gF]) | _ => err "assume")
    (* p, g |- p *)
    val lem_translated_assumption = law3 "lem_translated_assumption" (vD,vg,vf1) (fn D => fn g => fn p =>
      suppose [] (And (In g G) (In p F)) (fn h => by SyntaxCalculusKit.lem_derivable_by_assumption [D,pr (p,g),p] [longer D (andE2 h) (andE1 h),andE2 h,first (andE2 h) (andE1 h)]))
    (* one more formula in front *)
    val lem_translated_weaken = law "lem_translated_weaken" [vD,vg,vf1,vf2] (fn [D,g,p,q] =>
        suppose [] (conjAll [In g G,In p F,In q F,sequentIn D (g,p)]) (fn h => case splitAnd 4 h of
          [gF,pF,qF,d] => include' D gF (longer D qF gF) pF (by thm_context_inclusion_cons [q,g] [qF,gF]) d | _ => err "weaken")
      | _ => err "weaken")
    (* a sequent without a context holds in every context *)
    val lem_translated_everywhere = law3 "lem_translated_everywhere" (vD,vg,vf1) (fn D => fn g => fn p =>
      suppose [] (conjAll [In g G,In p F,sequentIn D (emp,p)]) (fn h => case splitAnd 3 h of
          [gF,pF,d] =>
            let
              val iff = unf def_context_inclusion_cert [emp,g]
              val inclusion = bwd iff (let val (x,_) = dest_fora (rhsOf iff) in CardinalKit.generalize x (fn q =>
                suppose (gl_of h) (And (In q F) (inContext q emp)) (fn m =>
                  botE (negE (at (freshAll lem_empty_context_no_member [q]) m) (andE2 m)) (inContext q g))) end)
              val emptyF = at (apply (conjunction contextRules (fn W => unf def_context_closed_cert [W])) thm_context_codes_closed contextCodes 0 [] []) h
            in include' D emptyF gF pF inclusion d end
        | _ => err "everywhere"))
    (* every axiom for the connectives and the two axioms for {x | p}, without a context *)
    fun axiomLaw name n sorts z prove = law ("lem_translated_axiom_" ^ name) (vD :: List.take (names,n)) (fn D :: ts =>
        let
          val emptyF = apply (conjunction contextRules (fn W => unf def_context_closed_cert [W])) thm_context_codes_closed contextCodes 0 [] []
          fun derive facts = toWritten (axiomAt D (if null facts then emptyF else at emptyF (hd facts)) (z ts) (prove ts facts))
        in if n = 0 then derive [] else suppose [] (conjAll (ListPair.map (fn (t,s) => In t s) (ts,sorts))) (fn h => derive (splitAnd n h)) end
      | _ => err "axiomLaw")
    val connectiveAxioms = map (fn (i,(cert,(symbol,forms))) => map (fn (k,form) =>
        let val n = used [form]
        in axiomLaw (symbol ^ "_" ^ Int.toString k) n [F,F,F] (fn ts => codeOf ts form) (fn ts => fn facts =>
             let val facts = if null facts then [thm_truth_code_is_formula] else facts
             in propositional cert (codeOf ts form) (map subject (three facts)) (three facts) end) end) (indexed forms)) (indexed connectives)
    val comprehensionAxioms =
      let val {forms,...} = valOf (List.find (fn a => #symbol a = "ComprehensionAxiom") axiomTable)
      in map (fn (k,form) => axiomLaw ("comprehension_" ^ Int.toString k) 2 [nameCodes,F] (fn ts => exprCode ts form) (fn ts => fn facts =>
           logical (exprCode ts form) (byDefinition def_comprehension_axiom_cert (exprCode ts form) ts facts))) (indexed forms) end
    (* a member of D *)
    val lem_translated_given = law2 "lem_translated_given" (vD,vf1) (fn D => fn p =>
      suppose [] (And (In p F) (In p D)) (fn h =>
        by SyntaxCalculusKit.lem_derivable_by_axiom [D,emp,p]
          [at (apply (conjunction contextRules (fn W => unf def_context_closed_cert [W])) thm_context_codes_closed contextCodes 0 [] []) h,andE1 h,
           orI2 (axiomSymbol "LogicalAxiom" p) (andE2 h)]))
    (* the rules for the quantifiers *)
    local
      val (x,y,s) = (vari "x",vari "y",vari "s")
      fun instanceFact [x,s,p,q] facts = bwd (unf def_term_instance_cert [x,s,p,q]) (joinAnd facts) | instanceFact _ _ = err "instanceFact"
      fun all (x,p) = writtenTerm (universalCode (x,p)) and some (x,p) = writtenTerm (existentialCode (x,p))
      val variableIsTerm = law1 "lem_translated_variable" y (fn y => suppose [] (In y nameCodes) (fn h => toWritten (use (freshAll thm_variable_code_is_term [y]) h)))
      fun freshFact D [x,y,p,q] [xN,yN,pF,qF,pair,free] =
            let val v = SyntaxCodeKit.variableCode y
            in bwd (unf def_fresh_instance_cert [x,y,p,q])
                 (joinAnd [yN,instanceFact [x,v,p,q] [xN,use (freshAll variableIsTerm [y]) yN,pF,qF,pair],
                           fromWritten (universalCode (x,p)) free]) end
        | freshFact _ _ _ = err "freshFact"
      fun freshPremises (x,y,p,q) = [In x nameCodes,In y nameCodes,In p F,In q F,In (pr (p,q)) (substitutionPairs (x,SyntaxCodeKit.variableCode y)),
                                     In (all (x,p)) (notFreeCodes y)]
    in
      val lem_translated_instance = law "lem_translated_instance" [vD,vg,x,s,vf1,vf2] (fn [D,g,x,s,p,q] =>
          suppose [] (conjAll [In g G,In x nameCodes,In s termCodes,In p F,In q F,In (pr (p,q)) (substitutionPairs (x,s)),sequentIn D (g,all (x,p))])
            (fn h => let val facts = splitAnd 7 h in
              by SyntaxCalculusKit.lem_derivable_by_instance [D,g,x,s,p,q] [hd facts,instanceFact [x,s,p,q] (List.take (tl facts,5)),
                fromWritten (pr (g,universalCode (x,p))) (List.last facts)] end)
        | _ => err "instance")
      val lem_translated_witness = law "lem_translated_witness" [vD,vg,x,s,vf1,vf2] (fn [D,g,x,s,p,q] =>
          suppose [] (conjAll [In g G,In x nameCodes,In s termCodes,In p F,In q F,In (pr (p,q)) (substitutionPairs (x,s)),sequentIn D (g,q)])
            (fn h => let val facts = splitAnd 7 h in
              toWritten (by SyntaxCalculusKit.lem_derivable_by_witness [D,g,x,s,p,q] [hd facts,instanceFact [x,s,p,q] (List.take (tl facts,5)),List.last facts]) end)
        | _ => err "witness")
      val lem_translated_generalize = law "lem_translated_generalize" [vD,vg,x,y,vf1,vf2] (fn [D,g,x,y,p,q] =>
          suppose [] (conjAll (In g G :: freshPremises (x,y,p,q) @ [notFreeInContext (y,g),sequentIn D (g,q)]))
            (fn h => let val facts = splitAnd 9 h in
              toWritten (by SyntaxCalculusKit.lem_derivable_by_generalization [D,g,x,y,p,q] [hd facts,freshFact D [x,y,p,q] (List.take (tl facts,6)),
                List.nth (facts,7),List.nth (facts,8)]) end)
        | _ => err "generalize")
      val lem_translated_choose = law "lem_translated_choose" [vD,vg,x,y,vf1,vf2,vf3] (fn [D,g,x,y,p,q,r] =>
          suppose [] (conjAll (In g G :: freshPremises (x,y,p,q) @
              [In r F,notFreeInContext (y,g),In r (notFreeCodes y),sequentIn D (g,some (x,p)),sequentIn D (pr (q,g),r)]))
            (fn h => let val facts = splitAnd 12 h fun f k = List.nth (facts,k) in
              by SyntaxCalculusKit.lem_derivable_by_choice_of_name [D,g,x,y,p,q,r] [f 0,f 7,freshFact D [x,y,p,q] (List.take (tl facts,6)),f 8,f 9,
                fromWritten (pr (g,existentialCode (x,p))) (f 10),f 11] end)
        | _ => err "choose")
    end
    (* the context of a list with one more formula *)
    val lem_translated_context = law2 "lem_translated_context" (vg,vf1) (fn g => fn p =>
      suppose [] (And (In g G) (In p F)) (fn h => longer g (andE2 h) (andE1 h)))
    val lem_translated_empty_context = 
      DefGen.verify "lem_translated_empty_context"
        (apply (conjunction contextRules (fn W => unf def_context_closed_cert [W])) thm_context_codes_closed contextCodes 0 [] [])
  end
end
end;
