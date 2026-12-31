(* D1: from a proof in T to a proof that its code is derivable, GitLab #8555 (plan 10, step 4.5).

   The translation reads a proof term of a sequent  G |- p  and proves, for the codes, that <g,p> is in DerivableSequents(D). It is untrusted:
   every result is a theorem that the pedestal makes.
     node         a node of the proof term, with the uses of proof aliases opened, and its conclusion, computed when it is needed;
     tree         a formula, a term or a list of terms with its written code; equal trees are one object with one number, so each fact about a
                  code (its sort, the names that are not free in it, its substitutions) is proved once;
     value        what the translation of a node gives: a derivation, or, for a formula with a quantifier over formulas, a function from the
                  instances to values. [WHY] Such a formula has no code; its proof is translated again at each instance.
   [WHY] Natural deduction. A left rule or a cut does not lengthen the context of the codes: the translation keeps a value for each hypothesis
   of the sequent, and the left rules act on these values. The context g holds only the hypotheses that a rule discharges later, and each
   derivation stands in the shortest context that it needs; it is weakened where two are combined. *)
structure SyntaxProofKit =
struct
  exception Unsupported of string
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxQuantifierKit SyntaxProvabilityKit
  structure R = SyntaxProofRuleKit
  fun no s = raise Unsupported s
  fun stringOf (IVariable_t (EInject (IName_Expre (HS s)))) = s | stringOf _ = no "a computed name"

  (* ---- trees ---- *)
  datatype part = Name' of string | Tree of tree
  (* step: the place in syntaxSteps, or below 0 for a formula without a code: ~1 a quantifier over formulas, ~2 a formula with one in it;
     free: the free names, without repetitions *)
  and tree = Node of {id : int, step : int, parts : part list, code : Class.Expression, free : string list, coded : bool, sort : Thm option ref}
  fun idOf (Node {id,...}) = id
  fun codeOf (Node {code,...}) = code
  fun freeOf (Node {free,...}) = free
  fun isCoded (Node {coded,...}) = coded
  fun isFree y t = List.exists (fn z => z = y) (freeOf t)
  fun same (a,b) = idOf a = idOf b

  (* tables with integer keys *)
  type 'a table = (int list * 'a) list Array.array
  fun table n = Array.array (n,[]) : 'a table
  fun hash n key = Word.toInt (Word.mod (List.foldl (fn (k,h) => h * 0w1000003 + Word.fromInt k) 0w7 key,Word.fromInt n))
  fun find t key = Option.map #2 (List.find (fn (k,_) => k = key) (Array.sub (t,hash (Array.length t) key)))
  fun store t key v = let val i = hash (Array.length t) key in Array.update (t,i,(key,v) :: Array.sub (t,i)); v end
  fun remember t key compute = case find t key of SOME v => v | NONE => store t key (compute ())

  (* names and their facts *)
  val nameNumbers = ref ([] : (string * int) list)
  val nameTable = Array.array (4096,[]) : (string * int) list Array.array
  val nameCount = ref 0
  fun nameNumber s =
    let val i = CharVector.foldl (fn (c,h) => (h * 31 + ord c) mod 4096) 0 s
    in case List.find (fn (z,_) => z = s) (Array.sub (nameTable,i)) of
         SOME (_,k) => k
       | NONE => (nameCount := !nameCount + 1; Array.update (nameTable,i,(s,!nameCount) :: Array.sub (nameTable,i)); !nameCount) end
  (* Constants for the codes of names, formulas, terms and contexts: codeConstant t is a new symbol, defined as t.
     [WHY] An instance of a theorem copies the terms that were put in before, so with the codes written out one step costs the size of its
     context times the number of its letters, about 200 kB; with constants every statement is short. The definitions are conservative; provableAt
     removes them from the statement of a finished theorem. *)
  val constants = Array.array (1048576,[]) : (string * (Thm * Class.Expression)) list Array.array
  val constantCount = ref 0
  fun slotOf s = CharVector.foldl (fn (c,h) => (h * 31 + ord c) mod 1048576) 0 s
  fun codeConstant t =
    let
      val _ = constantCount := !constantCount + 1
      val s = "code_" ^ Int.toString (!constantCount)
      val c = EInject (HC (CpSymbol (s,false,[])))
      val cert = PedestalDefinitions.new_class_definition {name = "def_" ^ s,params = [],extra_bound = [],lhs = fn _ => c,rhs = fn _ => fn _ => t}
      val i = slotOf s
    in Array.update (constants,i,(s,(unf cert [],t)) :: Array.sub (constants,i)); c end
  fun definitionOf t = case t of
      EInject (HC (CpSymbol (s,_,[]))) => Option.map #2 (List.find (fn (z,_) => z = s) (Array.sub (constants,slotOf s)))
    | _ => NONE
  (* the lemma for the facts, with the conclusion goal, of which the codes are constants *)
  val applyRule = SyntaxNamedCodeKit.apply definitionOf
  val factCount = ref 0                                                                    (* the facts since the last forgetFacts *)
  fun apply goal lemma ts facts = (factCount := !factCount + 1; if concl lemma = goal then lemma else applyRule goal (SyntaxNamedCodeKit.ruleOf lemma) ts facts)

  (* [WHY] A named fact, and its proof is checked and released: such a proof has a step for each half letter, 60 kB, and with 25,000 pairs of names
     they took two thirds of the memory (GitHub #111). *)
  fun named nm th = let val th = ThmWithPrf.name_theorem nm th in ThmWithPrf.release_proof nm; th end
  (* The fact that compute gives, with a name if it took five steps or more since the last names.
     [WHY] The proof of a named part of a derivation is checked with the proofs of all facts that it cites: without names here, half of the time
     went into checking the same facts again (GitHub #111). *)
  val (factSteps,factNames) = (ref 0,ref 0)
  fun inPart (compute : unit -> Thm) =
    let val before = !factSteps val () = factSteps := 0 val th = compute () val steps = !factSteps + 1
    in if steps < 5 then (factSteps := before + steps; th) else
         (factSteps := before; factNames := !factNames + 1; named ("lem_code_fact_" ^ Int.toString (!factNames)) th) end

  fun definition c = case definitionOf c of SOME d => d | NONE => no "a name without a constant"
  val nameTerms = table 4096 : Class.Expression table
  fun nameTerm s = remember nameTerms [nameNumber s] (fn () => codeConstant (SyntaxNameKit.nameTerm s))
  val nameFacts = table 4096 : Thm table
  fun nameFact s = remember nameFacts [nameNumber s] (fn () => 
    let val (e,raw) = definition (nameTerm s) in named ("lem_name_code_" ^ Int.toString (nameNumber s))
         (use (allE SyntaxNameStepKit.lem_name_constant [nameTerm s,raw]) (andI e (SyntaxNameStepKit.nameMember s))) end)
  val differences = table 65536 : Thm table
  fun namesDiffer (s,t) = remember differences [nameNumber s,nameNumber t] (fn () =>
    let val (a,b) = (nameTerm s,nameTerm t) val ((e,m),(f,n)) = (definition a,definition b)
    in named ("lem_names_differ_" ^ Int.toString (nameNumber s) ^ "_" ^ Int.toString (nameNumber t))
         (use (allE SyntaxNameStepKit.lem_name_constants_differ [a,b,m,n]) (joinAnd [e,f,SyntaxNameStepKit.namesDiffer (s,t)])) end)

  val trees = table 1048576 : tree table
  val treeCount = ref 0
  val steps = Vector.fromList syntaxSteps
  val shapes = Vector.map byName steps
  fun stepOf former domain =
    let fun place (_,[]) = no ("the former " ^ former)
          | place (i,{shape,domain = d,...} :: rest) =
              if d = domain andalso (case shape of Pair (Tag k,_) => k = tagOf former | _ => false) then i else place (i + 1,rest)
    in place (0,syntaxSteps) end
  fun sortless (p,q) = p = q
  fun union (a,b) = List.foldr (fn (x,l) => if List.exists (fn y => y = x) l then l else x :: l) b a
  fun treeOf step parts =
    remember trees (step :: map (fn Name' s => ~ (nameNumber s) | Tree t => idOf t) parts) (fn () =>
      let
        val _ = treeCount := !treeCount + 1
        val inner = List.mapPartial (fn Tree t => SOME t | _ => NONE) parts
        val coded = step >= 0 andalso List.all isCoded inner
        val free = if step < 0 then List.foldl union [] (map freeOf inner) else
          let val st as {domain,...} = Vector.sub (steps,step)
          in if isVariable st then (case parts of [Name' s] => [s] | _ => no "a variable") else
             let val bound = Option.map (fn b => case List.nth (parts,b) of Name' s => s | _ => no "a binder") (boundLetter domain)
                 fun ofPart (_,Name' _) = []
                   | ofPart (i,Tree t) = if binds domain i then List.filter (fn z => SOME z <> bound) (freeOf t) else freeOf t
             in List.foldl union [] (map ofPart (indexed parts)) end end
        val code = if not coded then emp else
          let val raw = fill (map (fn Name' s => nameTerm s | Tree t => codeOf t) parts) (Vector.sub (shapes,step))
          in if raw = emp then emp else codeConstant raw end
      in Node {id = !treeCount,step = step,parts = parts,code = code,free = free,coded = coded,sort = ref NONE} end)
  val place = stepOf
  val (sNeg,sImpl,sAnd,sAnd0,sOr,sOr0,sIff,sIn,sAll,sEx,sPred,sBot,sTop) =
    (place "neg" [Formula],place "impl" [Formula,Formula],place "and" [Formula,Formula],place "and_empty" [],place "or" [Formula,Formula],
     place "or_empty" [],place "iff" [Formula,Formula],place "in" [Term,Term],place "forall" [Var,Formula],place "exists" [Var,Formula],
     place "predicate" [Name,Arguments],place "bot" [],place "top" [])
  val (sVar,sKappa,sOp,sIfClass) = (place "variable" [Name],place "comprehension" [Var,Formula],place "operator" [Name,Arguments],
                                    place "class_conditional" [Formula,Term,Term])
  val (sCons,sNil) =
    let fun at (_,[]) = no "arguments" | at (i,({domain,result,...} : step) :: rest) = fn d => if result = Arguments andalso domain = d then i else at (i + 1,rest) d
    in (at (0,syntaxSteps) [Term,Arguments],at (0,syntaxSteps) []) end
  fun compound step ts = treeOf step (map Tree ts)
  fun negation p = compound sNeg [p]
  fun implication (p,q) = compound sImpl [p,q]
  val (falsity,truth) = (compound sBot [],compound sTop [])
  val nothing = compound sNil []
  fun formulaTree f : tree = case f of
      EInject (HP h) =>
        (case h of
           TpBot => falsity | TpTop => truth
         | TpNeg p => negation (formulaTree p)
         | TpImpl (p,q) => implication (formulaTree p,formulaTree q)
         | TpConj ps => conjunctionOf (map formulaTree ps)
         | TpDisj ps => disjunctionOf (map formulaTree ps)
         | TpIff (p,q) => compound sIff [formulaTree p,formulaTree q]
         | TpIn (a,b) => compound sIn [termTree a,termTree b]
         | TpFora b => quantified sAll b
         | TpExis b => quantified sEx b
         | TpSymbol (s,_,vals) => treeOf sPred [Name' s,Tree (argumentTree vals)]
         | _ => no "a formula with a former that is not translated")
    | EVar x => treeOf ~2 [Name' (stringOf x)]
    | EAnti (EVar x) => treeOf ~2 [Name' (stringOf x)]
    | _ => no "a formula with a substitution, a let or a condition"
  and conjunctionOf ts = List.foldr (fn (t,l) => compound sAnd [t,l]) (compound sAnd0 []) ts
  and disjunctionOf ts = List.foldr (fn (t,l) => compound sOr [t,l]) (compound sOr0 []) ts
  and quantified step (Fm_TyBound_id (TyBound_id (TyVariable_id (x,ty),f))) =
        treeOf (if ty = TClass then step else ~1) [Name' (stringOf x),Tree (formulaTree f)]
  and argumentTree vals = List.foldr (fn (v,l) => case v of
      EInject (HLO (VClass t)) => compound sCons [termTree t,l] | _ => no "an argument that is no class term") nothing vals
  and termTree t : tree = case t of
      EVar x => treeOf sVar [Name' (stringOf x)]
    | EInject (HC h) =>
        (case h of
           CpKappa b => quantified sKappa b
         | CpSymbol (s,_,vals) => treeOf sOp [Name' s,Tree (argumentTree vals)]
         | _ => no "a class term with a former that is not translated")
    | EIf (p,a,b) => compound sIfClass [formulaTree p,termTree a,termTree b]
    | _ => no "a class term with a substitution or a let"

  (* ---- facts about codes ---- *)
  fun partCode (Name' s) = nameTerm s | partCode (Tree t) = codeOf t
  fun sortFact (t as Node {step,parts,sort,...}) : Thm =
    case !sort of SOME th => th | NONE =>
      let val th = inPart (fn () => apply (In (codeOf t) (sortOf (#result (Vector.sub (steps,step))))) (#formed (Vector.sub (R.stepRules,step))) (map partCode parts) (map partFact parts))
      in sort := SOME th; th end
  and partFact (Name' s) = nameFact s
    | partFact (Tree t) = sortFact t
  val freeFacts = table 16384 : Thm table
  (* the code of t is in NotFreeCodes(y) *)
  fun notFree y (t as Node {id,step,parts,...}) : Thm = remember freeFacts [nameNumber y,id] (fn () => inPart (fn () =>
    let
      val goal = In (codeOf t) (notFreeCodes (nameTerm y))
      val _ = if isFree y t then no ("the name " ^ y ^ " is free") else ()
      val {notFree = rule,binderNotFree,...} = Vector.sub (R.stepRules,step)
      val st as {domain,...} = Vector.sub (steps,step)
      val bound = Option.map (fn b => case List.nth (parts,b) of Name' s => s | _ => no "a binder") (boundLetter domain)
      fun trees skip = List.mapPartial (fn (i,Tree p) => if skip andalso binds domain i then NONE else SOME (notFree y p) | _ => NONE) (indexed parts)
    in
      if isVariable st then
        (case parts of [Name' s] => apply goal rule [nameTerm s,nameTerm y] [nameFact y,nameFact s,namesDiffer (s,y)] | _ => no "a variable")
      else if bound = SOME y then apply goal (valOf binderNotFree) (map partCode parts) (map partFact parts @ trees true)
      else apply goal rule (map partCode parts @ [nameTerm y]) (nameFact y :: map partFact parts @ trees false)
    end))
  val images = table 16384 : (tree * Thm) table
  (* the tree t with s for x, and the fact that the two codes are in SubstitutionPairs(x,s) *)
  fun substitute x s (t as Node {id,step,parts,...}) : tree * Thm =
    let fun image q = In (pr (codeOf t,codeOf q)) (substitutionPairs (nameTerm x,codeOf s)) in remember images [nameNumber x,idOf s,id] (fn () =>
    if not (isFree x t) then (t,apply (image t) thm_substitution_not_free [nameTerm x,codeOf s,codeOf t] [notFree x t]) else
    let val st as {domain,...} = Vector.sub (steps,step) in
      if isVariable st then (s,apply (image s) R.lem_code_substitution_variable [nameTerm x,codeOf s] [nameFact x,sortFact s]) else
      let
        val done = map (fn Tree p => SOME (substitute x s p) | _ => NONE) parts
        val new = List.mapPartial (fn d => d) done
        val parts' = ListPair.map (fn (_,SOME (q,_)) => Tree q | (p,NONE) => p) (parts,done)
        val scope = case boundLetter domain of NONE => [] | SOME b =>
          (case List.nth (parts,b) of Name' y => [namesDiffer (y,x),notFree y s] | _ => no "a binder")
          val new' = treeOf step parts'
      in (new',
          inPart (fn () => apply (image new') (valOf (#substitution (Vector.sub (R.stepRules,step)))) ([nameTerm x,codeOf s] @ map partCode parts @ map (codeOf o #1) new)
            (map partFact parts @ map (sortFact o #1) new @ map #2 new @ scope))) end end) end

  (* ---- nodes of a proof ---- *)
  datatype node = Proof of {id : int, rule : Prf, below : node list, statement : (tree list * tree) option ref, stated : Stmt.Expression option ref,
                              origin : (Large.Obj.Expression * Variable * node) option, waiting : (Large.Obj.Expression * Variable) list}
  (* origin: the node that this one is an instance of; its statement is the instance of the other statement.
     waiting: instances that the premise of a rule for "for all formulas" gets after the instance of the formula *)
  val nodeCount = ref 0
  fun makeNode origin waiting rule below =
    (nodeCount := !nodeCount + 1;
     Proof {id = !nodeCount,rule = rule,below = below,statement = ref NONE,stated = ref NONE,origin = origin,waiting = waiting})
  val newNode = makeNode NONE []
  fun nodeId (Proof {id,...}) = id
  (* the uses of aliases are opened: a slot becomes the premise that it stands for *)
  fun nodeOf (p : Prf) : node =
    let
      fun walk slots =
        let
          val seen = NodeMemo.new ThmWithPrf.node_hash : (Prf,node) NodeMemo.table
          fun go p = NodeMemo.lookup seen p (fn () => case p of
              Prf_id (PSlot_prf i) => List.nth (slots,i)
            | Prf_id (PAlias_prf (_,premises,body)) => walk (map go premises) body
            | _ => newNode p (map go (ThmWithPrf.prev_proofs p)))
        in go end
    in walk [] p end
  fun valueTree v = case v of
      EInject (HLO (VClass t)) => termTree t
    | EInject (HLO (VTruth_Expression e)) => formulaTree (mk_anti e)
    | _ => no "an instance of another sort"
  (* [WHY] Not Truth_Expression_subst: that function refuses to put a term into a formula with a letter for a formula, whose instance is
     not yet known. Here the letter gets its instance later, from outside, where the name y has nothing to do with this y.
     [WHY] A letter for a formula is quoted syntax, so a binder above it binds in its instance, as in "x is in {x | phi}"; this is no capture. *)
  fun substitution a y =
    let
      val captured = case a of EInject (HLO (VClass t)) => freeOf (termTree t) | _ => []
      fun formula f = case f of
          EInject (HP h) =>
            (case h of
               TpNeg p => Neg (formula p) | TpImpl (p,q) => Impl (formula p) (formula q) | TpIff (p,q) => Iff (formula p) (formula q)
             | TpConj ps => EInject (HP (TpConj (map formula ps))) | TpDisj ps => EInject (HP (TpDisj (map formula ps)))
             | TpIn (t,u) => In (term t) (term u)
             | TpFora b => EInject (HP (TpFora (scope b))) | TpExis b => EInject (HP (TpExis (scope b)))
             | TpSymbol (s,c,vals) => EInject (HP (TpSymbol (s,c,map argument vals)))
             | TpBot => f | TpTop => f
             | _ => no "a formula with a former that is not translated")
        | EAnti (EVar x) => if x = y then (case a of EInject (HLO (VTruth_Expression e)) => mk_anti e | _ => f) else f
        | EVar _ => f
        | _ => no "a formula with a substitution, a let or a condition"
      and term t = case t of
          EVar x => if x = y then (case a of EInject (HLO (VClass u)) => u | _ => t) else t
        | EInject (HC (CpKappa b)) => EInject (HC (CpKappa (scope b)))
        | EInject (HC (CpSymbol (s,c,vals))) => EInject (HC (CpSymbol (s,c,map argument vals)))
        | EIf (p,u,v) => EIf (formula p,term u,term v)
        | _ => no "a class term with a former that is not translated"
      and argument (EInject (HLO (VClass t))) = EInject (HLO (VClass (term t))) | argument _ = no "an argument that is no class term"
      and scope (b as Fm_TyBound_id (TyBound_id (v as TyVariable_id (x,_),f))) =
        if x = y then b else
        let val g = formula f
        in if List.exists (fn z => z = stringOf x) captured andalso g <> f then no "an instance of a proof with a capture"
           else Fm_TyBound_id (TyBound_id (v,g)) end
    in (formula,term) end
  fun substituted a y f = #1 (substitution a y) f
  fun inCode a y e = mk_quote (substituted a y (mk_anti e))
  fun inValue a y v = case v of
      EInject (HLO (VClass t)) =>
        EInject (HLO (VClass (#2 (substitution a y) t)))
    | EInject (HLO (VTruth_Expression e)) => EInject (HLO (VTruth_Expression (inCode a y e)))
    | _ => no "an instance of another sort"
  fun inContext a y (EInject (HX (XCtx l))) = EInject (HX (XCtx (map (inCode a y) l))) | inContext _ _ _ = no "a context"
  fun statementOf (Proof {rule,below,stated,origin,...}) : Stmt.Expression =
    case !stated of SOME s => s | NONE =>
      let val premises = ListPair.zip (ThmWithPrf.prev_proofs rule,below)
          fun ofPremise q = case List.find (fn (p,_) => PolyML.pointerEq (p,q)) premises of
              SOME (_,n) => statementOf n | NONE => no "a premise that is not found"
          val s = case origin of
              NONE => ThmWithPrf.inference_conclusion ofPremise rule
            | SOME (a,y,n) => (case statementOf n of
                EInject (HA (ApStmt (t,c,f))) => EInject (HA (ApStmt (t,inContext a y c,inCode a y f))) | _ => no "a statement")
      in stated := SOME s; s end
  fun conclusionOf n = case statementOf n of EInject (HA (ApStmt (_,_,f))) => mk_anti f | _ => no "a statement"
  fun sequentOf (n as Proof {statement,...}) = case !statement of SOME s => s | NONE =>
      (case statementOf n of
         EInject (HA (ApStmt (_,EInject (HX (XCtx l)),f))) =>
           let val s = (map (formulaTree o mk_anti) l,formulaTree (mk_anti f)) in statement := SOME s; s end
       | _ => no "a statement with a context that is no list")
  val conclusion = #2 o sequentOf
  fun firstHypothesis n = case #1 (sequentOf n) of h :: _ => h | [] => no "a premise without a hypothesis"

  (* a node with the value a for the variable y, a formula for a formula variable or a class term for a class variable *)
  fun inRule a y (Prf_id p) = Prf_id (case p of
      PWeakening_prf (f,q) => PWeakening_prf (substituted a y f,q)
    | PWeak_prf (c,q) => PWeak_prf (inContext a y c,q)
    | PInCtx_prf (c,q) => PInCtx_prf (inContext a y c,q)
    | PIdent_prf (t,f) => PIdent_prf (t,substituted a y f)
    | PConjL_prf (fs,gs,q) => PConjL_prf (map (inCode a y) fs,map (inCode a y) gs,q)
    | PDisjR_prf (fs,gs,q) => PDisjR_prf (map (inCode a y) fs,map (inCode a y) gs,q)
    | PNegL_prf (f,q) => PNegL_prf (inCode a y f,q)
    | PForaL_prf (f,v,x,q) => PForaL_prf (if x = y then f else inCode a y f,inValue a y v,x,q)
    | PExisR_prf (f,v,x,q) => PExisR_prf (if x = y then f else inCode a y f,inValue a y v,x,q)
    | PForaR_prf (f,z,x,ty,q) => PForaR_prf (if x = y then f else inCode a y f,z,x,ty,q)
    | PExisL_prf (f,z,x,ty,q) => PExisL_prf (if x = y then f else inCode a y f,z,x,ty,q)
    | _ => p)
  val instances = table 16384 : node table
  fun variable s = EInject (HLO (VClass (EVar (vari s))))
  (* a name that is not used otherwise, for the new name y of a rule.
     [WHY] A short one with another first letter: the inequality of two names costs a step for each half letter up to the first difference. *)
  val renamed = ref 0
  fun another () = (renamed := !renamed + 1; "_" ^ Int.toString (!renamed))
  (* the node with a for y. A rule below that has y as its own new name does not speak of this y; a rule whose new name is free in a
     gets another one, since the pedestal would refuse the instance. *)
  fun instantiate a y n =
    let
      val value = valueTree a
      val key = [nameNumber (stringOf y),idOf value]
      val ofClass = case a of EInject (HLO (VClass _)) => true | _ => false
      fun go (n as Proof {id,rule = rule as Prf_id p,below,waiting,...}) = remember instances (id :: key) (fn () =>
        let val make = makeNode (SOME (a,y,n)) in case p of
            PForaR_prf (f,z,x,ty,q) =>
              if ty <> TClass then make (waiting @ [(a,y)]) (inRule a y rule) below else binder make n z (fn z => PForaR_prf (f,z,x,ty,q))
          | PExisL_prf (f,z,x,ty,q) => binder make n z (fn z => PExisL_prf (f,z,x,ty,q))
          | _ => make [] (inRule a y rule) (map go below) end)
      and binder make (n as Proof {rule,below,...}) z ofName =
        if z = y then n
        else if ofClass andalso isFree (stringOf z) value then
          let val s = another () in make [] (inRule a y (Prf_id (ofName (vari s)))) (map (go o instantiate (variable s) z) below) end
        else make [] (inRule a y rule) (map go below)
    in go n end

  (* ---- contexts and derivations ---- *)
  datatype context = Empty' | More of {id : int, first : tree, rest : context, code : Class.Expression, fact : Thm, length : int}
  val contexts = table 4096 : context table
  val contextCount = ref 0
  fun contextId Empty' = 0 | contextId (More {id,...}) = id
  fun lengthOf Empty' = 0 | lengthOf (More {length,...}) = length
  fun contextCode Empty' = emp | contextCode (More {code,...}) = code
  fun contextFact Empty' = R.lem_translated_empty_context | contextFact (More {fact,...}) = fact
  fun longer p g = remember contexts [idOf p,contextId g] (fn () =>
    (contextCount := !contextCount + 1;
     let val code = codeConstant (pr (codeOf p,contextCode g))
     in More {id = !contextCount,first = p,rest = g,code = code,length = lengthOf g + 1,
              (* [WHY] Named: each step below cites it, and its proof holds the sorts of all formulas in g. *)
              fact = named ("lem_context_" ^ Int.toString (!contextCount))
                       (apply (In code contextCodes) R.lem_translated_context [contextCode g,codeOf p] [contextFact g,sortFact p])} end))
  (* g is an end of h *)
  fun within g h = lengthOf g <= lengthOf h andalso
    (contextId g = contextId h orelse (case h of More {rest,...} => within g rest | Empty' => false))
  fun freeInContext _ Empty' = false | freeInContext y (More {first,rest,...}) = isFree y first orelse freeInContext y rest
  val freeContexts = table 4096 : Thm table
  fun notFreeInContext y g = remember freeContexts [nameNumber y,contextId g] (fn () => case g of
      Empty' => allE thm_not_free_in_empty_context [nameTerm y]
    | More {first,rest,code,...} => apply (SyntaxQuantifierKit.notFreeInContext (nameTerm y,code)) thm_not_free_in_longer_context
                                      [nameTerm y,codeOf first,contextCode rest] [notFree y first,notFreeInContext y rest])
  type derivation = {context : context, formula : tree, sequent : Thm}
  (* Forget the facts about codes when there are many.
     [WHY] Each one holds its whole proof, 4 kB, and most of them serve one theorem: without this, a proof of 4 million nodes needs 30 GB (GitHub #111).
     The trees stay, since their codes are constants, and a constant is defined only once. *)
  val forgotten = ref false                                                                (* forgetOlder has run since the last forgetFacts *)
  fun forgetOlder () = if !factCount < 300000 then () else
    let fun clear t = Array.modify (fn _ => []) t
    in factCount := 0; forgotten := true; clear freeFacts; clear images; clear freeContexts;
       Array.app (List.app (fn (_,Node {sort,...}) => sort := NONE)) trees end
  (* after a theorem; forgetOlder is for the middle of one, where the contexts stay: the derivations compare them by their numbers *)
  fun forgetFacts () = if !factCount < 300000 andalso not (!forgotten) then () else
    (factCount := 300000; forgetOlder (); forgotten := false; Array.modify (fn _ => []) contexts)
  datatype value = Derived of derivation | Schema of Large.Obj.Expression -> value

  val rulesUsed = ref ([] : (string * int ref) list)
  fun tally s = case List.find (fn (r,_) => r = s) (!rulesUsed) of
      SOME (_,k) => k := !k + 1 | NONE => rulesUsed := (s,ref 1) :: !rulesUsed

  val firstPart = fn Node {parts,...} => (case parts of Tree a :: _ => a | _ => no "a part")
  val secondPart = fn Node {parts,...} => (case parts of [_,Tree b] => b | _ => no "a part")
  fun isStep k (Node {step,...}) = step = k
in
  val (treeOfFormula,treeOfTerm,treeCode,constantDefinition) = (formulaTree,termTree,codeOf,definitionOf)
  val treeNumber = idOf
  fun implicationParts t = (firstPart t,secondPart t)
  fun formulaOf (Derived {formula,...}) = formula | formulaOf _ = no "a formula with a quantifier over formulas"
  (* a closed term, given by its code c and the fact that c is in TermCodes; an operator and a predicate at terms *)
  fun termWithCode (c,fact) =
    (treeCount := !treeCount + 1; Node {id = !treeCount,step = sOp,parts = [],code = c,free = [],coded = true,sort = ref (SOME fact)})
  fun argumentsTree ts = List.foldr (fn (t,l) => compound sCons [t,l]) nothing ts
  fun operatorTree s ts = treeOf sOp [Name' s,Tree (argumentsTree ts)]
  fun predicateTree s ts = treeOf sPred [Name' s,Tree (argumentsTree ts)]
  (* the facts about codes that are proved so far, by their kinds *)
  fun facts () =
    let fun all f t = Array.foldl (fn (l,r) => map (f o #2) l @ r) [] t
    in [("names",all (fn t => t) nameFacts),("inequalities of names",all (fn t => t) differences),("names not free",all (fn t => t) freeFacts),
        ("names not free in contexts",all (fn t => t) freeContexts),("substitutions",all #2 images),
        ("sorts",List.mapPartial (fn Node {sort,...} => !sort) (all (fn t => t) trees))] end
  fun statistics () = {nodes = !nodeCount,trees = !treeCount,names = !nameCount,contexts = !contextCount,
                       rules = map (fn (s,k) => (s,!k)) (!rulesUsed)}
  (* D : the class of the codes of the axioms;  member f : |- code of f in D, for a definition or a closed axiom f;
     keep nm th : th, the sequent for the theorem nm, with its name. ReflDec, Omnis, Credo and the axioms of Enc have no code and are refused. *)
  fun translate {D,member : Truth.Expression * Class.Expression -> Thm,keep : string -> Thm -> Thm} =
  let
    val suffix = case D of EInject (HC (CpSymbol (s,_,[]))) => s | _ => no "a class of axioms without a name"
    fun sequentAt (g,p) = In (pr (contextCode g,codeOf p)) (derivableSequents D)
    val rules = ref ([] : (string * SyntaxNamedCodeKit.rule) list)
    (* the named form of a rule for this D *)
    fun ruleAt lemma =
      let val nm = SyntaxNamedCodeKit.nameOf lemma in case List.find (fn (n,_) => n = nm) (!rules) of
          SOME (_,r) => r
        | NONE => let val r = SyntaxNamedCodeKit.specialised (nm ^ "_for_" ^ suffix) D (SyntaxNamedCodeKit.ruleOf lemma)
                  in rules := (nm,r) :: !rules; r end end
    val own = ref 0                                                                        (* the steps since the last named part, see recent *)
    fun rule goal name lemma ts facts = (tally name; own := !own + 1; applyRule (sequentAt goal) (ruleAt lemma) ts facts)
    fun into g (d as {context,formula,sequent} : derivation) : derivation =
      if contextId context = contextId g then d else
      case (context,g) of
        (Empty',_) => {context = g,formula = formula,sequent = rule (g,formula) "everywhere" R.lem_translated_everywhere [contextCode g,codeOf formula]
                         [contextFact g,sortFact formula,sequent]}
      | (_,More {first,rest,...}) =>
          let val {sequent,...} = into rest d
          in {context = g,formula = formula,sequent = rule (g,formula) "weaken" R.lem_translated_weaken [contextCode rest,codeOf formula,codeOf first]
                [contextFact rest,sortFact formula,sortFact first,sequent]} end
      | _ => no "a derivation outside its context"
    fun common ds = List.foldl (fn (d : derivation,g) => if lengthOf (#context d) > lengthOf g then #context d else g) Empty' ds
    (* a rule whose premises have one context *)
    fun step name lemma letters formula ds : derivation =
      let val g = common ds
      in {context = g,formula = formula,
          sequent = rule (g,formula) name lemma (contextCode g :: map codeOf letters)
                      (contextFact g :: map sortFact letters @ map (#sequent o into g) ds)} end
    (* g, for a derivation whose first formula p is to be discharged *)
    fun without p (d : derivation) = case #context d of
        g as More {first,rest,...} => if same (first,p) then rest else g | g => g
    fun over p g d = into (longer p g) d
    fun discharge p (d as {formula,...} : derivation) =
      let val g = without p d val f = implication (p,formula)
      in {context = g,formula = f,sequent = rule (g,f) "discharge" R.lem_translated_discharge [contextCode g,codeOf p,codeOf formula]
            [contextFact g,sortFact p,sortFact formula,#sequent (over p g d)]} end
    fun detach q d e = step "detach" R.lem_translated_detach [#formula (e : derivation),q] q [d,e]
    fun assumption p g : derivation = {context = longer p g,formula = p,sequent = rule (longer p g,p) "assumption" R.lem_translated_assumption [contextCode g,codeOf p] [contextFact g,sortFact p]}
    fun given f =
      let val t = formulaTree f val _ = if isCoded t then () else no "an axiom with a letter for a formula that has no schema on codes"
      in {context = Empty',formula = t,sequent = rule (Empty',t) "given" R.lem_translated_given [codeOf t] [sortFact t,member (f,codeOf t)]} end
    fun derived (Derived d) = d | derived (Schema _) = no "a formula with a quantifier over formulas inside a rule"
    (* the member number i of a conjunction, from 0 *)
    fun member' 0 (d : derivation) = let val c = #formula d in step "and_first" R.lem_translated_and_first [firstPart c,secondPart c] (firstPart c) [d] end
      | member' i d = let val c = #formula d in member' (i - 1) (step "and_second" R.lem_translated_and_second [firstPart c,secondPart c] (secondPart c) [d]) end
    fun orNext p rest d = step "or_first" R.lem_translated_or_first [p,rest] (compound sOr [p,rest]) [d]
    fun orLater p rest d = step "or_second" R.lem_translated_or_second [p,rest] (compound sOr [p,rest]) [d]
    fun exFalso q d = step "falsity" R.lem_translated_falsity [q] q [d]
    fun axiomFact lemma letters formula : derivation =
      {context = Empty',formula = formula,sequent = rule (Empty',formula) "axiom" lemma (map codeOf letters) (map sortFact letters)}
    (* the instance with the term s, from the derivation of a formula "for all x, p" *)
    fun instance s (Derived {context = h,formula = Node {parts = [Name' name,Tree p],...},sequent}) =
          let val (q,pair) = substitute name s p
          in Derived {context = h,formula = q,sequent = rule (h,q) "instance" R.lem_translated_instance
               [contextCode h,nameTerm name,codeOf s,codeOf p,codeOf q] [contextFact h,nameFact name,sortFact s,sortFact p,sortFact q,pair,sequent]} end
      | instance _ _ = no "an instance of a formula that is not a universal one"
    (* from th : |- Provable(D,code of t), and from derivations of "if p, then q" and of p *)
    fun ofCode t th = Derived {context = Empty',formula = t,sequent = fwd (unf def_provable_cert [D,codeOf t]) th}
    fun apply' (Derived d) (Derived e) = Derived (detach (secondPart (#formula d)) d e) | apply' _ _ = no "a step with a quantifier over formulas"
    (* the axiom number k of the group i, whose letters are read off from the formula *)
    fun connective (i,k) (f : tree) =
      let
        val a = firstPart val b = secondPart
        val lemma = List.nth (List.nth (R.connectiveAxioms,i),k)
        val letters = case (i,k) of
            (0,0) => [a f,a (b f)] | (0,1) => [a (a f),a (b (a f)),b (b (a f))]
          | (1,0) => [a (a f),b (a f)] | (1,1) => [a (a f),b (a f)] | (1,2) => [a f,a (b f)]
          | (2,0) => [a f,b (b f)] | (2,1) => [a f,a (b f)] | (2,2) => [a (a f),a (a (b f)),b (a f)]
          | (3,0) => [a (a f)] | (3,1) => [a (a f),b (a f)] | (3,2) => [b f] | (3,3) => [a f] | (3,4) => []
          | (4,0) => [a (a f),b (a f)] | (4,1) => [a (a f),b (a f)] | (4,2) => [a (a f),b (a f)]
          | _ => no "an axiom for a connective"
      in axiomFact lemma letters f end
    (* (p /\ q) --> p for the lists with two members: the rest is the list [q], so A4, A5, A7, A8 are derived *)
    fun curried p k = Derived (discharge p (k (assumption p Empty')))
    fun lists name (f : tree) =
      let
        val a = firstPart val b = secondPart
        fun under g p k = let val d = k (longer p g) (assumption p g) in discharge p d end
        fun emptyAnd () = connective' ()
        and connective' () = axiomFact (List.nth (List.nth (R.connectiveAxioms,1),3)) [] (compound sAnd0 [])
      in case name of
           "A4" => under Empty' (a f) (fn _ => fn d => member' 1 d)
         | "A5" => under Empty' (a f) (fn g => fn d => under g (a (b f)) (fn _ => fn e =>
                     let val c = b (b f) in pair (a c) (b c) d (pair (a (b c)) (b (b c)) e (emptyAnd ())) end))
         | "A7" => under Empty' (a f) (fn _ => fn d => let val c = b f in orLater (a c) (b c) (orNext (a (b c)) (b (b c)) d) end)
         | "A8" => under Empty' (a f) (fn g => fn d => under g (a (b f)) (fn g => fn e => under g (a (b (b f))) (fn g => fn c =>
                     let val r = b (a f) val (p,q) = (a (a f),a (a (b f)))
                     in cases r [(p,detach r d (assumption p g)),(q,detach r e (assumption q g))] c end)))
         | _ => no name end
    and pair p q d e = step "and_pair" R.lem_translated_and_pair [p,q] (compound sAnd [p,q]) [d,e]
    (* c : a disjunction;  a derivation of r for each member, in a context that may begin with the member *)
    and cases r ((p,d) :: rest) (c : derivation) =
          let
            val others = secondPart (#formula c)
            val g0 = common [c,{context = without p d,formula = r,sequent = #sequent d}]
            val g0 = List.foldl (fn ((p,d),g) => common [{context = g,formula = r,sequent = #sequent d},
                                                         {context = without p d,formula = r,sequent = #sequent d}]) g0 rest
            val later = cases r rest (assumption others g0)
          in {context = g0,formula = r,sequent = rule (g0,r) "or_cases" R.lem_translated_or_cases (contextCode g0 :: map codeOf [p,others,r])
                ([contextFact g0,sortFact p,sortFact others,sortFact r,#sequent (moved p g0 d),#sequent (moved others g0 later),#sequent (into g0 c)])} end
      | cases r [] c = step "or_none" R.lem_translated_or_none [r] r [c]
    (* d, in a context p, g or an end of g, moved into p, g0 *)
    and moved p g0 (d : derivation) =
          if within (#context d) (longer p g0) then into (longer p g0) d
          else detachAll p g0 d
    and detachAll p g0 d =
          let val i = into g0 (discharge p d) in detach (#formula d) (into (longer p g0) i) (assumption p g0) end
    (* the pedestal axioms A0, ... as values: a formula with quantifiers over formulas waits for its instances *)
    fun schema f make = case f of
        EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (x,ty),body))))) =>
          if ty = TClass then make f else Schema (fn a => schema (substituted a x body) make)
      | _ => make f
    val translated = ref ([] : (string * value) list)
    fun ofTree make f = let val t = formulaTree f in if isCoded t then Derived (make t) else no "an axiom at a formula without a code" end
    (* [WHY] A long proof is made in parts: a derivation that took 30 steps or more gets a name, and its proof is checked and released. A shorter one
       stays in the table recent for a while and is then made again when it is needed. The table of all derivations held every step of a theorem,
       and the 359,000 nodes of thm_derives_substitution_pairs did not fit into 13 GB (GitHub #111). *)
    val recent = table 16384 : derivation list ref table
    val recentCount = ref 0
    val memo = table 65536 : derivation list ref table
    val schemas = table 16384 : value table
    val instancesMade = ref ([] : value table list)
    fun lookup env t = case List.find (fn (p,_) => same (p,t)) env of SOME (_,v) => v
      | NONE => no "a hypothesis without a value"
    (* the value of the node, for values env of its hypotheses, each in an end of the context g *)
    fun value env g (n as Proof {id,rule = Prf_id rule,below,...}) : value =
      let val formula = conclusion n
      in if not (isCoded formula) then remember schemas [id,contextId g] (fn () => case make env g n of
              Schema f => let val made = table 16 in instancesMade := made :: !instancesMade; Schema (fn a => remember made [idOf (valueTree a)] (fn () => f a)) end
            | v => v)
         else
           (* [WHY] The tables are for formulas, not for nodes: a derivation of the same formula in an end of g serves for each node, and a proof
              with its aliases opened proves the same facts again and again (GitHub #111). So does a hypothesis with a value. *)
           case List.find (fn (p,_) => same (p,formula)) env of SOME (_,v as Derived _) => v | _ =>
           let val key = [idOf formula]
               val clash = case rule of
                   PForaR_prf (_,y,_,_,_) => freeInContext (stringOf y) g | PExisL_prf (_,y,_,_,_) => freeInContext (stringOf y) g | _ => false
               fun known t = case find t key of SOME l => !l | NONE => []
               fun add t d = let val l = remember t key (fn () => ref []) in l := d :: !l end
               fun fits (d : derivation) = within (#context d) g
               fun compute () =
                 let val before = !own val () = own := 1
                     val d as {context,formula,sequent} = derived ((if clash then apart else make) env g n)
                 in if !own >= 30 then
                      let val d = {context = context,formula = formula,sequent = keep "part" sequent} in own := before; add memo d; forgetOlder (); d end
                    else (own := before + !own; recentCount := !recentCount + 1;
                          if !recentCount mod 5000 = 0 then Array.modify (fn _ => []) recent else (); add recent d; d) end
           in Derived (case List.find fits (known memo) of SOME d => d | NONE => (case List.find fits (known recent) of SOME d => d | NONE => compute ())) end
      end
    (* The new name of the last rule is free in g, not in the hypotheses of the sequent, which are fewer: the node is translated in a context
       of its own, made of these hypotheses, and they are discharged and replaced by their values.
       [WHY] The proof below could get another name instead, but a name inside an instance of a letter for a formula is not always this one. *)
    and apart env g n =
      let
        fun distinct [] = [] | distinct (p :: ps) = p :: distinct (List.filter (fn q => not (same (p,q))) ps)
        val hypotheses = List.filter isCoded (distinct (#1 (sequentOf n)))
        val (own,env') = List.foldl (fn (p,(g,env)) => (longer p g,(p,Derived (assumption p g)) :: env))
          (Empty',List.filter (fn (_,Schema _) => true | _ => false) env) hypotheses
        fun closed (d : derivation,ps) = case #context d of
            Empty' => (d,ps) | More {first,...} => closed (discharge first d,first :: ps)
        val (d,ps) = closed (derived (make env' own n),[])
      in Derived (List.foldl (fn (p,d) => detach (secondPart (#formula d)) d (derived (lookup env p))) d ps) end
    and make env g (n as Proof {rule = Prf_id last,below,...}) : value =
      let
        fun get t = lookup env t
        fun sub i = List.nth (below,i)
        fun d env i = derived (value env g (sub i))
        fun formula () = conclusionOf n
        fun ax make' = schema (formula ()) (ofTree make')
        fun unsupported () = no ("the rule " ^ ThmWithPrf.rule_name (Prf_id last))
      in case last of
          PWeakening_prf _ => value env g (sub 0)
        | PWeak_prf _ => value env g (sub 0)
        | PInCtx_prf _ => value env g (sub 0)
        | PInT_prf _ => value env g (sub 0)
        | PIdent_prf _ => get (conclusion n)
        | PCut_prf _ => value ((conclusion (sub 0),value env g (sub 0)) :: env) g (sub 1)
        | PMP_prf _ =>
            let val (minor,major) = (d env 0,d env 1) val q = conclusion n
            in Derived (detach q major minor) end
        | PImplR_prf _ =>
            let val p = firstHypothesis (sub 0)
            in Derived (discharge p (derived (value ((p,Derived (assumption p g)) :: env) (longer p g) (sub 0)))) end
        | PImplL_prf _ =>
            let val p = conclusion (sub 0) val q = firstHypothesis (sub 1)
            in value ((q,Derived (detach q (derived (get (implication (p,q)))) (d env 0))) :: env) g (sub 1) end
        | PConjL_prf (fs,gs,_) =>
            let val p = firstHypothesis (sub 0)
                val c = conjunctionOf (map (formulaTree o mk_anti) fs @ [p] @ map (formulaTree o mk_anti) gs)
            in value ((p,Derived (member' (length fs) (derived (get c)))) :: env) g (sub 0) end
        | PConjR_prf _ => Derived (List.foldr (fn (n,rest) =>
              let val e = derived (value env g n) in pair (#formula e) (#formula rest) e rest end)
            (axiomFact (List.nth (List.nth (R.connectiveAxioms,1),3)) [] (compound sAnd0 [])) below)
        | PDisjR_prf (fs,gs,_) =>
            let val e = d env 0
                fun build [] = orNext (#formula e) (disjunctionOf (map (formulaTree o mk_anti) gs)) e
                  | build (f :: fs) = let val rest = build fs in orLater (formulaTree (mk_anti f)) (#formula rest) rest end
            in Derived (build fs) end
        | PDisjL_prf _ =>
            let val ps = map firstHypothesis below val c = derived (get (disjunctionOf ps)) val r = conclusion n
            in Derived (cases r (ListPair.map (fn (p,b) => (p,derived (value ((p,Derived (assumption p g)) :: env) (longer p g) b))) (ps,below)) c) end
        | PNegL_prf _ =>
            let val e = d env 0
                val f = step "neg_elim" R.lem_translated_neg_elim [#formula e] falsity [derived (get (negation (#formula e))),e]
                val q = conclusion n
            in Derived (if same (q,falsity) then f else exFalso q f) end
        | PNegR_prf _ =>
            let val p = firstHypothesis (sub 0) val e = derived (value ((p,Derived (assumption p g)) :: env) (longer p g) (sub 0)) val h = without p e
            in Derived {context = h,formula = negation p,sequent = rule (h,negation p) "neg_intro" R.lem_translated_neg_intro [contextCode h,codeOf p]
                 [contextFact h,sortFact p,#sequent (over p h e)]} end
        | PForaL_prf (f,a,x,_) =>
            let
              val all = quantified sAll (Fm_TyBound_id (TyBound_id (TyVariable_id (x,typeof a),mk_anti f)))
              val particular = formulaTree (substituted a x (mk_anti f))
              val v = case get all of
                  Schema s => s a
                | e => instance (case a of EInject (HLO (VClass t)) => termTree t | _ => no "an instance of another sort") e
            in value ((particular,v) :: env) g (sub 0) end
        | PExisR_prf (f,a,x,_) =>
            let val s = case a of EInject (HLO (VClass t)) => termTree t | _ => no "a witness of another sort"
                val name = stringOf x val p = formulaTree (mk_anti f) val (q,pair) = substitute name s p val e = d env 0 val h = #context e
            in Derived {context = h,formula = treeOf sEx [Name' name,Tree p],sequent = rule (h,treeOf sEx [Name' name,Tree p]) "witness" R.lem_translated_witness
                 [contextCode h,nameTerm name,codeOf s,codeOf p,codeOf q] [contextFact h,nameFact name,sortFact s,sortFact p,sortFact q,pair,#sequent e]} end
        | PForaR_prf (f,y,x,ty,_) =>
            if ty <> TClass orelse not (isCoded (formulaTree (mk_anti f))) then
              let val Proof {waiting,...} = n
              in Schema (fn a => value env g (List.foldl (fn ((b,z),n) => instantiate b z n) (instantiate a y (sub 0)) waiting)) end
            else
              let
                val name = stringOf x val p = formulaTree (mk_anti f)
                val new = stringOf y val e = d env 0 val h = #context e
              in
                 let val (q,facts) = fresh name new p
                 in Derived {context = h,formula = treeOf sAll [Name' name,Tree p],sequent = rule (h,treeOf sAll [Name' name,Tree p]) "generalize" R.lem_translated_generalize
                      [contextCode h,nameTerm name,nameTerm new,codeOf p,codeOf q]
                      (contextFact h :: facts @ [notFreeInContext new h,#sequent e])} end end
        | PExisL_prf (f,y,x,_,_) =>
            let
              val name = stringOf x val new = stringOf y val p = formulaTree (mk_anti f) val some = treeOf sEx [Name' name,Tree p]
              val (q,facts) = fresh name new p
              val c = derived (get some)
              val e = derived (value ((q,Derived (assumption q g)) :: env) (longer q g) (sub 0))
              val r = #formula e
              val h = common [c,{context = without q e,formula = r,sequent = #sequent e}]
            in Derived {context = h,formula = r,sequent = rule (h,r) "choose" R.lem_translated_choose
                 [contextCode h,nameTerm name,nameTerm new,codeOf p,codeOf q,codeOf r]
                 (contextFact h :: facts @ [sortFact r,notFreeInContext new h,notFree new r,#sequent (into h c),#sequent (moved q h e)])} end
        | PAxiom_prf (name,vars) =>
            (case (name,vars) of
                 ("axm_prop_weakening",[]) => ax (connective (0,0))
               | ("axm_prop_frege",[]) => ax (connective (0,1))
               | ("axm_prop_conj_left",[]) => ax (connective (1,0))
               | ("axm_prop_conj_right",[]) => ax (lists "A4")
               | ("axm_prop_conj_intro",[]) => ax (lists "A5")
               | ("axm_prop_disj_left",[]) => ax (connective (2,0))
               | ("axm_prop_disj_right",[]) => ax (lists "A7")
               | ("axm_prop_disj_elim",[]) => ax (lists "A8")
               | ("axm_prop_neg_elim",[]) => ax (connective (3,0))
               | ("axm_prop_neg_intro",[]) => ax (connective (3,1))
               | ("axm_prop_ex_falso",[]) => ax (connective (3,2))
               | ("axm_prop_excluded_middle",[]) => ax (connective (3,3))
               | ("axm_prop_verum",[]) => ax (connective (3,4))
               | ("axm_prop_iff_forward",[]) => ax (connective (4,0))
               | ("axm_prop_iff_backward",[]) => ax (connective (4,1))
               | ("axm_prop_iff_intro",[]) => ax (connective (4,2))
               | ("axm_comprehension_elim",[x]) => ax (comprehension 0 x)
               | ("axm_comprehension_intro",[x]) => ax (comprehension 1 x)
               | ("axm_discourse_non_empty",[]) => unsupported ()
               | (_,[]) => Derived (given (formula ()))
               | _ => unsupported ())
        | PPedestalDef_prf _ => Derived (given (formula ()))
        | PThm_prf nm => theorem nm
        | _ => unsupported ()
      end
    and fresh x y p =
      let val (q,pair) = substitute x (treeOf sVar [Name' y]) p val all = treeOf sAll [Name' x,Tree p]
      in (q,[nameFact x,nameFact y,sortFact p,sortFact q,pair,notFree y all]) end
    and comprehension k x f =
      let val p = if k = 0 then secondPart (secondPart f) else firstPart (secondPart (secondPart f)) val name = stringOf x
      in {context = Empty',formula = f,sequent = rule (Empty',f) "axiom" (List.nth (R.comprehensionAxioms,k)) [nameTerm name,codeOf p] [nameFact name,sortFact p]} end
    (* a cited theorem is one named theorem for the codes; with a quantifier over formulas it is translated at each instance *)
    and theorem nm = case List.find (fn (m,_) => m = nm) (!translated) of
        SOME (_,v) => v
      | NONE =>
          let val v = ofProof nm (ThmWithPrf.prf (ThmWithPrf.named_theorem nm)) in translated := (nm,v) :: !translated; v end
    and ofProof nm p =
      named' nm (value [] Empty' (nodeOf p))
    (* [WHY] An instance of a cited theorem gets a name too: forget deletes the tables of the instances, which hold their proofs. *)
    and named' nm (Derived {context,formula,sequent}) = Derived {context = context,formula = formula,sequent = keep nm sequent}
      | named' nm (Schema f) = let val known = table 16 in Schema (fn a => remember known [idOf (valueTree a)] (fn () => named' nm (f a))) end
    (* [WHY] The nodes of a finished proof do not come back, but these tables keep all their sequents: gigabytes for a large proof *)
    fun forget () = let fun clear t = Array.modify (fn _ => []) t in clear memo; clear recent; clear schemas; clear instances; List.app clear (!instancesMade); forgetFacts () end
  in {named = theorem,proof = fn nm => ofProof nm,forget = forget,instance = instance,ofCode = ofCode,apply = apply'} end
  fun provableByCode D (Derived {context = Empty',formula,sequent}) = bwd (unf def_provable_cert [D,codeOf formula]) sequent
    | provableByCode _ _ = no "a theorem with a quantifier over formulas has no code"
  (* th : |- Provable(D,c), for the constant c of a code, becomes |- Provable(D,code), for a code that is the same when it is written out.
     [WHY] By the equality of the parts, and one rewrite at the end: adapt rewrites the whole statement for each constant, which for the code of
     a long axiom took more than 10 GB. *)
  fun provableAt (D,code) th =
    let
      val c = case concl th of EInject (HP (TpSymbol (_,_,[_,EInject (HLO (VClass c))]))) => c | _ => no "no statement about Provable"
      val (short,same) = (SyntaxImageKit.writtenBy (Option.map #1 o definitionOf) c,SyntaxImageKit.written code)
      val _ = if #2 (dest_eq (concl short)) = #2 (dest_eq (concl same)) then () else no "a derivation of another formula"
    in rw (eqTrans short (eqSym same)) (SyntaxProvabilityKit.provable (D,code)) th end
  fun codeOfFormula f = codeOf (formulaTree f)
  fun sortOfFormula f = sortFact (formulaTree f)
end
end;
