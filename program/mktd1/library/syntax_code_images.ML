(* Substitution in codes that are written with symbols, GitLab #8557 (plan 10, step 4.7).

   CodeImage(x,s,K,a,b)     a and b are in the class K of codes, and putting s for x takes a to b.
   [WHY] A code such as MembershipCode(PairCode(s,t),r) is short; written out down to the bits of the names it is long. The image of f(a1,...,an)
   is f(b1,...,bn), by one lemma for each symbol f, so a proof about a written code has one step for each symbol. Before, each substitution
   went through the code written out, and the instance of a formula with eight quantifiers had about 15000 inferences. *)
use "mktd1/library/syntax_code_substitution.ML";
use "mktd1/library/syntax_calculus.ML";
structure SyntaxImageKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit
       SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxCodeSubstitutionKit
  val (vK,vt) = (vari "K",vari "t")
  fun subject m = #1 (dest_in (concl m))
  fun arguments vals = map (fn EInject (HLO (VClass t)) => t | _ => err "a code with an argument that is no class term") vals
  fun sideOf eq = #2 (dest_eq (concl eq))
  fun isRefl eq = let val (a,b) = dest_eq (concl eq) in a = b end
  fun classOf sort = sortClass leastClasses sort
  fun codeImage (x,s,K,a,b) = EInject (HP (TpSymbol ("CodeImage",false,map lo [x,s,K,a,b])))
in
  val codeImageDef = PedestalDefinitions.new_pred_definition {
    name = "def_code_image", params = [vx,vs,vK,vari "a",vari "b"], extra_bound = [],
    lhs = fn [x,s,K,a,b] => codeImage (x,s,K,a,b) | _ => err "CodeImage arity",
    rhs = fn [x,s,K,a,b] => (fn _ => conjAll [In a K,In b K,In (pr (a,b)) (substitutionPairs (x,s))]) | _ => err "CodeImage arguments" }

  (* ---- the symbols of codes ---- *)
  (* the symbol f, and f(ts) = the next form of the code
     [WHY] A reference: a later file that names more codes adds them with defineCodes *)
  val codeDefinitions = ref ([] : (string * (Class.Expression list -> Thm)) list)
  fun defineCodeBy symbol form = codeDefinitions := (symbol,form) :: !codeDefinitions
  fun defineCodes certs = List.app (fn (symbol,cert) => defineCodeBy symbol (unf cert)) certs
  (* the symbols f for which the image of f(ts) is f(images of ts), with the sorts of the arguments and of the code *)
  val uniformCodes = ref ([] : (string * (sort list * sort)) list)
  fun uniform entries = uniformCodes := entries @ !uniformCodes
  val _ = defineCodes
    [("VariableCode",def_variable_code_cert),("MembershipCode",def_membership_code_cert),("EqualityCode",def_equality_code_cert),
     ("EqualityName",def_equality_name_cert),("ImplicationCode",def_implication_code_cert),("NegationCode",def_negation_code_cert),
     ("UniversalCode",def_universal_code_cert),("EmptySetCode",emptySetDef),("NumeralCode",numeralDef),("PairCode",pairDef)]
  val _ = uniform
    [("MembershipCode",([Term,Term],Formula)),("EqualityCode",([Term,Term],Formula)),("ImplicationCode",([Formula,Formula],Formula)),
     ("NegationCode",([Formula],Formula)),("PairCode",([Term,Term],Term))]
  fun lookup table symbol = Option.map #2 (List.find (fn (s,_) => s = symbol) (!table))
  fun symbolOf t = case t of
      EInject (HC (CpSymbol (s,_,vals))) => (case lookup codeDefinitions s of SOME _ => SOME (s,arguments vals) | NONE => NONE)
    | _ => NONE
  (* prove at fresh variables, for all of them *)
  fun forAll n prove =
    let val vs = List.tabulate (n,fn _ => DefGen.fresh_var ())
    in List.foldr (fn (v,th) => allI v th) (prove (map EVar vs)) vs end
  (* |- t = t', where t' has pairs only down to the terms u without a form: definition u is |- u = the next form of u, or NONE.
     [WHY] By the equality of the parts, not by rewriting in the whole term: that costs the size of the whole for each symbol. *)
  fun writtenBy definition t =
    let
      val table = ref (fn _ => err "writtenBy")
      fun go t =
        let val (first,second) = pairParts t val (first,second) = (!table first,!table second)
        in if isRefl first andalso isRefl second then eqRefl [] t
           else use (use (allE lem_dunaev_pair_equal [#1 (dest_eq (concl first)),#1 (dest_eq (concl second)),sideOf first,sideOf second]) first) second end
        handle NotAPair => (case definition t of SOME def => eqTrans def (!table (sideOf def)) | NONE => eqRefl [] t)
      val () = table := remembered go
    in !table t end
  (* the same for the symbols of codeDefinitions: t' has the names and the variables of t *)
  val written = writtenBy (fn t => Option.map (fn (s,ts) => valOf (lookup codeDefinitions s) ts) (symbolOf t))
  (* The form of a code that is a pair with the tag of the quantifier, a code v of a variable, and p:  |- the code = UniversalCode(name,p) *)
  local
    fun nameOf v =
      let val (tag,n) = pairParts (sideOf (written v)) in if tag = num (tagOf "variable") then SOME n else NONE end
      handle NotAPair => NONE
    val swapped = remembered (fn (v,n) => forAll 1 (fn [p] =>
        eqTrans (equalPairs (eqRefl [] (num (tagOf "forall"))) (equalPairs (written v) (eqRefl [] p))) (eqSym (unf def_universal_code_cert [n,p]))
      | _ => err "universalForm")) : Class.Expression * Class.Expression -> Thm
  in
    fun universalForm cert ts = case ts of
        [v,p] => (case nameOf v of SOME n => eqTrans (unf cert [v,p]) (allE (swapped (v,n)) [p]) | NONE => unf cert ts)
      | _ => err "universalForm"
  end
  (* |- t = u, for two codes that are the same when they are written out *)
  fun sameCode t u =
    let val (a,b) = (written t,written u) in if sideOf a = sideOf b then eqTrans a (eqSym b) else err "sameCode: two different codes" end

  (* ---- the images ---- *)
  fun imageI (x,s,K) (first,second,pair) =
    bwd (unf codeImageDef [x,s,K,subject first,subject second]) (joinAnd [first,second,pair])
  fun imageE th = case concl th of
      EInject (HP (TpSymbol (_,_,vals))) => splitAnd 3 (fwd (unf codeImageDef (arguments vals)) th)
    | _ => err "CodeImage"
  fun target th = subject (List.nth (imageE th,1))
  (* the three facts for a = a' and b = b', from those for a' and b' *)
  fun moved (x,s,K) eqA eqB (first,second,pair) =
    let val (a,_) = dest_eq (concl eqA) and (b,_) = dest_eq (concl eqB)
        val R = substitutionPairs (x,s)
    in imageI (x,s,K) (rw (eqSym eqA) (In a K) first,rw (eqSym eqB) (In b K) second,
                       rw (eqSym eqB) (In (pr (a,b)) R) (rw (eqSym eqA) (In (pr (a,sideOf eqB)) R) pair)) end
  (* any class term s, about which nothing is known *)
  fun anyValue s : value = {isTerm = Ident Fau (In s termCodes),notFree = fn _ => NONE}
  fun snake symbol = String.translate (fn c => if Char.isUpper c then "_" ^ str (Char.toLower c) else str c) symbol
  (* the laws below for one symbol.  [WHY] Named lemmas: the instance of a formula with eight quantifiers uses them some hundred times, and
     the pedestal reads the proof of an unnamed law again at each use.  Only the law of a symbol with more than four arguments has no name:
     its statement would exceed the limit of 160 symbols. *)
  (* for all x, s, a1, ..., b1, ...: if b1, ... are the images of a1, ..., then f(b1,...) is the image of f(a1,...) *)
  val uniformImage = remembered (fn symbol =>
    let
      val (sorts,result) = valOf (lookup uniformCodes symbol)
      val n = length sorts
      fun prove (x :: s :: rest) =
            let
              val (xs,ys) = (List.take (rest,n),List.drop (rest,n))
              val premises = ListPair.map (fn (sort,(a,b)) => codeImage (x,s,classOf sort,a,b)) (sorts,ListPair.zip (xs,ys))
            in suppose [] (conjAll premises) (fn h =>
                 let
                   val given = ListPair.map (fn (a,th) => (a,case imageE th of [f,g,m] => (f,g,m) | _ => err symbol)) (xs,splitAnd n h)
                   fun known (_,c) = Option.map #2 (List.find (fn (a,_) => a = c) given)
                   val (eqA,eqB) = (written (codeSymbol symbol xs),written (codeSymbol symbol ys))
                   val facts as (_,second,_) = substituteBy known [] (anyValue s) x result (sideOf eqA)
                 in if subject second = sideOf eqB then moved (x,s,classOf result) eqA eqB facts else err ("the image of " ^ symbol) end) end
        | prove _ = err symbol
    in if n > 4 then forAll (2 + 2 * n) prove
       else law ("lem" ^ snake symbol ^ "_image") ([vx,vs] @ List.take (map vari ["a","b","c","d"],n) @ List.take (map vari ["u","v","w","p"],n)) prove end)
       : string -> Thm
  (* for all x and s, a code without variables is its own image; named, if it is a numeral or a symbol without arguments *)
  val constantImage = remembered (fn (sort,t) =>
      let fun prove [x,s] = let val eq = written t in moved (x,s,classOf sort) eq eq (substituteBy (fn _ => NONE) [] (anyValue s) x sort (sideOf eq)) end
            | prove _ = err "constantImage"
      in case symbolOf t of
           SOME (symbol,[]) => law ("lem" ^ snake symbol ^ "_image") [vx,vs] prove
         | SOME ("NumeralCode",[n]) => law ("lem_numeral_code_" ^ stringOfName n ^ "_image") [vx,vs] prove
         | _ => forAll 2 prove end) : sort * Class.Expression -> Thm
  val lem_variable_code_image = law "lem_variable_code_image" [vx,vs] (fn [x,s] =>
      suppose [] (And (In x nameCodes) (In s termCodes)) (fn h =>
        moved (x,s,termCodes) (unf def_variable_code_cert [x]) (eqRefl [] s) (SyntaxCodeSubstitutionKit.variableImage (andE2 h) (andE1 h)))
    | _ => err "lem_variable_code_image")
  val lem_other_variable_code_image = law "lem_other_variable_code_image" [vx,vs,vy] (fn [x,s,y] =>
      suppose [] (And (In y nameCodes) (Neg (Eq y x))) (fn h =>
        let val eq = unf def_variable_code_cert [y] in moved (x,s,termCodes) eq eq (otherVariableImage (x,s) (andE1 h) (andE2 h)) end)
    | _ => err "lem_other_variable_code_image")
  val lem_closed_code_image = law "lem_closed_code_image" [vx,vs,vt] (fn [x,s,t] =>
      suppose [] (And (In t termCodes) (In t (notFreeCodes x))) (fn h =>
        imageI (x,s,termCodes) (andE1 h,andE1 h,use (allE thm_substitution_not_free [x,s,t]) (andE2 h)))
    | _ => err "lem_closed_code_image")
  (* below the quantifier for another name y, which is not free in s *)
  val lem_universal_code_image = law "lem_universal_code_image" [vx,vs,vy,vp,vq] (fn [x,s,y,p,q] =>
      suppose [] (conjAll [In y nameCodes,Neg (Eq y x),In s (notFreeCodes y),codeImage (x,s,formulaCodes,p,q)]) (fn h =>
        case splitAnd 4 h of
          [yName,different,free,image] =>
            let val (eqA,eqB) = (unf def_universal_code_cert [y,p],unf def_universal_code_cert [y,q])
            in moved (x,s,formulaCodes) eqA eqB (quantifierImage (x,s) yName different free (imageE image)) end
        | _ => err "lem_universal_code_image")
    | _ => err "lem_universal_code_image")
  (* |- CodeImage(x,s,K,t,u), for the code x of a name, the closed term s, and a code t of this sort. The symbols of t that are not uniform are
     replaced by their definitions in u *)
  fun images known (x,value : value) =
    let
      val s = subject (#isTerm value)
      val table = ref (fn _ => err "images")
      fun go (sort,t) =
        case isKnown known (sort,t) of
          SOME v => use (allE lem_closed_code_image [x,s,t]) (both (#isTerm v) (closedFact v x))
        | NONE =>
            (case symbolOf t of
               NONE => err "images: a code that is not written with symbols"
             | SOME ("VariableCode",[n]) =>
                 if n = x then use (allE lem_variable_code_image [x,s]) (both (nameFact x) (#isTerm value))
                 else use (allE lem_other_variable_code_image [x,s,n]) (both (nameFact n) (namesDiffer n x))
             | SOME ("UniversalCode",[y,p]) =>
                 let val image = !table (Formula,p)
                 in use (allE lem_universal_code_image [x,s,y,p,target image])
                      (joinAnd [nameFact y,namesDiffer y x,closedFact value y,image]) end
             | SOME (symbol,ts) =>
                 (case lookup uniformCodes symbol of
                    SOME (sorts,_) =>
                      let val all = ListPair.map (!table) (sorts,ts)
                      in use (allE (uniformImage symbol) ([x,s] @ ts @ map target all)) (joinAnd all) end
                  | NONE =>
                      let val eq = valOf (lookup codeDefinitions symbol) ts val u = sideOf eq
                      in case symbolOf u of
                           SOME _ => let val image = !table (sort,u)
                                     in rw (eqSym eq) (codeImage (x,s,classOf sort,t,target image)) image end
                         | NONE => allE (constantImage (sort,t)) [x,s] end))
      val () = table := remembered go
    in !table end
  (* for all a1, ... of the right sorts, f(a1,...) has its sort *)
  val knownSorts = [("MembershipCode",thm_membership_code_is_formula),("EqualityCode",thm_equality_code_is_formula),
    ("ImplicationCode",thm_implication_code_is_formula),("NegationCode",thm_negation_code_is_formula)]
  val uniformSort = remembered (fn symbol => case List.find (fn (s,_) => s = symbol) knownSorts of SOME (_,th) => th | NONE =>
    let val (sorts,result) = valOf (lookup uniformCodes symbol)
    in law ("lem" ^ snake symbol ^ "_has_sort") (List.take (map vari ["a","b","c","d","e","k"],length sorts)) (fn ts =>
         suppose [] (conjAll (ListPair.map (fn (t,sort) => In t (classOf sort)) (ts,sorts))) (fn h =>
           let val facts = splitAnd (length sorts) h val eq = written (codeSymbol symbol ts)
           in rw (eqSym eq) (In (codeSymbol symbol ts) (classOf result))
                (codeFactBy (fn (_,c) => List.find (fn f => subject f = c) facts) (result,sideOf eq)) end)) end) : string -> Thm
  (* a code that is a symbol without arguments has its sort *)
  val constantSort = remembered (fn (sort,symbol) =>
    let val t = codeSymbol symbol [] val eq = written t
    in DefGen.verify ("lem" ^ snake symbol ^ "_has_sort") (rw (eqSym eq) (In t (classOf sort)) (codeFact (sort,sideOf eq))) end) : sort * string -> Thm
  (* |- t in its class, for a code t of this sort *)
  fun sortFact known =
    let
      val table = ref (fn _ => err "sortFact")
      fun byWriting (sort,t) = let val eq = written t in rw (eqSym eq) (In t (classOf sort)) (codeFactWith known (sort,sideOf eq)) end
      fun go (sort,t) =
        case (isKnown known (sort,t),symbolOf t) of
          (SOME v,_) => #isTerm v
        | (NONE,SOME (symbol,[])) => constantSort (sort,symbol)
        | (NONE,SOME (symbol,ts as _ :: _)) =>
            (case lookup uniformCodes symbol of
               SOME (sorts,_) => use (allE (uniformSort symbol) ts) (joinAnd (ListPair.map (!table) (sorts,ts)))
             | NONE => byWriting (sort,t))
        | _ => byWriting (sort,t)
      val () = table := remembered go
    in !table end

  (* ---- the instances of a closed formula, whose codes may be variables ---- *)
  fun provableParts f = case f of
      EInject (HP (TpSymbol ("Provable",_,[EInject (HLO (VClass D)),EInject (HLO (VClass p))]))) => (D,p) | _ => err "Provable"
  (* From  whole : Provable(D,<code of a closed formula "for all x, ...: if p1, then if p2, ... then q">),  values : the class terms for
     x, ...,  facts : Provable(D,p1), Provable(D,p2), ... at these terms:  Provable(D,goal), for goal, the code of q at these terms;
     known : the other class terms in the formula. *)
  fun derive gl D known values whole facts goal =
    let
      val known = known @ values
      fun sequent p = In (pr (emp,p)) (derivableSequents D)
      fun inside th = let val (_,p) = provableParts (concl th) in (p,lift gl (fwd (provableIff (D,p)) th)) end
      (* the formula in the form f(ts), by the definitions of the symbols in front *)
      fun headed f (p,th) = case symbolOf p of
          NONE => err ("derive: no " ^ f)
        | SOME (symbol,ts) => if symbol = f then (ts,th) else
            let val eq = valOf (lookup codeDefinitions symbol) ts in headed f (sideOf eq,rw eq (sequent (sideOf eq)) th) end
      fun one (value : value,d) =
        case headed "UniversalCode" d of
          ([x,p],th) =>
            (case imageE (images known (x,value) (Formula,p)) of
               [pF,qF,pair] =>
                 let val (s,q) = (subject (#isTerm value),subject qF)
                     val instance = bwd (unf def_term_instance_cert [x,s,p,q]) (joinAnd [nameFact x,#isTerm value,pF,qF,pair])
                 in (q,#sequent (SyntaxCalculusKit.instance D (x,s,p,q) qF instance {context = [],formula = qF,sequent = th})) end
             | _ => err "derive")
        | _ => err "derive"
      val formula = sortFact known
      fun into p (q,th) = if p = q then th else rw (sameCode q p) (sequent p) th
      fun detached (fact,d) =
        case headed "ImplicationCode" d of
          ([p,q],th) =>
            let val (pF,qF) = (formula (Formula,p),formula (Formula,q))
            in (q,#sequent (SyntaxCalculusKit.detach D qF {context = [],formula = qF,sequent = th} {context = [],formula = pF,sequent = into p (inside fact)})) end
        | _ => err "derive"
      val th = List.foldl detached (List.foldl one (inside whole) values) facts
    in bwd (provableIff (D,goal)) (into goal th) end
end
end;
val def_code_image_cert = SyntaxImageKit.codeImageDef;
