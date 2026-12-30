(* Steps on ordinals, class functions and stages, for the library files written in SML. The theorems behind them are in
   mktd1/theories/ordinal_unions.mktd1, class_function_values.mktd1, stage_equations.mktd1 and stage_functions.mktd1. *)
use "mktd1/library/stage_laws.ML";
use "mktd1/library/ordinal_induction.ML";
use "mktd1/library/stage_and_rank_graphs.ML";
use "mktd1/theories/ordinal_unions.mktd1";
use "mktd1/theories/ordinals_inductive.mktd1";
use "mktd1/theories/class_function_values.mktd1";
use "mktd1/theories/stage_equations.mktd1";
structure VonNeumannStageKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules
in
  open SeqKit.Steps
  val stageGraph = eVStageGraph
  fun app f x = EInject (CHValOf (f,x))
  fun dom f = EInject (CHDom f)
  fun pow t = EInject (CHPower t)
  fun cup t = EInject (CHUnion t)
  fun classFn f = EInject (HPClassFunc f)
  (* sub : A c= B,  m : t in A  ==>  t in B  in the context of m *)
  fun into sub m = subE (lift (gl_of m) sub) m
  val properDef = Thm.ProperClassDef (DefGen.fresh_lvar ())
  fun hereditary sub setY =
    let val (A,Y) = dest_sub (concl sub)
    in use (allE (HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [A,Y])
           (both sub setY) end

  (* ex : exists v. body(v) with body(v) = (v in D /\ ...),  pred = the class bound v. body  ==>  body(eps v. body) *)
  fun epsFact pred ex =
    let val choice = EpsChoiceAx pred
        val wanted = #1 (dest_impl (concl choice))
        val nonempty = choose ex (fn w => fn fact =>
          exI wanted w (andI (in_set (andE1 fact)) fact))
    in andE2 (fwd (kappa_iff (CKappa pred) (CEps pred)) (use choice nonempty)) end

  (* Powers and unions. *)
  fun powSet setX = use (allE lem_power_set_from_tarski [valOf (setPart (concl setX))]) setX
  fun powIntro sub setX =
    let val (x,d) = dest_sub (concl sub)
    in bwd (elem def_power_class_cert [d] x) (both setX sub) end
  fun powSub m =
    let val (x,p) = dest_in (concl m)
        val d = case p of EInject h => valOf (destCHPower h) | _ => err "power"
    in andE2 (fwd (elem def_power_class_cert [d] x) m) end
  (* sub : A c= B,  m : t in A  ==>  t in B  in the longer context *)
  fun intoLonger sub m = let val h = both sub m in subE (andE1 h) (andE2 h) end
  (* m : y in K,  n : x in y  ==>  x in U K *)
  fun unionIntro m n =
    let val (y,K) = dest_in (concl m) in intoLonger (citeLaw (Mktd1Reader.theorem "thm_member_subclass_of_union") [K,y] [m]) n end
  (* m : x in U K ==> k y (y in K /\ x in y) *)
  fun unionElim m k =
    let val (x,u) = dest_in (concl m)
        val K = case u of EInject h => valOf (destCHUnion h) | _ => err "union"
    in choose (andE2 (fwd (elem def_unary_union_cert [K] x) m)) k end

  (* Ordinals. *)
  fun ordOf m = use (allE (Mktd1Reader.theorem "lem_member_of_ordinals_is_ordinal") [#1 (dest_in (concl m))]) m
  fun transOrd ord =
    let val b = case concl ord of EInject h => valOf (destHPOrd h) | _ => err "ordinal"
    in fwd (unf def_transitive_class_cert [b]) (andE1 (fwd (unf def_ordinal_class_cert [b]) ord)) end
  fun onSub m = use (allE (Mktd1Reader.theorem "thm_on_member_subclass") [#1 (dest_in (concl m))]) m
  (* m : a in b,  n : b in ON  ==>  a c= b;  a in ON *)
  fun inside m n = use (use (allE (Mktd1Reader.theorem "lem_ordinal_member_is_subclass") [#1 (dest_in (concl n)), #1 (dest_in (concl m))]) n) m
  fun inOn m n = into (onSub n) m
  fun trichotomy ma mb =
    let val (a,_) = dest_in (concl ma) and (b,_) = dest_in (concl mb)
    in use (allE (use (allE (Mktd1Reader.theorem "lem_ordinal_trichotomy") [a]) ma) [b]) mb end
  (* m : a in a  ==>  Bot *)
  fun absurdSelf m = negE (lift (gl_of m) (allE (Mktd1Reader.theorem "thm_not_in_self") [#1 (dest_in (concl m))])) m
  (* a in b \/ (a = b \/ b in a) *)
  fun byCases th left equal right =
    let val g = gl_of th
        val (l,rest) = dest_or (concl th)
        val (e,r) = dest_or rest
        val gr = rest :: g
    in orE th (left (hyp (l :: g) l))
              (orE (hyp gr rest) (equal (hyp (e :: gr) e)) (right (hyp (r :: gr) r))) end
  val onInductive = andE2 (fwd (unf def_inductive_class_cert [on]) (Mktd1Reader.theorem "thm_ordinals_inductive"))
  fun succOn m = use (allE onInductive [#1 (dest_in (concl m))]) m
  (* s : a set  ==>  a in succ a *)
  fun selfInSucc s = citeLaw (Mktd1Reader.theorem "thm_in_own_successor") [valOf (setPart (concl s))] [s]
  (* m : x in a  ==>  x in succ a *)
  fun oldInSucc m = into (citeLaw (Mktd1Reader.theorem "thm_subclass_of_successor") [#2 (dest_in (concl m))] []) m
  (* m : x in succ a  ==>  x in a \/ x = a *)
  fun succCases a m left equal =
    let val either = citeLaw (Mktd1Reader.theorem "thm_successor_member_cases") [a,#1 (dest_in (concl m))] [m]
        val g = gl_of m
        val (l,r) = dest_or (concl either)
    in orE either (left (hyp (l :: g) l)) (equal (hyp (r :: g) r)) end

  (* Class functions.  cf : F is a class function. *)
  fun valueIsSet F cf m = citeLaw (Mktd1Reader.theorem "thm_class_function_value_is_set") [F,#1 (dest_in (concl m))] [cf,m]
  (* m : (t,u) in F  ==>  u = F(t) *)
  fun pairValue F cf m =
    let val (t,u) = pairParts (#1 (dest_in (concl m)))
    in citeLaw (Mktd1Reader.theorem "thm_class_function_pair_value") [F,t,u] [cf,m] end
  (* m : t in Dom F  ==>  (t,F(t)) in F *)
  fun pairIn F cf m = citeLaw (Mktd1Reader.theorem "thm_class_function_graph_pair") [F,#1 (dest_in (concl m))] [cf,m]
  (* cfH, cfF : class functions;  domH : Dom H = D;  same m : H(t) = F(t) for m : t in D.
     Then H c= F.  u is the bound variable of the lemma. *)
  fun classFnSub H F cfH cfF D domH same =
    let val t = EVar vu
        val agree = allI vu (impI (same (hyp (In t D :: gl_of cfH) (In t D))))
    in use (use (use (use (allE (Mktd1Reader.theorem "lem_class_function_sub") [H,F,D]) cfH) cfF) domH) agree end

  (* The collected family {P(H(b)) | b in A}, with the binders of def_v_stage_laws. *)
  fun family H A = CKappa (ClassBound vy
    (Ex vb (And (In (EVar vb) A) (Eq (EVar vy) (pow (app H (EVar vb)))))))
  fun stageEquation H A = Eq (app H A) (cup (family H A))
  fun stageLaws H = EInject (HP (TpSymbol ("isVStageSequence",false,[lo H])))
  (* laws : isVStageSequence(H),  ord : A ordinal  ==>  stageEquation H A *)
  fun lawAt H laws ord =
    let val A = case concl ord of EInject h => valOf (destHPOrd h) | _ => err "ordinal"
    in use (allE (fwd (unf def_v_stage_laws_cert [H]) laws) [A]) ord end
  (* bIn : b in A,  xIn : x in P(H(b)),  pSet : P(H(b)) set  ==>  x in U {P(H(b)) | b in A} *)
  fun familyIntro H bIn xIn pSet =
    let val (b,A) = dest_in (concl bIn)
    in citeLaw (Thm.named_theorem "lem_member_of_stage_family") [H,A,b,#1 (dest_in (concl xIn))] [bIn,xIn,pSet] end
  fun familyElim H m k =
    unionElim m (fn y => fn info =>
      let val parts = fwd (kappa_iff (case dest_in (concl (andE1 info)) of (_,K) => K) y) (andE1 info)
          val (x,_) = dest_in (concl m)
      in choose (andE2 parts) (fn b => fn bInfo =>
           let val g = gl_of bInfo
               val eq = andE2 bInfo
               val P = pow (app H b)
           in k b (andE1 bInfo) (rw eq (In x P) (lift g (andE2 info)))
                  (rw eq (Set P) (lift g (andE1 parts))) end) end)
  (* law : stageEquation H A *)
  fun stageParts law =
    let val (value,_) = dest_eq (concl law)
    in case value of EInject h => (value, #1 (valOf (destCHValOf h))) | _ => err "stage value" end
  fun stageIntro law bIn xIn pSet =
    let val (value,H) = stageParts law
        val (x,_) = dest_in (concl xIn)
    in rw (eqSym law) (In x value) (familyIntro H bIn xIn pSet) end
  (* m : x in H(A) ==> k b (b in A) (x in P(H(b))) (P(H(b)) set) *)
  fun stageElim law m k =
    let val (_,H) = stageParts law
        val (x,_) = dest_in (concl m)
    in familyElim H (rw law (In x (#2 (dest_eq (concl law)))) m) k end

end
end;
