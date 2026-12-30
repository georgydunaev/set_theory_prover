(**
  set_theory_prover/program/mktd3/pedestal/dependent_definitions.ML
  The registered definitions of MKTD3 (definitionTable), the guard on membership definitions, and unfolding.
  Loaded after dependent_reduction.ML.
**)

structure DependentDefinitions =
struct

  open DependentSyntax
  open DependentSubstitution
  open DependentReduction

  (* Structural conservative definition unfolding for MKTD3-system conversion *)
  (* [WHY] #8096 step 3: the existential of a formula is the impredicative
       exists x:A, B  :=  Pi (C : Prop), (Pi (x : A), B -> C) -> C,
     the same encoding as disjunction. It lives in TProp. A strong Sigma over a large carrier
     (Class) cannot live in TProp (large elimination from an impredicative sort is
     inconsistent), so formulas that used Sigma (x : Class) were not propositions. Sigma stays
     for data and for the conjunction of two propositions. *)
  fun existsP (x: string, a: Term, b: Term) : Term =
    let val c = fresh "C" (x :: freeVars a @ freeVars b) in
      Pi (c, TProp, Pi ("_", Pi (x, a, Pi ("_", b, Var c)), Var c))
    end

  (* ---------------------------------------------------------------------------
     Registered definitions (#8096 step 2). Conversion unfolds a constant only through
     this table; nothing else is built into conv. Parameters are written %1, %2, ...
     and the member of a membership definition %0. These are template names, not
     reserved user identifiers; instantiation is simultaneous capture-avoiding substitution.
       DefPred (c, n, body)       c %1 ... %n            ==  body
       DefMember (c, n, body)     %0 in (c %1 ... %n)    ==  body
       DefPairMember (c, n, body) (DOPair %x %y) in (c %1 ... %n) == body
       DefType (c, tys, body)     c %1 ... %n            ==  body, with %i : tys_i (a defined
                                                              type former, e.g. Iff on Prop)
     --------------------------------------------------------------------------- *)
  datatype Definition =
      DefPred of string * int * Term
    | DefMember of string * int * Term
    | DefPairMember of string * int * Term
    | DefMemberTyped of string * Term list * Term   (* membership definition whose parameters
                                                       are not all classes (types listed) *)
    | DefClass of string * Term                     (* a class constant defined as a class term *)
    | DefOperator of string * int * Term            (* c %1 ... %n == body, a class term (M1) *)
    | DefType of string * Term list * Term          (* c %1 ... %n == body, a proposition;
                                                       parameters of the listed types *)
    | DefTerm of string * Term * Term               (* c == body, a closed term of the given
                                                       type (data types built from W, #8226) *)


  (* [WHY] #8226: List A := W (Unit + A) arity, inl is nil (no child), inr a is cons a (one
     child, the tail). Parameterised by A : Type 0 as closed functions on Type 0. *)
  local
    val unitT = Const "Unit"
    val emptyT = Const "Empty"
    val A = Var "w_A"
    val labT = TSum (unitT, A)
    fun ar a = App (Const "ListArity", a)
    fun listT a = App (Const "ListW", a)
    fun kTy lab cod = Pi ("w_y", App (ar A, lab), cod)
    fun lamA body = Lam ("w_A", Universe 0, body)
  in
    val listDefinitions = [
      DefTerm ("ListArity", Pi ("w_A", Universe 0, Pi ("w_b", TSum (unitT, Var "w_A"), Universe 0)),
               lamA (Lam ("w_b", labT, SumRec (unitT, A, Lam ("w_b2", labT, Universe 0),
                                               Lam ("w_l", unitT, emptyT), Lam ("w_r", A, unitT), Var "w_b")))),
      DefTerm ("ListW", Pi ("w_A", Universe 0, Universe 0), lamA (TW (labT, ar A))),
      DefTerm ("NilW", Pi ("w_A", Universe 0, listT (Var "w_A")),
               lamA (Sup (labT, ar A, InL (unitT, A, Const "Tt"),
                          Lam ("w_e", emptyT, App (App (Const "EmptyElim", listT A), Var "w_e"))))),
      DefTerm ("ConsW", Pi ("w_A", Universe 0, Pi ("w_h", Var "w_A", Pi ("w_t", listT (Var "w_A"), listT (Var "w_A")))),
               lamA (Lam ("w_h", A, Lam ("w_t", listT A,
                 Sup (labT, ar A, InR (unitT, A, Var "w_h"), Lam ("w_u", unitT, Var "w_t")))))),
      (* isNilW A l, HeadOrW A d l (d for nil), TailW A l (nil for nil) compute by wrec *)
      DefTerm ("isNilW", Pi ("w_A", Universe 0, Pi ("w_l", listT (Var "w_A"), TProp)),
               lamA (Lam ("w_l", listT A, WRec (labT, ar A, Lam ("w_m", listT A, TProp),
                 Lam ("w_x", labT, Lam ("w_s", kTy (Var "w_x") (listT A), Lam ("w_k", kTy (Var "w_x") TProp,
                   SumRec (unitT, A, Lam ("w_x2", labT, TProp), Lam ("w_l2", unitT, Const "True"),
                           Lam ("w_r", A, Const "False"), Var "w_x")))), Var "w_l")))),
      DefTerm ("HeadOrW", Pi ("w_A", Universe 0, Pi ("w_d", Var "w_A", Pi ("w_l", listT (Var "w_A"), Var "w_A"))),
               lamA (Lam ("w_d", A, Lam ("w_l", listT A, WRec (labT, ar A, Lam ("w_m", listT A, A),
                 Lam ("w_x", labT, Lam ("w_s", kTy (Var "w_x") (listT A), Lam ("w_k", kTy (Var "w_x") A,
                   SumRec (unitT, A, Lam ("w_x2", labT, A), Lam ("w_l2", unitT, Var "w_d"),
                           Lam ("w_r", A, Var "w_r"), Var "w_x")))), Var "w_l"))))),
      DefTerm ("TailW", Pi ("w_A", Universe 0, Pi ("w_l", listT (Var "w_A"), listT (Var "w_A"))),
               lamA (Lam ("w_l", listT A, WRec (labT, ar A, Lam ("w_m", listT A, listT A),
                 Lam ("w_x", labT, Lam ("w_s", kTy (Var "w_x") (listT A), Lam ("w_k", kTy (Var "w_x") (listT A),
                   App (SumRec (unitT, A, Lam ("w_x2", labT, Pi ("w_s2", kTy (Var "w_x2") (listT A), listT A)),
                                Lam ("w_l2", unitT, Lam ("w_s3", kTy (InL (unitT, A, Var "w_l2")) (listT A), App (Const "NilW", A))),
                                Lam ("w_r", A, Lam ("w_s4", kTy (InR (unitT, A, Var "w_r")) (listT A), App (Var "w_s4", Const "Tt"))),
                                Var "w_x"), Var "w_s")))), Var "w_l"))))
    ]
  end

  (* [WHY] #8226: Tree A := W (A + Unit) arity, inl a is leaf a (no child), inr is branch (two
     children, indexed by Bool = Unit + Unit: inl the left, inr the right subtree). *)
  local
    val unitT = Const "Unit"
    val emptyT = Const "Empty"
    val boolT = Const "Bool"
    val A = Var "w_A"
    val labT = TSum (A, unitT)
    fun ar a = App (Const "TreeArity", a)
    fun treeT a = App (Const "TreeW", a)
    fun kTy lab cod = Pi ("w_y", App (ar A, lab), cod)
    fun lamA body = Lam ("w_A", Universe 0, body)
    fun onLabel motive leafCase branchCase x = SumRec (A, unitT, Lam ("w_x2", labT, motive), leafCase, branchCase, x)
    (* a function on trees by wrec whose result does not use the recursive values *)
    fun byCasesBody cod leafCase branchCase =
      Lam ("w_t", treeT A, WRec (labT, ar A, Lam ("w_m", treeT A, cod),
        Lam ("w_x", labT, Lam ("w_s", kTy (Var "w_x") (treeT A), Lam ("w_k", kTy (Var "w_x") cod,
          App (SumRec (A, unitT, Lam ("w_x2", labT, Pi ("w_s2", kTy (Var "w_x2") (treeT A), cod)),
                       Lam ("w_a", A, Lam ("w_s3", kTy (InL (A, unitT, Var "w_a")) (treeT A), leafCase (Var "w_a"))),
                       Lam ("w_r", unitT, Lam ("w_s4", kTy (InR (A, unitT, Var "w_r")) (treeT A), branchCase (Var "w_s4"))),
                       Var "w_x"), Var "w_s")))), Var "w_t"))
    fun byCases cod leafCase branchCase = lamA (byCasesBody cod leafCase branchCase)
    val lft = InL (unitT, unitT, Const "Tt")
    val rgt = InR (unitT, unitT, Const "Tt")
  in
    val treeDefinitions = [
      DefTerm ("TreeArity", Pi ("w_A", Universe 0, Pi ("w_b", TSum (Var "w_A", unitT), Universe 0)),
               lamA (Lam ("w_b", labT, onLabel (Universe 0) (Lam ("w_l", A, emptyT)) (Lam ("w_r", unitT, boolT)) (Var "w_b")))),
      DefTerm ("TreeW", Pi ("w_A", Universe 0, Universe 0), lamA (TW (labT, ar A))),
      DefTerm ("LeafW", Pi ("w_A", Universe 0, Pi ("w_a", Var "w_A", treeT (Var "w_A"))),
               lamA (Lam ("w_a", A, Sup (labT, ar A, InL (A, unitT, Var "w_a"),
                          Lam ("w_e", emptyT, App (App (Const "EmptyElim", treeT A), Var "w_e")))))),
      DefTerm ("BranchW", Pi ("w_A", Universe 0, Pi ("w_l", treeT (Var "w_A"), Pi ("w_r", treeT (Var "w_A"), treeT (Var "w_A")))),
               lamA (Lam ("w_l", treeT A, Lam ("w_r", treeT A,
                 Sup (labT, ar A, InR (A, unitT, Const "Tt"),
                      Lam ("w_b", boolT, SumRec (unitT, unitT, Lam ("w_b2", boolT, treeT A),
                                                 Lam ("w_u", unitT, Var "w_l"), Lam ("w_u", unitT, Var "w_r"), Var "w_b"))))))),
      DefTerm ("isLeafW", Pi ("w_A", Universe 0, Pi ("w_t", treeT (Var "w_A"), TProp)),
               byCases TProp (fn _ => Const "True") (fn _ => Const "False")),
      DefTerm ("LabelOrW", Pi ("w_A", Universe 0, Pi ("w_d", Var "w_A", Pi ("w_t", treeT (Var "w_A"), Var "w_A"))),
               lamA (Lam ("w_d", A, byCasesBody A (fn a => a) (fn _ => Var "w_d")))),
      DefTerm ("LeftW", Pi ("w_A", Universe 0, Pi ("w_t", treeT (Var "w_A"), treeT (Var "w_A"))),
               byCases (treeT A) (fn _ => Var "w_t") (fn sv => App (sv, lft))),
      DefTerm ("RightW", Pi ("w_A", Universe 0, Pi ("w_t", treeT (Var "w_A"), treeT (Var "w_A"))),
               byCases (treeT A) (fn _ => Var "w_t") (fn sv => App (sv, rgt)))
    ]
  end

  (* [WHY] #8227: the primitive List and Tree are kept as
     fast representations and justified by isomorphisms with ListW and TreeW (thm_list_*_round_trip,
     thm_tree_*_round_trip), as Nat is with NatW. Each conversion is a structural recursion. *)
  local
    val unitT = Const "Unit"
    val boolT = Const "Bool"
    val A = Var "w_A"
    fun lamA body = Lam ("w_A", Universe 0, body)
    fun forallA body = Pi ("w_A", Universe 0, body)
    fun listW a = App (Const "ListW", a)
    fun treeW a = App (Const "TreeW", a)
    val lLab = TSum (unitT, A)
    val tLab = TSum (A, unitT)
    fun lAr lab = App (App (Const "ListArity", A), lab)
    fun tAr lab = App (App (Const "TreeArity", A), lab)
    fun appA c = App (Const c, A)
  in
    val dataBridge = [
      DefTerm ("ListToW", forallA (Pi ("w_l", TList (Var "w_A"), listW (Var "w_A"))),
               lamA (Lam ("w_l", TList A,
                 ListRec (A, Lam ("w_m", TList A, listW A), appA "NilW",
                          Lam ("w_h", A, Lam ("w_t", TList A, Lam ("w_ih", listW A, App (App (appA "ConsW", Var "w_h"), Var "w_ih")))),
                          Var "w_l")))),
      DefTerm ("ListFromW", forallA (Pi ("w_l", listW (Var "w_A"), TList (Var "w_A"))),
               lamA (Lam ("w_l", listW A,
                 WRec (lLab, App (Const "ListArity", A), Lam ("w_m", listW A, TList A),
                   Lam ("w_x", lLab, Lam ("w_s", Pi ("w_y", lAr (Var "w_x"), listW A),
                     Lam ("w_k", Pi ("w_y", lAr (Var "w_x"), TList A),
                       App (SumRec (unitT, A, Lam ("w_b", lLab, Pi ("w_k2", Pi ("w_y", lAr (Var "w_b"), TList A), TList A)),
                                    Lam ("w_u", unitT, Lam ("w_k3", Pi ("w_y", lAr (InL (unitT, A, Var "w_u")), TList A), Nil A)),
                                    Lam ("w_a", A, Lam ("w_k4", Pi ("w_y", lAr (InR (unitT, A, Var "w_a")), TList A),
                                      Cons (A, Var "w_a", App (Var "w_k4", Const "Tt")))),
                                    Var "w_x"), Var "w_k")))),
                   Var "w_l")))),
      DefTerm ("TreeToW", forallA (Pi ("w_t", TTree (Var "w_A"), treeW (Var "w_A"))),
               lamA (Lam ("w_t", TTree A,
                 TreeRec (A, Lam ("w_m", TTree A, treeW A), Lam ("w_a", A, App (appA "LeafW", Var "w_a")),
                          Lam ("w_l", TTree A, Lam ("w_r", TTree A, Lam ("w_il", treeW A, Lam ("w_ir", treeW A,
                            App (App (appA "BranchW", Var "w_il"), Var "w_ir"))))),
                          Var "w_t")))),
      DefTerm ("TreeFromW", forallA (Pi ("w_t", treeW (Var "w_A"), TTree (Var "w_A"))),
               lamA (Lam ("w_t", treeW A,
                 WRec (tLab, App (Const "TreeArity", A), Lam ("w_m", treeW A, TTree A),
                   Lam ("w_x", tLab, Lam ("w_s", Pi ("w_y", tAr (Var "w_x"), treeW A),
                     Lam ("w_k", Pi ("w_y", tAr (Var "w_x"), TTree A),
                       App (SumRec (A, unitT, Lam ("w_b", tLab, Pi ("w_k2", Pi ("w_y", tAr (Var "w_b"), TTree A), TTree A)),
                                    Lam ("w_a", A, Lam ("w_k3", Pi ("w_y", tAr (InL (A, unitT, Var "w_a")), TTree A), Leaf (A, Var "w_a"))),
                                    Lam ("w_u", unitT, Lam ("w_k4", Pi ("w_y", tAr (InR (A, unitT, Var "w_u")), TTree A),
                                      Branch (A, App (Var "w_k4", InL (unitT, unitT, Const "Tt")),
                                                 App (Var "w_k4", InR (unitT, unitT, Const "Tt"))))),
                                    Var "w_x"), Var "w_k")))),
                   Var "w_t"))))
    ]
  end

  (* [WHY] #8226: the primitive Nat and NatW are isomorphic (thm_nat_to_natw_round_trip,
     thm_natw_to_nat_round_trip), the first step before the primitive former is retired. *)
  val natBridge = [
    DefTerm ("NatToW", Pi ("w_n", TNat, Const "NatW"),
             Lam ("w_n", TNat, NatRec (Lam ("w_m", TNat, Const "NatW"), Const "ZeroW",
                                       Lam ("w_k", TNat, Lam ("w_ih", Const "NatW", App (Const "SuccW", Var "w_ih"))),
                                       Var "w_n"))),
    DefTerm ("NatFromW", Pi ("w_n", Const "NatW", TNat),
             Lam ("w_n", Const "NatW",
               WRec (Const "Bool", Const "NatArity", Lam ("w_m", Const "NatW", TNat),
                 Lam ("w_x", Const "Bool", Lam ("w_s", Pi ("w_y", App (Const "NatArity", Var "w_x"), Const "NatW"),
                   Lam ("w_k", Pi ("w_y", App (Const "NatArity", Var "w_x"), TNat),
                     App (SumRec (Const "Unit", Const "Unit",
                                  Lam ("w_b", Const "Bool", Pi ("w_k2", Pi ("w_y", App (Const "NatArity", Var "w_b"), TNat), TNat)),
                                  Lam ("w_l", Const "Unit", Lam ("w_k3", Pi ("w_y", App (Const "NatArity", InL (Const "Unit", Const "Unit", Var "w_l")), TNat), NatLit 0)),
                                  Lam ("w_r", Const "Unit", Lam ("w_k4", Pi ("w_y", App (Const "NatArity", InR (Const "Unit", Const "Unit", Var "w_r")), TNat),
                                    Succ (App (Var "w_k4", Const "Tt")))),
                                  Var "w_x"), Var "w_k")))),
                 Var "w_n")))
  ] @ dataBridge

  (* [WHY] #8226: data types defined from W, Sum and the propositions True and False. Unit lives in
     Type 0 (Sum of two propositions); its only element is tt up to pst_proof_irrelevance. Empty
     is W over Unit with one child per node, so it has no well-founded element, and wrec gives
     ex falso into every type. Nat has the labels Bool = Unit + Unit: inl is zero (children
     indexed by Empty), inr is succ (one child). Binder names are prefixed so that a term put
     into a body (absurd's target) cannot be captured. *)
  local
    val unitT = Const "Unit"
    val emptyT = Const "Empty"
    val boolT = Const "Bool"
    val natT = Const "NatW"
    val arity = Const "NatArity"
    val trueI = Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h"))
    fun kTy lab cod = Pi ("w_y", App (arity, lab), cod)
    fun absurd target e =
      WRec (unitT, Lam ("w_u", unitT, unitT), Lam ("w_e", emptyT, target),
            Lam ("w_ax", unitT, Lam ("w_as", Pi ("w_ay", unitT, emptyT),
              Lam ("w_ak", Pi ("w_ay", unitT, target), App (Var "w_ak", Const "Tt")))), e)
    fun natCase motive zeroBranch succBranch x =
      SumRec (unitT, unitT, Lam ("w_b", boolT, motive), zeroBranch, succBranch, x)
  in
    val wDefinitions = [
      DefTerm ("Unit", Universe 0, TSum (Const "True", Const "False")),
      DefTerm ("Tt", unitT, InL (Const "True", Const "False", trueI)),
      DefTerm ("Empty", Universe 0, TW (unitT, Lam ("w_u", unitT, unitT))),
      DefTerm ("EmptyElim", Pi ("w_A", Universe 0, Pi ("w_e", emptyT, Var "w_A")),
               Lam ("w_A", Universe 0, Lam ("w_e", emptyT, absurd (Var "w_A") (Var "w_e")))),
      DefTerm ("Bool", Universe 0, TSum (unitT, unitT)),
      DefTerm ("NatArity", Pi ("w_b", boolT, Universe 0),
               Lam ("w_b", boolT, natCase (Universe 0) (Lam ("w_l", unitT, emptyT)) (Lam ("w_r", unitT, unitT)) (Var "w_b"))),
      DefTerm ("NatW", Universe 0, TW (boolT, arity)),
      DefTerm ("ZeroW", natT, Sup (boolT, arity, InL (unitT, unitT, Const "Tt"),
                                   Lam ("w_e", emptyT, absurd natT (Var "w_e")))),
      DefTerm ("SuccW", Pi ("w_n", natT, natT),
               Lam ("w_n", natT, Sup (boolT, arity, InR (unitT, unitT, Const "Tt"), Lam ("w_u", unitT, Var "w_n")))),
      DefTerm ("IsZeroW", Pi ("w_n", natT, TProp),
               Lam ("w_n", natT, WRec (boolT, arity, Lam ("w_m", natT, TProp),
                 Lam ("w_x", boolT, Lam ("w_s", kTy (Var "w_x") natT, Lam ("w_k", kTy (Var "w_x") TProp,
                   natCase TProp (Lam ("w_l", unitT, Const "True")) (Lam ("w_r", unitT, Const "False")) (Var "w_x")))),
                 Var "w_n"))),
      DefTerm ("PredW", Pi ("w_n", natT, natT),
               Lam ("w_n", natT, WRec (boolT, arity, Lam ("w_m", natT, natT),
                 Lam ("w_x", boolT, Lam ("w_s", kTy (Var "w_x") natT, Lam ("w_k", kTy (Var "w_x") natT,
                   App (SumRec (unitT, unitT, Lam ("w_x2", boolT, Pi ("w_s2", kTy (Var "w_x2") natT, natT)),
                                Lam ("w_l", unitT, Lam ("w_s3", kTy (InL (unitT, unitT, Var "w_l")) natT, Const "ZeroW")),
                                Lam ("w_r", unitT, Lam ("w_s4", kTy (InR (unitT, unitT, Var "w_r")) natT, App (Var "w_s4", Const "Tt"))),
                                Var "w_x"), Var "w_s")))),
                 Var "w_n")))
    ] @ listDefinitions @ treeDefinitions @ natBridge
  end

  (* [WHY] #8231: the W data of MKTD3 computes its
     arities by large elimination (motives into LargeType 0), which breaks R4 of the strict MKTD2
     (docs/reference/rules/mktd2_rules.tex). The strict variants are derived from the same definitions:
     every W constant c becomes c ^ strictWSuffix, the arity motives go into SmallType 0 (a type
     parameter w_A stays large), and NatWS is a small type. Unit, Tt, Empty, EmptyElim and Bool are
     shared; the bridges to the primitive formers are not derived. *)
  val strictWSuffix = "S"
  local
    fun mem x xs = List.exists (fn y => y = x) xs
    val shared = ["Unit", "Tt", "Empty", "EmptyElim", "Bool"]
    fun nameOf (DefTerm (n, _, _)) = SOME n
      | nameOf _ = NONE
    val bridges = List.mapPartial nameOf natBridge
    val sources = List.filter (fn d => case nameOf d of
                                         SOME n => not (mem n shared) andalso not (mem n bridges)
                                       | NONE => false) wDefinitions
    val names = List.mapPartial nameOf sources
    fun small t =
      mapTerm (fn Pi ("w_A", d, b) => SOME (Pi ("w_A", d, small b))
                | Lam ("w_A", d, b) => SOME (Lam ("w_A", d, small b))
                | Universe 0 => SOME (SmallUniverse 0)
                | _ => NONE) t
  in
    (* the strict name of a W constant, applied to a whole term *)
    fun strictWRename t =
      mapTerm (fn Const c => if mem c names then SOME (Const (c ^ strictWSuffix)) else NONE | _ => NONE) t
    val strictWDefinitions =
      List.map (fn DefTerm (n, ty, body) =>
                     if mem n ["NatArity", "ListArity", "TreeArity"]
                     then DefTerm (n ^ strictWSuffix, small (strictWRename ty), small (strictWRename body))
                     else if n = "NatW" then DefTerm (n ^ strictWSuffix, SmallUniverse 0, strictWRename body)
                     else DefTerm (n ^ strictWSuffix, strictWRename ty, strictWRename body)
                 | d => d) sources
  end

  local
    fun v i = Var ("%" ^ Int.toString i)
    val m = Var "%0"
    fun inT a b = App (App (Const "In", a), b)
    fun orP (a, b) =
      let val c = fresh "C" (freeVars a @ freeVars b) in
        Pi (c, TProp, Pi ("_", Pi ("_", a, Var c), Pi ("_", Pi ("_", b, Var c), Var c)))
      end
    fun andP (a, b) = Sigma ("_", a, b)
    fun impl (a, b) = Pi ("_", a, b)
    fun dp a b = App (App (Const "DOPair", a), b)
  in
    val set1Body = App (Const "Singleton", Const "EmptySet")
    val set2Body = App (App (Const "UPair", Const "EmptySet"), Const "set1")
    fun taggedElement a n = App (App (Const "TaggedElement", a), n)
    fun taggedElementBody a n =
      let fun sng t = App (Const "Singleton", t)
      in App (App (Const "UPair", sng (sng (sng a))), n) end

    fun markBody a n =
      let fun sng t = App (Const "Singleton", t)
          fun up x y = App (App (Const "UPair", x), y)
          val header = sng (up (Const "EmptySet") n)
          val z = Var "z" and x = Var "a"
          val payload = App (Const "Kappa", Lam ("z", TClass, existsP ("a", TClass,
                andP (inT x a, Id (TClass, z, taggedElement x n)))))
      in App (App (Const "BinUnion", header), payload) end
    (* [WHY] The other symbols are defined in the theory files (decision mktd3/definitions). Set, Or and DOPair stay, with the
       symbols that DOPair is built from: membershipGuardViolation and DefPairMember know them by name, and a file
       that defined Set or the pair differently could define an inconsistent class that passes the guard. *)
    val pedestalDefinitions : Definition list = [
      DefOperator ("set1", 0, set1Body),
      DefOperator ("set2", 0, set2Body),
      DefOperator ("TaggedElement", 2, taggedElementBody (v 1) (v 2)),
      DefOperator ("Mark", 2, markBody (v 1) (v 2)),
      DefOperator ("DOPair", 2,
        let fun mark a n = App (App (Const "Mark", a), n)
        in App (App (Const "BinUnion", mark (v 1) (Const "set1")), mark (v 2) (Const "set2")) end),
      (* [WHY] A <--> B is a type of its own, with the single constructor
         (A -> B) x (B -> A); a statement names A and B once instead of twice. *)
      DefType ("Iff", [TProp, TProp], andP (impl (v 1, v 2), impl (v 2, v 1))),
      (* the weakest proposition that follows from A and from B *)
      DefType ("Or", [TProp, TProp], orP (v 1, v 2)),
      DefPred ("isSet", 1, existsP ("Y", TClass, inT (v 1) (Var "Y"))),
      DefPred ("True", 0, Pi ("P", TProp, Pi ("_", Var "P", Var "P"))),
      (* the comprehension {x | False}, so membership in it is the Kappa definition *)
      DefClass ("EmptySet", App (Const "Kappa", Lam ("x", TClass, Const "False"))),
      DefMember ("BinUnion", 2, orP (inT m (v 1), inT m (v 2))),
      DefMember ("Singleton", 1, andP (App (Const "isSet", v 1), Id (TClass, m, v 1))),
      DefMember ("UPair", 2, andP (App (Const "isSet", m),
                                  orP (Id (TClass, m, v 1), Id (TClass, m, v 2)))),
      (* class comprehension {x | phi} = Kappa (fn x => phi): members are the sets satisfying phi *)
      DefMemberTyped ("Kappa", [Pi ("_", TClass, TProp)], andP (App (Const "isSet", m), App (v 1, m)))
    ] @ wDefinitions @ strictWDefinitions
  end

  (* The definitions conversion unfolds: those above, then the ones added while theory files are read.
     [WHY] (#8485, decision mktd3/definitions) The function that adds one checks nothing, because the type checker is
     loaded after this file. takeAppendDefinition gives it out once, to dependent_typechecker.ML, which keeps it for
     DependentTypeChecker.define (GitHub #124); the structures that open this one export nothing more. A definition is
     never changed or removed, so a conversion that held keeps holding. *)
  local
    val table : Definition list ref = ref pedestalDefinitions
    val taken : bool ref = ref false
    val lock = Thread.Mutex.mutex ()
  in
    fun definitionTable () : Definition list = !table
    (* f (), while no other thread is in f () of another call. f must not call alone.
       [WHY] GitHub #317: with a test that a name is new and then, in a second step, its entry, two threads could both pass the
       test, and one name had two definitions. Threads are an addition of Poly/ML; Standard ML without them needs no lock. *)
    fun alone (f : unit -> 'a) : 'a = ThreadLib.protect lock f ()
    (* f (), computed with one state of the table: if another thread has added a definition in between, it is computed again.
       [WHY] The type checker compares the context with the definitions first and unfolds them later. A definition that came
       between the two would be unfolded without that comparison. The table only grows, so its length is its state. *)
    fun withOneTable (f : unit -> 'a) : 'a =
      let
        fun state () = alone (fn () => List.length (!table))
        val before' = state ()
        val result = f ()
      in if state () = before' then result else withOneTable f end
    fun takeAppendDefinition () : Definition -> unit =
      if !taken then raise Fail "only DependentTypeChecker.define adds a definition"
      else (taken := true; fn d => table := !table @ [d])
  end

  fun definitionName (DefPred (c, _, _)) = c
    | definitionName (DefMember (c, _, _)) = "In_" ^ c
    | definitionName (DefPairMember (c, _, _)) = "InPair_" ^ c
    | definitionName (DefMemberTyped (c, _, _)) = "In_" ^ c
    | definitionName (DefClass (c, _)) = c
    | definitionName (DefTerm (c, _, _)) = c
    | definitionName (DefOperator (c, _, _)) = c
    | definitionName (DefType (c, _, _)) = c

  (* the head constant a definition defines, and its body (for the load-time checks of M1) *)
  fun definitionHead (DefPred (c, _, _)) = c
    | definitionHead (DefMember (c, _, _)) = c
    | definitionHead (DefPairMember (c, _, _)) = c
    | definitionHead (DefMemberTyped (c, _, _)) = c
    | definitionHead (DefClass (c, _)) = c
    | definitionHead (DefTerm (c, _, _)) = c
    | definitionHead (DefOperator (c, _, _)) = c
    | definitionHead (DefType (c, _, _)) = c
  fun definitionBody (DefPred (_, _, b)) = b
    | definitionBody (DefMember (_, _, b)) = b
    | definitionBody (DefPairMember (_, _, b)) = b
    | definitionBody (DefMemberTyped (_, _, b)) = b
    | definitionBody (DefClass (_, b)) = b
    | definitionBody (DefTerm (_, _, b)) = b
    | definitionBody (DefOperator (_, _, b)) = b
    | definitionBody (DefType (_, _, b)) = b
  (* template parameter names a body may use free *)
  fun definitionParams (DefPred (_, n, _)) = List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefMember (_, n, _)) = "%0" :: List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefPairMember (_, n, _)) = ["%x", "%y"] @ List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefMemberTyped (_, tys, _)) = "%0" :: List.tabulate (List.length tys, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefClass _) = []
    | definitionParams (DefTerm _) = []
    | definitionParams (DefOperator (_, n, _)) = List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefType (_, tys, _)) = List.tabulate (List.length tys, fn i => "%" ^ Int.toString (i + 1))

  (* [WHY] #8193 (from #8155, docs/reference/models/mktd3_model.tex, "Constants and registered
     definitions"): a membership rewrite  z in c(args) == body  is sound in the class model only
     if body is false whenever z is a proper class, because a proper class belongs to no class.
     properClassFalse m body is a syntactic sufficient condition: body is (a conjunction with)
     isSet(m) or m in X, a conjunction isSet(a) and m = a, a disjunction (Or, or its body orP) of two such bodies, or an
     existential over such a body (the impredicative encodings of andP, orP and existsP above).
     The least inductive class is the one exception: forall Q (isIndClass Q -> m in Q) is false for proper m,
     because V is inductive (Q := V). isLeastInductive recognises it by its body and by the definitions of isIndClass
     and Succ that the body depends on.
     [WHY] GitHub #206: the exception was the name omega with any body, and omega := {z | not (z in z)} gave False. *)
  local
    fun inT (x, y) = App (App (Const "In", x), y)
    fun lookup c = List.filter (fn d => definitionHead d = c) (definitionTable ())
    fun succOf a = App (App (Const "BinUnion", a), App (Const "Singleton", a))
    fun isSuccDefinition (DefOperator ("Succ", 1, body)) = body = succOf (Var "%1")
      | isSuccDefinition _ = false
    fun isIndClassDefinition (DefPred ("isIndClass", 1, body)) =
          alphaEq body (Sigma ("_", inT (Const "EmptySet", Var "%1"),
            Pi ("y", TClass, Pi ("_", inT (Var "y", Var "%1"), inT (App (Const "Succ", Var "y"), Var "%1")))))
      | isIndClassDefinition _ = false
    fun only test c = case lookup c of [d] => test d | _ => false
  in
    fun isLeastInductive (m : string) (body : Term) : bool =
      alphaEq body (Pi ("Q", TClass, Pi ("_", App (Const "isIndClass", Var "Q"), inT (Var m, Var "Q"))))
      andalso only isSuccDefinition "Succ" andalso only isIndClassDefinition "isIndClass"
  end

  (* t with a new name for every binder: no two binders have one name, and none has the name of a free variable of t. *)
  fun bindersApart (t : Term) : Term =
    let
      val used = ref (freeVars t)
      fun apart t = mapTerm open' t
      and opened (x, b) =
        let val x' = fresh "%b" (!used)
        in used := x' :: !used; (x', apart (subst x (Var x') b)) end
      and open' (Pi (x, a, b)) = let val (x', b') = opened (x, b) in SOME (Pi (x', apart a, b')) end
        | open' (Sigma (x, a, b)) = let val (x', b') = opened (x, b) in SOME (Sigma (x', apart a, b')) end
        | open' (Lam (x, a, b)) = let val (x', b') = opened (x, b) in SOME (Lam (x', apart a, b')) end
        | open' (Let (x, ty, e1, e2)) = let val (x', e2') = opened (x, e2) in SOME (Let (x', apart ty, apart e1, e2')) end
        | open' _ = NONE
    in apart t end

  (* [WHY] GitHub #316: go compares names, so it reads the body with its binders apart: then equal names are the same variable,
     whatever the names in the definition. Before, a variable %0 bound by a Sigma counted as the member %0:
     z in R == not (z in z) and (Sigma (%0 : Class) * isSet %0) was accepted, and R is Russell's class. *)
  fun properClassFalse (m: string) (body: Term) : bool =
    let
      fun isM (Var x) = x = m
        | isM _ = false
      fun go t =
        case t of
          App (Const "isSet", x) => isM x
        | App (App (Const "In", x), _) => isM x
        | Sigma (_, App (Const "isSet", a), Id (TClass, x, a')) => isM x andalso alphaEq a a'
        | Sigma (_, a, b) => go a orelse go b
        | App (App (Const "Or", a), b) => go a andalso go b
        (* orP: Pi C:Prop. (a -> C) -> (b -> C) -> C *)
        | Pi (c, TProp, Pi (_, Pi (_, a, Var c1), Pi (_, Pi (_, b, Var c2), Var c3))) =>
            c = c1 andalso c = c2 andalso c = c3 andalso go a andalso go b
        (* existsP: Pi C:Prop. (Pi x:A. b -> C) -> C, *)
        | Pi (c, TProp, Pi (_, Pi (_, _, Pi (_, b, Var c1)), Var c2)) =>
            c = c1 andalso c = c2 andalso go b
        | _ => false
    in
      go (bindersApart body)
    end

  (* NONE when the definition passes the membership guard condition, SOME reason otherwise *)
  fun membershipGuardViolation (d: Definition) : string option =
    let
      fun need ms body =
        if List.all (fn m => properClassFalse m body) ms then NONE
        else SOME ("membership definition " ^ definitionName d ^
                   " is not false for a proper-class member (#8193)")
    in
      case d of
        DefMember (_, _, body) => if isLeastInductive "%0" body then NONE else need ["%0"] body
      | DefMemberTyped (_, _, body) => need ["%0"] body
      | DefPairMember (_, _, body) => need ["%x", "%y"] body
      | _ => NONE
    end

  (* constants occurring in a term *)
  fun constsOf (t: Term) : string list =
    case t of
      Const c => [c]
    | Succ n => constsOf n
    | Pi (_, a, b) => constsOf a @ constsOf b
    | Sigma (_, a, b) => constsOf a @ constsOf b
    | Id (a, u, w) => constsOf a @ constsOf u @ constsOf w
    | Lam (_, a, b) => constsOf a @ constsOf b
    | App (e1, e2) => constsOf e1 @ constsOf e2
    | Pair (e1, e2) => constsOf e1 @ constsOf e2
    | Fst e => constsOf e
    | Snd e => constsOf e
    | Transport (a, p, x, y, e, px) => List.concat (List.map constsOf [a, p, x, y, e, px])
    | TSum (a, b) => List.concat (List.map constsOf [a, b])
    | InL (a, b, x) => List.concat (List.map constsOf [a, b, x])
    | InR (a, b, x) => List.concat (List.map constsOf [a, b, x])
    | SumRec (a, b, p, l, r, v) => List.concat (List.map constsOf [a, b, p, l, r, v])
    | TW (a, b) => List.concat (List.map constsOf [a, b])
    | Sup (a, b, x, s) => List.concat (List.map constsOf [a, b, x, s])
    | WRec (a, b, p, e, t) => List.concat (List.map constsOf [a, b, p, e, t])
    | TTree a => List.concat (List.map constsOf [a])
    | Leaf (a, x) => List.concat (List.map constsOf [a, x])
    | Branch (a, l, r) => List.concat (List.map constsOf [a, l, r])
    | TreeRec (a, p, l, b, t) => List.concat (List.map constsOf [a, p, l, b, t])
    | TList a => constsOf a
    | Nil a => constsOf a
    | Cons (a, h, t) => List.concat (List.map constsOf [a, h, t])
    | ListRec (a, p, b, s, t) => List.concat (List.map constsOf [a, p, b, s, t])
    | Refl e => constsOf e
    | NatRec (p, b, s, target) => constsOf p @ constsOf b @ constsOf s @ constsOf target
    | Let (_, ty, e1, e2) => constsOf ty @ constsOf e1 @ constsOf e2
    | _ => []

  (* head constant and arguments of an application spine *)
  fun spine (App (f, a)) = (case spine f of SOME (c, args) => SOME (c, args @ [a]) | NONE => NONE)
    | spine (Const c) = SOME (c, [])
    | spine _ = NONE

  fun instantiate (body: Term) (binds: (string * Term) list) : Term =
    let
      (* [WHY] Sequential substitution rewrote earlier arguments containing a
         later placeholder: Subset (Var "%2") B became Subset B B. Pedestal terms
         may use any string as a variable name. Rename template parameters to
         fresh temporary variables first, then insert the untouched arguments. *)
      val used = freeVars body @ List.map #1 binds @
                 List.concat (List.map (freeVars o #2) binds)
      fun prepare [] _ acc = List.rev acc
        | prepare ((x, replacement) :: rest) names acc =
            let val temporary = fresh "%inst" names
            in prepare rest (temporary :: names) ((x, temporary, replacement) :: acc) end
      val prepared = prepare binds used []
      val template = List.foldl
        (fn ((x, temporary, _), acc) => subst x (Var temporary) acc) body prepared
    in
      List.foldl (fn ((_, temporary, replacement), acc) => subst temporary replacement acc)
        template prepared
    end

  fun paramBinds (args: Term list) : (string * Term) list =
    #2 (List.foldl (fn (a, (i, acc)) => (i + 1, acc @ [("%" ^ Int.toString i, a)])) (1, []) args)

  (* Names of the definitions unfolded since the last reset; read by the axiom footprint
     report (tools/mktd3_axiom_footprint.ML). Bookkeeping only, it never changes a result. *)
  val definitionsUsed : string list ref = ref []
  fun noteDefinition (d: Definition) : unit =
    let val n = definitionName d in
      if List.exists (fn x => x = n) (!definitionsUsed) then ()
      else definitionsUsed := !definitionsUsed @ [n]
    end

  fun lookupDefinition (t: Term) : Term option =
    let
      fun tryDef d =
        case (d, t) of
          (DefPred (c, n, body), _) =>
            (case spine t of
               SOME (c', args) => if c' = c andalso List.length args = n then SOME (instantiate body (paramBinds args)) else NONE
             | NONE => NONE)
        | (DefMember (c, n, body), App (App (Const "In", z), opT)) =>
            (case spine opT of
               SOME (c', args) => if c' = c andalso List.length args = n
                                  then SOME (instantiate body (("%0", z) :: paramBinds args)) else NONE
             | NONE => NONE)
        | (DefClass (c, body), Const c') => if c = c' then SOME body else NONE
        | (DefTerm (c, _, body), Const c') => if c = c' then SOME body else NONE
        | (DefOperator (c, n, body), _) =>
            (case spine t of
               SOME (c', args) => if c' = c andalso List.length args = n then SOME (instantiate body (paramBinds args)) else NONE
             | NONE => NONE)
        | (DefType (c, tys, body), _) =>
            (case spine t of
               SOME (c', args) => if c' = c andalso List.length args = List.length tys
                                  then SOME (instantiate body (paramBinds args)) else NONE
             | NONE => NONE)
        | (DefMemberTyped (c, tys, body), App (App (Const "In", z), opT)) =>
            (case spine opT of
               SOME (c', args) => if c' = c andalso List.length args = List.length tys
                                  then SOME (instantiate body (("%0", z) :: paramBinds args)) else NONE
             | NONE => NONE)
        | (DefPairMember (c, n, body), App (App (Const "In", App (App (Const "DOPair", x), y)), opT)) =>
            (case spine opT of
               SOME (c', args) => if c' = c andalso List.length args = n
                                  then SOME (instantiate body (("%x", x) :: ("%y", y) :: paramBinds args)) else NONE
             | NONE => NONE)
        | _ => NONE
      fun first [] = NONE
        | first (d :: r) = (case tryDef d of SOME u => (noteDefinition d; SOME u) | NONE => first r)
    in
      first (definitionTable ())
    end

  fun unfoldDefsWith tick (t: Term) : Term =
    let
      val _ = tick ()
      fun unfoldDefs t = unfoldDefsWith tick t
    in
    case lookupDefinition t of
      SOME u => unfoldDefs u
    | NONE =>
    case t of
      Succ n => Succ (unfoldDefs n)
    | Pi (x, a, b) => Pi (x, unfoldDefs a, unfoldDefs b)
    | Sigma (x, a, b) => Sigma (x, unfoldDefs a, unfoldDefs b)
    | Id (a, u, v) => Id (unfoldDefs a, unfoldDefs u, unfoldDefs v)
    | Lam (x, a, b) => Lam (x, unfoldDefs a, unfoldDefs b)
    | App (e1, e2) =>
        (* an argument may unfold into a definitional redex (z in V, V := Kappa ...) *)
        let val t' = App (unfoldDefs e1, unfoldDefs e2) in
          case lookupDefinition t' of
            SOME u => unfoldDefs u
          | NONE => t'
        end
    | Pair (e1, e2) => Pair (unfoldDefs e1, unfoldDefs e2)
    | Fst e => Fst (unfoldDefs e)
    | Snd e => Snd (unfoldDefs e)
    | Transport (a, p, x, y, e, px) =>
        Transport (unfoldDefs a, unfoldDefs p, unfoldDefs x, unfoldDefs y,
          unfoldDefs e, unfoldDefs px)
    | TSum (a, b) => TSum ((unfoldDefs a), (unfoldDefs b))
    | InL (a, b, x) => InL ((unfoldDefs a), (unfoldDefs b), (unfoldDefs x))
    | InR (a, b, x) => InR ((unfoldDefs a), (unfoldDefs b), (unfoldDefs x))
    | SumRec (a, b, p, l, r, v) => SumRec ((unfoldDefs a), (unfoldDefs b), (unfoldDefs p), (unfoldDefs l), (unfoldDefs r), (unfoldDefs v))
    | TW (a, b) => TW (unfoldDefs a, unfoldDefs b)
    | Sup (a, b, x, s) => Sup (unfoldDefs a, unfoldDefs b, unfoldDefs x, unfoldDefs s)
    | WRec (a, b, p, e, t) => WRec (unfoldDefs a, unfoldDefs b, unfoldDefs p, unfoldDefs e, unfoldDefs t)
    | TTree a => TTree (unfoldDefs a)
    | Leaf (a, x) => Leaf ((unfoldDefs a), (unfoldDefs x))
    | Branch (a, l, r) => Branch ((unfoldDefs a), (unfoldDefs l), (unfoldDefs r))
    | TreeRec (a, p, l, b, t) => TreeRec ((unfoldDefs a), (unfoldDefs p), (unfoldDefs l), (unfoldDefs b), (unfoldDefs t))
    | TList a => TList (unfoldDefs a)
    | Nil a => Nil (unfoldDefs a)
    | Cons (a, h, t) => Cons (unfoldDefs a, unfoldDefs h, unfoldDefs t)
    | ListRec (a, p, b, s, t) => ListRec (unfoldDefs a, unfoldDefs p, unfoldDefs b, unfoldDefs s, unfoldDefs t)
    | Refl v => Refl (unfoldDefs v)
    | NatRec (p, b, s, target) =>
        NatRec (unfoldDefs p, unfoldDefs b, unfoldDefs s, unfoldDefs target)
    | Let (x, ty, e1, e2) =>
        Let (x, unfoldDefs ty, unfoldDefs e1, unfoldDefs e2)
    | other => other
    end

  fun unfoldDefs t = unfoldDefsWith (fuelCounter 20000) t

end;
