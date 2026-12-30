(**
  program/mktd1/pedestal/07_theorems.ML
**)

(* ":>" is needed here to avoid the fatal direct access to the type "Thm" *)

(* [WHY] LCF trust boundary (GitLab #8080).  `Thm` is ABSTRACT outside
   ThmWithPrf: the only ways to obtain a Thm are the inference rules, axioms,
   pedestal definitions and the proof checkers (`check`, `slow_check`,
   `checkPipeline`, ...).  Before #8080 the ascription was commented out and
   `type Thm = Stmt.Expression * Prf` was transparent, so any SML code could
   build `(anyStmt, anyPrf) : Thm`.  Never make Thm transparent again; add new
   rules to this signature instead.  Generic pairing helpers (par, par2, par3,
   app) are not exported. *)
signature THM_PEDESTAL =
sig
  type Thm

  
  val Stmt_Expression : Thm -> Stmt.Expression
  val prf : Thm -> Prf
  val Thm_show : Thm -> unit
  val show_proof : Thm -> unit

  (* proof checkers: the only way to turn a Prf into a Thm *)
  (* Display one inference using the already displayed conclusions of its premises.
     This operation produces a statement, never a theorem certificate. *)
  val inference_conclusion : (Prf -> Stmt.Expression) -> Prf -> Stmt.Expression
  val derive : Prf -> Stmt.Expression
  (* derive_in env p: the statement that p proves when PSlot_prf i proves the statement with the number i,
     counted from 0, in env; p is a proof alias body *)
  val derive_in : Stmt.Expression list -> Prf -> Stmt.Expression
  val check : Prf -> Thm
  val slow_check : Prf -> Thm
  val checkPipeline : Prf -> Thm * (int * Thm * int) list
  val syntacticVerifyPass : Prf -> bool

  (* proof inspection *)
  val axioms_used : Prf -> string list
  val defs_used : Prf -> string list
  (* The unchecked statements a proof depends on, directly or through other theorems: the
     general definitions on PedestalDefinitions.general_definition_allowlist (axm_meta_conecessitation, ...).
     Computed from the proof inside the sealed Thm, so no code outside the pedestal can hide the dependency. Empty means
     the proof is fully checked. *)
  val unchecked_assumptions : Prf -> string list
  (* Goal 1 (#8114): the extension of the core (MK + global choice + Tarski, docs/reference/extensions.txt)
     that the last rule of a proof belongs to, NONE for a core rule; and the extensions a whole
     proof uses.  Empty means the proof uses only core axioms, core rules and definitions. *)
  val rule_principle : Prf -> string option
  val principles_used : Prf -> string list
  val prev_proofs : Prf -> Prf list
  (* the hash for a NodeMemo table over proof nodes; NONE for a small subproof *)
  val node_hash : Prf -> int option
  (* #8220 named theorems: name_theorem nm th enters th under nm and returns the same statement proved
     by the citation PThm_prf nm; named_theorem nm is the theorem with its own proof; named_theorems lists
     the names in the order they were entered. release_proof nm checks that the proof stored under nm belongs to T, as InT does, and deletes
     the proof: nm can still be cited, but nothing can read its proof or its footprint any more, and named_theorem nm is refused.
     [WHY] For a result with more steps than the memory holds (program/experiments, GitHub #111). The library never calls it. *)
  val name_theorem : string -> Thm -> Thm
  val named_theorem : string -> Thm
  val named_theorems : unit -> string list
  val release_proof : string -> unit
  (* Proof aliases: alias nm rule premises is rule premises, with its proof
     recorded as one use of the derived rule nm (PAlias_prf): the body is rule applied to the
     premises' statements as slots, and the premises' proofs are kept once, beside it. *)
  val alias : string -> (Thm list -> Thm) -> Thm list -> Thm
  val prf_node_count : Prf -> int
  val prf_expanded_node_count : Prf -> LargeInt.int
  val prf_tree_summary : int -> Prf -> string
  val add_unique_str : string -> string list -> string list
  val merge_unique_strs : string list -> string list -> string list

  (* structural and propositional sequent rules *)
  val Weakening : Truth.Expression -> Thm -> Thm
  val Weak : Ctx.Expression -> Thm -> Thm
  val InCtx : Ctx.Expression -> Thm -> Thm
  val Credo : Thm -> Thm
  val Omnis : Thm -> Thm
  val InT : Thm -> Thm
  val Ident : Theory.Expression -> Truth.Expression -> Thm
  val Cut : Thm -> Thm -> Thm
  val ImplL : Thm -> Thm -> Thm
  val ImplR : Thm -> Thm
  val MP : Thm -> Thm -> Thm
  (* the members before and after the one that the premise is about, then the premise *)
  val DisjR : Truth.Expression.Expression list -> Truth.Expression.Expression list -> Thm -> Thm
  val DisjL : Thm list -> Thm
  val ConjL : Truth.Expression.Expression list -> Truth.Expression.Expression list -> Thm -> Thm
  val ConjR : Thm list -> Thm
  (* the instances for two members *)
  val Or1R : Truth.Expression.Expression -> Thm -> Thm
  val Or2R : Truth.Expression.Expression -> Thm -> Thm
  val OrL : Thm -> Thm -> Thm
  val And1L : Truth.Expression.Expression -> Thm -> Thm
  val And2L : Truth.Expression.Expression -> Thm -> Thm
  val AndR : Thm -> Thm -> Thm
  val NegL : Truth.Expression.Expression -> Thm -> Thm
  val NegR : Thm -> Thm

  (* quantifier rules *)
  val ForaL : Truth.Expression.Expression -> Large.Obj.Expression -> Variable -> Thm -> Thm
  val ForaR : Truth.Expression.Expression -> Variable -> Variable -> Huge.Col.Expression -> Thm -> Thm
  val ExisL : Truth.Expression.Expression -> Variable -> Variable -> Huge.Col.Expression -> Thm -> Thm
  val ExisR : Truth.Expression expression -> Large.Obj.Expression -> Variable -> Thm -> Thm

  (* Hilbert-style propositional axioms in the Henkin theory, closed: forall (alpha : Fm) ... .
     Instances: A1 c f g, ... in 08_tactics.ML (PLAN_9 section 2.5, #8239) *)
  val A0_closed : Thm
  val A1_closed : Thm
  val A2_closed : Thm
  val A3_closed : Thm
  val A4_closed : Thm
  val A5_closed : Thm
  val A6_closed : Thm
  val A7_closed : Thm
  val A8_closed : Thm
  val A9_closed : Thm
  val A10_closed : Thm
  val A11_closed : Thm
  val A12_closed : Thm
  val A13_closed : Thm

  (* MK/NBG axioms *)
  val ComprElimAx_closed : Variable -> Thm
  val ComprIntroAx_closed : Variable -> Thm
  val EpsChoiceAx_closed : Variable -> Thm
  val EpsClassAx_closed : Variable -> Thm
  (* PLAN 10 step 1 (#8262): axm_enc_<former>, for a former of enc_formers, the name it takes ("" if none) and
     its variable (06_definitions.ML) *)
  val EncAx : string -> string -> Variable list -> Thm
  val EpsIndAx_closed : Thm
  val PowSetAx_closed : Thm
  val HeredityAx_closed : Thm
  val EqElemAx_closed : Thm
  val PairSetAx_closed : Thm
  val SizeLimElimAx_closed : Thm
  val SizeLimIntroAx_closed : Thm
  val OmegaSetAx : unit -> Thm
  (* the judgement IFV, FFI or CtxIFV on literal codes, or its negation (PLAN_9 section 2.6) *)
  val ReflDec : Truth.Expression -> Thm
  (* D12: IfDef phi A B z = (F, [] |- (CIF phi THEN A ELSE B FI) = {z | (phi /\ z in A) \/ (~phi /\ z in B)}) *)
  val IfDef : Truth.Expression -> Class.Expression -> Class.Expression -> Variable -> Thm
  val TarskiAx : unit -> Thm
  val SigmaAx : Truth.Expression -> Class.Expression -> Variable -> Thm
  val SigmaClassAx : Class.Expression -> Class.Expression -> Variable -> Thm
  val ZetaAx_closed : Variable -> Variable -> Thm
  val ZetaClassAx : Class.Expression -> Class.Expression -> Variable -> Variable -> Thm
  (* D11 option 2: BinderDef name x phi aux = (F, [] |- B x.phi <-> delta[phi/P])  (or = for a class binder) *)
  val BinderDef : string -> Variable -> Truth.Expression -> Variable list -> Thm

  (* conservative definitions *)
  val PedestalDef : PedestalDefinitions.def_cert -> Variable list -> Thm
  val PedestalDefByName : string -> Variable list -> Thm
  val IffFwd_closed : Thm
  val IffBwd_closed : Thm
  val IffIntro_closed : Thm
  val EqDef : Variable -> Variable -> Thm
  val SubDef : Variable -> Variable -> Variable -> Thm
  val SetDef : Variable -> Variable -> Thm
  val ProperClassDef : Variable -> Thm
  val EmptySetDef : Variable -> Thm
  val UnivClassDef : Variable -> Thm
  val PowClassDef : Variable -> Variable -> Thm
  val TransDef : Variable -> Variable -> Thm
  val OrdDef : Variable -> Variable -> Thm
  val ClassOfOrdinalsDef : Variable -> Thm
  val UnaryUnionDef : Variable -> Variable -> Variable -> Thm
  val UnaryInterDef : Variable -> Variable -> Variable -> Thm
  val BinUnionDef : Variable -> Variable -> Variable -> Thm
  val BinInterDef : Variable -> Variable -> Variable -> Thm
  val BigDomainDef : Variable -> Variable -> Variable -> Thm
  val SingletonSetDef : Variable -> Variable -> Thm
  val UPairDef : Variable -> Variable -> Variable -> Thm
  val DunaevOPairDef : Variable -> Variable -> Thm
  val SemiSingletonDef : Variable -> Variable -> Variable -> Thm
  val SemiSingletonSubclassDef : Variable -> Variable -> Thm
  val CardLessEqDef : Variable -> Variable -> Variable -> Thm
  val CardLessDef : Variable -> Variable -> Thm
  val CardinalityDef : Variable -> Variable -> Thm
  val IsCardinalDef : Variable -> Variable -> Thm
  val HereditaryDef : Variable -> Variable -> Variable -> Thm
  val PowerfulDef : Variable -> Variable -> Thm
  val PairfulDef : Variable -> Variable -> Variable -> Thm
  val TightDef : Variable -> Variable -> Thm
  val ClassPreuniverseDef : Variable -> Thm
  val ClassUniverseDef : Variable -> Thm
  val UniverseDef : Variable -> Thm
  val NatModelDef : Variable -> Variable -> Thm
  val IndDef : Variable -> Variable -> Thm
  val OmegaDef : Variable -> Variable -> Thm
end;

structure ThmWithPrf :> THM_PEDESTAL =
struct
  (*local open ThmWithoutPrf in *)
  (*datatype Thm = datatype ThmWithoutPrf.Thm*)
  (*type Thm = ThmWithoutPrf.Thm;*)
  type Thm = Stmt.Expression * Prf

  fun Stmt_Expression (t:Thm): Stmt.Expression =
    case t of
      (S, P) => S
  ;
  fun prf (t:Thm): Prf =
    case t of
      (S, P) => P
  (*|    _   => raise (excErr "proof: No Proof!") *)
  ;

  fun Thm_show th = Stmt.Expression.show (Stmt_Expression th);

    (** Inference rules **)

  (** Auxillary functions for pairing proofs and statements **)
  (** for parameters: **)
  fun par (fs,fp) a = ((fs a),(fp a));
  fun par2 (fs,fp) a1 a2 = ((fs a1 a2), (fp a1 a2));
  fun par3 (fs,fp) a1 a2 a3 = ((fs a1 a2 a3), (fp a1 a2 a3));
  (** for applications: **)
  fun app (fs,fp) ((s,p):Thm) = ((fs s), (fp p));

  (* [WHY] SOUNDNESS (#8260, closes #8161): restriction R also on let, explicit substitution and
     eval. Every expression a rule receives as a parameter must lie in the fragment L_R
     (mktd1_model.tex, "Restriction R and the fragment L_R"; the check is
     PedestalDefinitions.lr_fm and its siblings). A conclusion is built from the premises and the
     parameters: the propositional and structural rules recombine their subexpressions, the
     quantifier rules substitute an instance admitted by quant_inst_guard (substitution acts
     inside a quotation only on syntax variables), and SigmaAx, SigmaClassAx and ZetaClassAx are
     checked on the substitution or let they build. So by induction every derived statement lies
     in L_R, apart from the statements of the unchecked general definitions. One function, called by the rules and by the replay
     (inference_conclusion), so neither path can skip it. *)
  fun lr_node (Prf_id p : Prf) : unit =
    (case p of
       PWeakening_prf (A, _) => PedestalDefinitions.lr_fm A
     | PWeak_prf (l, _) => PedestalDefinitions.lr_ctx l
     | PInCtx_prf (l, _) => PedestalDefinitions.lr_ctx l
     | PIdent_prf (_, a) => PedestalDefinitions.lr_fm a
     | PConjL_prf (fs, gs, _) => List.app PedestalDefinitions.lr_fcode (fs @ gs)
     | PDisjR_prf (fs, gs, _) => List.app PedestalDefinitions.lr_fcode (fs @ gs)
     | PNegL_prf (f, _) => PedestalDefinitions.lr_fcode f
     | PForaL_prf (A, va, _, _) => (PedestalDefinitions.lr_fcode A; PedestalDefinitions.lr_lo va)
     | PExisR_prf (A, va, _, _) => (PedestalDefinitions.lr_fcode A; PedestalDefinitions.lr_lo va)
     | PForaR_prf (A, _, _, _, _) => PedestalDefinitions.lr_fcode A
     | PExisL_prf (A, _, _, _, _) => PedestalDefinitions.lr_fcode A
     | PReflDec_prf f => PedestalDefinitions.lr_fm f
     | PIfDef_prf (phi, A, B, _) => (PedestalDefinitions.lr_fm phi; PedestalDefinitions.lr_cl A; PedestalDefinitions.lr_cl B)
     (* the axiom builds phi(|t/x|) or let x = t in A: check what it builds, so that the
        explicit substitution crosses no quotation in which x occurs free *)
     | PSigmaAx_prf (phi, t, x) => PedestalDefinitions.lr_fm (ESubst (phi, EInject (HLO (VClass t)), x))
     | PSigmaClassAx_prf (a, t, x) => PedestalDefinitions.lr_cl (ESubst (a, EInject (HLO (VClass t)), x))
     | PZetaClassAx_prf (a, t, x, _) => PedestalDefinitions.lr_cl (ELet (a, EInject (HLO (VClass t)), x))
     | PBinderDef_prf (_, _, phi, _) => PedestalDefinitions.lr_fm phi
     | _ => ())
    handle PedestalDefinitions.PedestalDefinitionError why => raise (excErr why)
  fun lr_thm (th as (_, pr) : Thm) : Thm = (lr_node pr; th)
  fun lr1 rule a = lr_thm o rule a
  val Weakening = lr1 (app o par (Weakening_Stmt_Expression,Weakening_prf));

  val Weak = lr1 (app o par (Weak_Stmt_Expression,Weak_prf));
  val InCtx = lr1 (app o par (InCtx_Stmt_Expression,InCtx_prf));

  (* [WHY] SOUNDNESS (#8239, docs/reference/models/mktd1_model.tex, theorem "Soundness on the admissible
     fragment"): Holds(T, S) says that S has a plain derivation, so Omnis needs two facts.
     (1) Every derived statement whose theory is not the constant F has a plain derivation. Credo
         could break this: Holds(T, S) with a free code variable gives a derivation of each
         instance of S, not of S itself. So for such a theory Credo takes only an S without free
         code variables, and no theory variable.
     (2) A plain derivation of S gives one of each instance of S: free_codes_stmt admits only
         statements for which this is proved, and refuses the others. *)
  fun syntax_guard (rule: string) (s: Stmt.Expression) : Variable list =
    PedestalDefinitions.free_codes_stmt s
      handle PedestalDefinitions.PedestalDefinitionError why => raise (excErr (rule ^ ": " ^ why))
  fun Omnis_guard (s: Stmt.Expression) : Stmt.Expression =
    (ignore (syntax_guard "Omnis" s); Omnis_Stmt_Expression s)
  fun Credo_guard (s: Stmt.Expression) : Stmt.Expression =
    let val concl = Credo_Stmt_Expression s
    in
      case concl of
        EInject (HA (ApStmt (EInject (HI IpFau), _, _))) => concl
      | _ =>
        if List.null (syntax_guard "Credo" concl) then concl
        else raise (excErr "Credo: a statement of a theory other than F may not have free code variables (#8239)")
    end

  val Credo : Thm -> Thm = app (Credo_guard, Credo_prf);
  val Omnis : Thm -> Thm = app (Omnis_guard, Omnis_prf);

  fun Ident th a = lr_thm (par2 (Ident_Stmt_Expression , Ident_prf ) th a);

  val Cut = app o app (Cut_Stmt_Expression,Cut_prf);
  val ImplL = app o app (ImplL_Stmt_Expression,ImplL_prf);
  val ImplR : Thm->Thm = app (ImplR_Stmt_Expression,ImplR_prf);
  fun lr2 rule a b = lr_thm o rule a b
  (* for a list of premises *)
  fun apps (fs,fp) (ths:Thm list) : Thm = (fs (List.map #1 ths), fp (List.map #2 ths))
  val DisjR = lr2 (fn a => fn b => app (DisjR_Stmt_Expression a b, DisjR_prf a b))
  val DisjL = apps (DisjL_Stmt_Expression, DisjL_prf)
  val ConjL = lr2 (fn a => fn b => app (ConjL_Stmt_Expression a b, ConjL_prf a b))
  val ConjR = apps (ConjR_Stmt_Expression, ConjR_prf)
  fun Or1R b = DisjR [] [b]
  fun Or2R a = DisjR [a] []
  fun OrL th1 th2 = DisjL [th1, th2]
  fun And1L b = ConjL [] [b]
  fun And2L a = ConjL [a] []
  fun AndR th1 th2 = ConjR [th1, th2]
  val NegL = lr1 (app o par (NegL_Stmt_Expression,NegL_prf));
  val NegR = app (NegR_Stmt_Expression,NegR_prf);
  (* [WHY] Stratification of quantifier instances (audit 2026-11-26): an object-level body (Fm_0)
     takes no reflective class term (FV, Enc, ...). It takes a term of Class_0+, such as
     eps x. [[phi]] (#8239): the term has the value of a Class_0 term (mktd1_model.tex, lemma
     "Splicing a code" (a)). Its code variables may not have a reserved eigenvariable name:
     isFree takes [[v]] to contain no such name at type Class, so a class binder named v would
     go unnoticed. The same holds for a body of Fm_0+ (#8239): with a code put for its code
     variables it is a formula of Fm_0, and the step must stay a step (mktd1_model.tex, lemma
     "Instances of a plain derivation"). Other reflective bodies are unrestricted. *)
  (* [WHY] PLAN_9 section 2.4 (#8237): a code instance may not contain a reserved eigenvariable
     name free; then [[phi]] never depends on one, which 04_subst.ML (isFree of EAnti) relies on. *)
  (* [WHY] #8239: the code variable _a of ForaR may stand as [[_a]] in a code: it is no object
     variable, and its values contain no eigenvariable name. So only the sorts Class and Truth count. *)
  fun no_eigen_fm f = not (List.exists (fn TyVariable_id (v, _) => is_eigen_name v) (PedestalDefinitions.free_objects_fm f))
  fun no_eigen_cl t = not (List.exists is_eigen_name (PedestalDefinitions.free_vars_cl t))
  fun eigen_err rule = excErr (rule ^ ": a code instance may not contain a reserved eigenvariable name (#8237)")
  fun quant_inst_guard (rule: string) (A: Truth.Expression expression) (va: Large.Obj.Expression) : unit =
    case (A, va) of
      (EInject (HQuote f), EInject (HLO (VClass t))) =>
        if PedestalDefinitions.is_schematic_level_fm0 (fn _ => true) f andalso
           not (PedestalDefinitions.is_schematic_level_class0 (not o is_eigen_name) t)
        then raise (excErr (rule ^ ": an object-level formula cannot be instantiated with a reflective class term"))
        else ()
    (* [WHY] Restriction R (#8161, docs/reference/models/mktd1_model.tex, "Well-definedness: a
       construction under restriction R"): a variable of syntax sort ranges over object-level
       trees, so its instance must denote one. Sufficient: a variable, or a quotation of an
       object-level class term. Without R the clause for Holds(F, .) has no decreasing measure. *)
    | (_, EInject (HLO (VClass_Expression ce))) =>
        (case ce of
           EVar _ => ()
         | EInject (HQuote t) =>
             if not (no_eigen_cl t) then raise (eigen_err rule)
             else if PedestalDefinitions.is_object_level_class0 t then ()
             else raise (excErr (rule ^ ": an instance of a class-term variable must quote an object-level class term (restriction R, #8161)"))
         | _ => raise (excErr (rule ^ ": an instance of a class-term variable must be a variable or a quotation (restriction R, #8161)")))
    (* [WHY] PLAN_9 step 4 (#8237): a formula variable (sort Fm) takes a variable or the
       quotation of a formula of Fm_0+ (#8239): its value at an R-assignment is in Fm_0
       (restriction R; mktd1_model.tex, lemma "Splicing a code"). *)
    | (_, EInject (HLO (VTruth_Expression fe))) =>
        (case fe of
           EVar _ => ()
         | EInject (HQuote f) =>
             if not (no_eigen_fm f) then raise (eigen_err rule)
             else if PedestalDefinitions.is_schematic_level_fm0 (fn _ => true) f then ()
             else raise (excErr (rule ^ ": an instance of a formula variable must quote a formula whose only reflective parts are free code variables (restriction R, #8161, #8239)"))
         | _ => raise (excErr (rule ^ ": an instance of a formula variable must be a variable or a quotation (restriction R, #8161)")))
    (* PLAN_9 step 9 (#8239): a theory variable ranges over T and F *)
    | (_, EInject (HLO (VTheory th))) =>
        (case th of
           EVar _ => ()
         | EInject (HI _) => ()
         | _ => raise (excErr (rule ^ ": an instance of a theory variable must be a theory variable or a named theory (#8239)")))
    (* [WHY] Restriction R for contexts (2026-12-05, #8161): a context is a list of formula codes
       (mktd1_model.tex, signature), so a context variable is a syntax variable; assigned a
       reflective formula it brings back the circularity of the clause for Holds(F, .). The
       instance must be a variable or a literal list of variables and quotations of
       object-level formulas. No library proof instantiates a context variable (2026-12-05). *)
    | (_, EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx c)))))) =>
        let
          fun code_ok (EVar _) = true
            | code_ok (EInject (HQuote f)) = PedestalDefinitions.is_object_level_fm0 f andalso no_eigen_fm f
            | code_ok _ = false
        in
          case c of
            EVar _ => ()
          | EInject (HX (XCtx l)) =>
              if List.all code_ok l then ()
              else raise (excErr (rule ^ ": an instance of a context variable may contain only variables and quotations of object-level formulas (restriction R, #8161)"))
          | _ => raise (excErr (rule ^ ": an instance of a context variable must be a variable or a literal context (restriction R, #8161)"))
        end
    | _ => ()
  fun ForaL A va x : Thm -> Thm =
    (quant_inst_guard "ForaL" A va; lr_thm o app (ForaL_Stmt_Expression A va x, ForaL_prf A va x))
  fun ExisR A va x : Thm -> Thm =
    (quant_inst_guard "ExisR" A va; lr_thm o app (ExisR_Stmt_Expression A va x, ExisR_prf A va x))
  fun ForaR A y x ty : Thm -> Thm = lr_thm o app (ForaR_Stmt_Expression A y x ty, ForaR_prf A y x ty);
  fun ExisL A y x ty : Thm -> Thm = lr_thm o app (ExisL_Stmt_Expression A y x ty, ExisL_prf A y x ty);
  fun SubDef A' B' x' : Thm = (PedestalDefinitions.lookup_stmt "def_subclass" [A', B', x'], SubDef_prf A' B' x');
  fun SetDef B' x' : Thm = (PedestalDefinitions.lookup_stmt "def_is_set" [B', x'], SetDef_prf B' x');

  val A0_closed : Thm = (A0_Stmt_Expression, A0_prf);
  val A1_closed : Thm = (A1_Stmt_Expression, A1_prf);
  val A2_closed : Thm = (A2_Stmt_Expression, A2_prf);
  val A3_closed : Thm = (A3_Stmt_Expression, A3_prf);
  val A4_closed : Thm = (A4_Stmt_Expression, A4_prf);
  val A5_closed : Thm = (A5_Stmt_Expression, A5_prf);
  val A6_closed : Thm = (A6_Stmt_Expression, A6_prf);
  val A7_closed : Thm = (A7_Stmt_Expression, A7_prf);
  val A8_closed : Thm = (A8_Stmt_Expression, A8_prf);
  val A9_closed : Thm = (A9_Stmt_Expression, A9_prf);
  val A10_closed : Thm = (A10_Stmt_Expression, A10_prf);
  val A11_closed : Thm = (A11_Stmt_Expression, A11_prf);
  val A12_closed : Thm = (A12_Stmt_Expression, A12_prf);
  val A13_closed : Thm = (A13_Stmt_Expression, A13_prf);
  val MP = app o app (MP_Stmt_Expression,MP_prf);
  val IffFwd_closed : Thm = (IffFwd_Stmt_Expression, IffFwd_prf);
  val IffBwd_closed : Thm = (IffBwd_Stmt_Expression, IffBwd_prf);
  val IffIntro_closed : Thm = (IffIntro_Stmt_Expression, IffIntro_prf);
  fun EqDef (A':Variable) (B':Variable) : Thm = (PedestalDefinitions.lookup_stmt "def_class_eq" [A', B'], EqDef_prf A' B');
  fun ComprElimAx_closed (x : Variable) : Thm = (ComprElimAx_Stmt_Expression x, ComprElimAx_prf x);
  fun ComprIntroAx_closed (x : Variable) : Thm = (ComprIntroAx_Stmt_Expression x, ComprIntroAx_prf x);

  val EpsIndAx_closed : Thm = (EpsIndAx_Stmt_Expression, EpsIndAx_prf);
  val PowSetAx_closed : Thm = (PowSetAx_Stmt_Expression, PowSetAx_prf);
  fun PowClassDef (K': Variable) (x': Variable) : Thm = (PedestalDefinitions.lookup_stmt "def_power_class" [K', x'], PowClassDef_prf K' x');
  (** HOL4-Inspired Conservative Pedestal Definition Rules **)
  fun PedestalDef (cert: PedestalDefinitions.def_cert) (vars: Variable list) : Thm =
    (PedestalDefinitions.def_stmt cert vars, PedestalDef_prf (PedestalDefinitions.def_name cert) vars);
  fun PedestalDefByName (nm: string) (vars: Variable list) : Thm =
    (PedestalDefinitions.lookup_stmt nm vars, PedestalDef_prf nm vars);
  fun UnivClassDef (x': Variable) : Thm = PedestalDefByName "def_universal_class" [x'];
  val EqElemAx_closed : Thm = (EqElemAx_Stmt_Expression, EqElemAx_prf);
  val HeredityAx_closed : Thm = (HeredityAx_Stmt_Expression, HeredityAx_prf);
  fun TransDef (A': Variable) (B': Variable) : Thm = PedestalDefByName "def_transitive_class" [A', B'];
  val SizeLimElimAx_closed : Thm = (SizeLimElimAx_Stmt_Expression, SizeLimElimAx_prf);
  val SizeLimIntroAx_closed : Thm = (SizeLimIntroAx_Stmt_Expression, SizeLimIntroAx_prf);
  fun HereditaryDef (A': Variable) (B': Variable) (X': Variable) : Thm = PedestalDefByName "def_hereditary_class" [A', B', X'];
  fun PowerfulDef (U': Variable) (B': Variable) : Thm = PedestalDefByName "def_powerful_class" [U', B'];
  fun PairfulDef (U': Variable) (A': Variable) (B': Variable) : Thm = PedestalDefByName "def_pairful_class" [U', A', B'];
  val PairSetAx_closed : Thm = (PairSetAx_Stmt_Expression, PairSetAx_prf);
  fun TightDef (U': Variable) (B': Variable) : Thm = PedestalDefByName "def_tight_class" [U', B'];
  fun OmegaSetAx () : Thm = (OmegaSetAx_Stmt_Expression (), OmegaSetAx_prf ());
  fun ReflDec (p: Truth.Expression) : Thm = lr_thm (ReflDec_Stmt_Expression p, ReflDec_prf p);
  fun IfDef (phi: Truth.Expression) (A: Class.Expression) (B: Class.Expression) (z: Variable) : Thm =
    lr_thm (IfDef_Stmt_Expression phi A B z, IfDef_prf phi A B z);
  fun ClassPreuniverseDef (U': Variable) : Thm = PedestalDefByName "def_class_preuniverse" [U'];
  fun ClassUniverseDef (U': Variable) : Thm = PedestalDefByName "def_class_universe" [U'];
  fun UniverseDef (U': Variable) : Thm = PedestalDefByName "def_universe" [U'];
  fun ProperClassDef (K': Variable) : Thm = PedestalDefByName "def_is_proper_class" [K'];
  fun EmptySetDef (x': Variable) : Thm = PedestalDefByName "def_empty_set" [x'];
  fun OrdDef (A': Variable) (B': Variable) : Thm = PedestalDefByName "def_ordinal_class" [A', B'];
  fun ClassOfOrdinalsDef (w': Variable) : Thm = PedestalDefByName "def_class_of_ordinals" [w'];
  fun UnaryUnionDef (K': Variable) (x': Variable) (y': Variable) : Thm = PedestalDefByName "def_unary_union" [K', x', y'];
  fun UnaryInterDef (K': Variable) (x': Variable) (y': Variable) : Thm = PedestalDefByName "def_unary_intersection" [K', x', y'];
  fun BigDomainDef (F': Variable) (x': Variable) (b': Variable) : Thm = PedestalDefByName "def_big_domain" [F', x', b'];
  fun SingletonSetDef (a': Variable) (x': Variable) : Thm = PedestalDefByName "def_singleton_set" [a', x'];
  fun UPairDef (a': Variable) (b': Variable) (x': Variable) : Thm = PedestalDefByName "def_unordered_pair" [a', b', x'];
  fun BinUnionDef (A': Variable) (B': Variable) (x': Variable) : Thm = PedestalDefByName "def_binary_union" [A', B', x'];
  fun BinInterDef (A': Variable) (B': Variable) (x': Variable) : Thm = PedestalDefByName "def_binary_intersection" [A', B', x'];
  fun IndDef (X': Variable) (a': Variable) : Thm = PedestalDefByName "def_inductive_class" [X', a'];
  fun OmegaDef (x': Variable) (Q': Variable) : Thm = PedestalDefByName "def_omega" [x', Q'];
  fun CardLessEqDef (A': Variable) (B': Variable) (f': Variable) : Thm = PedestalDefByName "def_card_less_eq" [A', B', f'];
  fun CardinalityDef (K': Variable) (a': Variable) : Thm = PedestalDefByName "def_cardinality" [K', a'];
  fun CardLessDef (A': Variable) (B': Variable) : Thm = PedestalDefByName "def_card_less" [A', B'];
  fun IsCardinalDef (C': Variable) (K': Variable) : Thm = PedestalDefByName "def_is_cardinal" [C', K'];
  fun DunaevOPairDef (A': Variable) (B': Variable) : Thm = PedestalDefByName "def_dunaev_ordered_pair" [A', B'];
  fun SemiSingletonDef (s': Variable) (x': Variable) (y': Variable) : Thm = PedestalDefByName "def_semi_singleton" [s', x', y'];
  fun SemiSingletonSubclassDef (s': Variable) (A': Variable) : Thm = PedestalDefByName "def_semi_singleton_subclass" [s', A'];
  fun NatModelDef (M': Variable) (n': Variable) : Thm = PedestalDefByName "def_natural_number_models" [M', n'];
  fun TarskiAx () : Thm = (TarskiAx_Stmt_Expression (), TarskiAx_prf ());
  fun SigmaAx phi t x : Thm = lr_thm (SigmaAx_Stmt_Expression phi t x, SigmaAx_prf phi t x);
  fun SigmaClassAx a t x : Thm = lr_thm (SigmaClassAx_Stmt_Expression a t x, SigmaClassAx_prf a t x);
  fun ZetaAx_closed x t : Thm = (ZetaAx_Stmt_Expression x t, ZetaAx_prf x t);
  fun ZetaClassAx a t x z : Thm = lr_thm (ZetaClassAx_Stmt_Expression a t x z, ZetaClassAx_prf a t x z);


  (* [WHY] #8220: a proof term is a tree, so a theorem used n times is
     copied n times, and the copies multiply at every level of the library (13.9 million tree
     nodes for about 16 thousand distinct sequents in the entries on transfinite recursion).  A named theorem is entered
     once with its checked statement and proof; PThm_prf nm concludes exactly that statement.
     Soundness: replacing every citation by the stored proof gives an ordinary proof of the same
     statement (no cycles: a name can only cite names entered before it).  The footprints
     (axioms, definitions, extensions, the InT condition) are those of the stored proof, computed
     once per name; nothing a citation stands for is hidden. *)
  type named_entry = {stmt : Stmt.Expression, proof : Prf option ref,
                      axioms : string list option ref, defs : string list option ref, unchecked : string list option ref,
                      exts : string list option ref, in_t : bool ref, size : LargeInt.int option ref}
  (* [WHY] Buckets by a hash of the name: every rule on a citation reads its statement here, and with one list of 20000 names that search took four
     fifths of the time of the program for the codes of proofs (GitHub #111). *)
  val named_table : (string * named_entry) list Array.array = Array.array (65536, [])
  val named_order : string list ref = ref []
  fun named_bucket (nm : string) : int = CharVector.foldl (fn (c, h) => (h * 31 + Char.ord c) mod 65536) 0 nm
  fun find_named (nm : string) : named_entry option =
    Option.map #2 (List.find (fn (n, _) => n = nm) (Array.sub (named_table, named_bucket nm)))
  fun named_entry (nm : string) : named_entry =
    case find_named nm of
        SOME e => e
      | NONE => raise (excErr ("PThm_prf: no theorem is named " ^ nm))
  fun stored_proof (nm : string) (e : named_entry) : Prf =
    case !(#proof e) of
        SOME p => p
      | NONE => raise (excErr ("the proof of " ^ nm ^ " was checked and released"))
  fun named_theorem (nm : string) : Thm = let val e = named_entry nm in (#stmt e, stored_proof nm e) end
  fun named_theorems () : string list = List.rev (!named_order)
  (* the footprint of a citation: computed from the stored proof on first use *)
  fun cached (cell : 'a option ref) (compute : unit -> 'a) : 'a =
    case !cell of
        SOME v => v
      | NONE => let val v = compute () in cell := SOME v; v end

  (* the immediate subproofs; generated from the datatype, so no constructor can be forgotten *)
  fun prev_proofs (Prf_id p : Prf) : Prf list = ProofPasses.subproofs p;

  (* [WHY] #8222: the bucket of a proof node in NodeMemo, from the rules of its first 24 nodes; NONE
     when the whole subproof has no more than these, then NodeMemo does not store it (node_memo.ML).  The hash is
     never trusted, so the catch-all is harmless.
     [WHY] The names count with all their letters: the steps of a proof on codes differ only in the constants that they cite, and with the
     length alone thousands of them were in one bucket (GitHub #38).
     [WHY] Words, not int: in Poly/ML 5.7.1 a mod on int is a call of the run-time system, and it took 60% of the time of a long check (GitHub #111). *)
  fun node_hash (p : Prf) : int option =
    let
      fun name_hash (s : string) = CharVector.foldl (fn (c, h) => h * 0w31 + Word.fromInt (Char.ord c)) 0w0 s
      fun mark (Prf_id q) =
        case q of
            PPedestalDef_prf (nm, _) => 0w100 + name_hash nm
          | PThm_prf nm => 0w200 + name_hash nm
          | PAlias_prf (nm, _, _) => 0w300 + name_hash nm
          | PSlot_prf i => 0w400 + Word.fromInt i
          | _ => Word.fromInt (ProofPasses.ctor_index q)
      fun go (_, [], _) = NONE
        | go (0, _, h) = SOME (Word.toInt (Word.andb (h, 0wx3FFFFFFF)))
        | go (n, q :: qs, h) = go (n - 1, qs @ prev_proofs q, h * 0w31 + mark q)
    in go (24, [p], 0w7) end

  (* every node of a proof, in the order of the first visit; only a node of a small subproof (node_hash)
     can occur more than once *)
  fun distinct_nodes (p : Prf) : Prf list =
    let
      val seen = NodeMemo.new node_hash : (Prf, unit) NodeMemo.table
      val nodes = ref ([] : Prf list)
      fun go q = NodeMemo.lookup seen q (fn () => (nodes := q :: !nodes; List.app go (prev_proofs q)))
    in go p; List.rev (!nodes) end

  (* [WHY] SOUNDNESS (#8206): a slot stands for a premise of the enclosing alias, whose proof is not
     visible here: it may use Omnis or an assumption.  InT and name_theorem refuse a proof with a
     slot outside an alias.  The body of an alias inside p is skipped: its slots are bound, and
     alias has checked them. *)
  fun closed_proof (who : string) (p : Prf) : unit =
    let
      val seen = NodeMemo.new node_hash : (Prf, unit) NodeMemo.table
      fun go (q as Prf_id r) = NodeMemo.lookup seen q (fn () =>
        case r of
            PSlot_prf _ => raise (excErr (who ^ ": the proof uses a premise of an enclosing proof alias"))
          | PAlias_prf (_, ps, _) => List.app go ps
          | _ => List.app go (prev_proofs q))
    in go p end

  (* [WHY] One thread at a time (GitHub #317): with two theorems of one name, InT and the footprints would read the proof of the other one. *)
  local val lock = Thread.Mutex.mutex () in fun alone (f : unit -> unit) : unit = ThreadLib.protect lock f () end
  fun name_theorem (nm : string) ((st, pr) : Thm) : Thm =
    (closed_proof ("Thm.name_theorem: " ^ nm) pr;
     alone (fn () => case find_named nm of
          SOME e =>
            if #stmt e = st then ()
            else raise (excErr ("Thm.name_theorem: " ^ nm ^ " already names another statement"))
        | NONE =>
            let
              val e = {stmt = st, proof = ref (SOME pr), axioms = ref NONE, defs = ref NONE, unchecked = ref NONE, exts = ref NONE,
                       in_t = ref false, size = ref NONE}
              val i = named_bucket nm
            in Array.update (named_table, i, (nm, e) :: Array.sub (named_table, i)); named_order := nm :: !named_order end);
     (st, Prf_id (PThm_prf nm)))

  (* [WHY] D7: T is the r.e., incomplete theory and F = Th(M) its complete,
     non-r.e. extension. The axioms, definitions and logical rules belong to T; only Omnis and
     Credo, and the general definitions that are unchecked assumptions (axm_meta_conecessitation, ...), are
     specific to F. A derivation of (F, G |- phi) that uses none of them is a derivation from the
     axioms of T, and InT records it as (T, G |- phi). *)
  fun InT_guard (pp : Prf) : unit =
    (closed_proof "InT" pp; List.app InT_guard_rule (distinct_nodes pp))
  and InT_guard_rule (Prf_id p : Prf) : unit =
    (case p of
       POmnis_prf _ => raise (excErr "InT: this proof uses Omnis")
     | PCredo_prf _ => raise (excErr "InT: this proof uses Credo")
     | PPedestalDef_prf (nm, _) =>
         if not (PedestalDefinitions.is_registered nm) then raise (excErr ("InT: unregistered definition " ^ nm)) else
         (case PedestalDefinitions.def_unchecked_assumption (PedestalDefinitions.lookup_cert nm) of
            NONE => ()
          | SOME name => raise (excErr ("InT: this proof cites unchecked postulate " ^ name)))
     (* [WHY] no catch-all: every rule is listed, so a new rule must be classified here.  The
        logical and structural rules, the axioms and the checked definitions belong to T (D7). *)
     | PWeakening_prf _ => ()
     | PWeak_prf _ => ()
     | PInCtx_prf _ => ()
     | PA0_prf => ()
     | PA1_prf => ()
     | PA2_prf => ()
     | PA3_prf => ()
     | PA4_prf => ()
     | PA5_prf => ()
     | PA6_prf => ()
     | PA7_prf => ()
     | PA8_prf => ()
     | PA9_prf => ()
     | PA10_prf => ()
     | PA11_prf => ()
     | PA12_prf => ()
     | PA13_prf => ()
     | PInT_prf _ => ()
     | PMP_prf _ => ()
     | PIdent_prf _ => ()
     | PCut_prf _ => ()
     | PConjL_prf _ => ()
     | PConjR_prf _ => ()
     | PDisjR_prf _ => ()
     | PDisjL_prf _ => ()
     | PImplL_prf _ => ()
     | PImplR_prf _ => ()
     | PNegL_prf _ => ()
     | PNegR_prf _ => ()
     | PForaL_prf _ => ()
     | PExisR_prf _ => ()
     | PForaR_prf _ => ()
     | PExisL_prf _ => ()
     | PComprElimAx_prf _ => ()
     | PComprIntroAx_prf _ => ()
     | PEpsIndAx_prf => ()
     | PPowSetAx_prf => ()
     | PIffFwd_prf => ()
     | PIffBwd_prf => ()
     | PIffIntro_prf => ()
     | PEqElemAx_prf => ()
     | PHeredityAx_prf => ()
     | PSizeLimElimAx_prf => ()
     | PSizeLimIntroAx_prf => ()
     | PPairSetAx_prf => ()
     | PIfDef_prf _ => ()
     | PSigmaAx_prf _ => ()
     | PSigmaClassAx_prf _ => ()
     | PZetaAx_prf _ => ()
     | PZetaClassAx_prf _ => ()
     | PBinderDef_prf _ => ()
     | PEpsChoiceAx_prf _ => ()
     | PEpsClassAx_prf _ => ()
     | POmegaSetAx_prf => ()
     | PThm_prf nm =>
         let val e = named_entry nm
         in if !(#in_t e) then () else (InT_guard (stored_proof nm e); #in_t e := true) end
     | PAlias_prf _ => ()  (* premises and body are guarded through distinct_nodes *)
     | PSlot_prf _ => ()   (* bound by an alias inside the proof: closed_proof *)
     | PReflDec_prf _ => ()
     | PTarskiAx_prf => ()
     (* Enc is reflective: its axioms are statements of F, never of T (#8262) *)
     | PEncAx_prf _ => raise (excErr "InT: this proof uses an axiom about Enc, a statement of F only (#8262)"));

  (* [WHY] Goal 1 (#8114, docs/reference/extensions.txt).  No catch-all: a new rule must be classified
     here.  Core (NONE): the logical and structural rules, the axioms of MK with global choice and
     Tarski's axiom, and the core's conservative mechanisms: checked definitions (PedestalDef with a
     checked definition, BinderDef, IfDef) and the object-level let and substitution axioms
     (SigmaAx, SigmaClassAx, ZetaAx, ZetaClassAx) (by docs/decided/decisions.txt, mktd1/core).  SOME name: a new principle
     beyond MK, an item heading of docs/reference/extensions.txt, or an unchecked postulate by name. *)
  fun rule_principle (Prf_id p : Prf) : string option =
    case p of
       POmnis_prf _ => SOME "Reflection rules Omnis and Credo"
     | PCredo_prf _ => SOME "Reflection rules Omnis and Credo"
     | PInT_prf _ => SOME "Theories as part of the language, and Holds"
     | PSigmaAx_prf _ => NONE
     | PSigmaClassAx_prf _ => NONE
     | PZetaAx_prf _ => NONE
     | PZetaClassAx_prf _ => NONE
     | PPedestalDef_prf (nm, _) =>
         if not (PedestalDefinitions.is_registered nm) then SOME ("Unregistered definition " ^ nm) else
         (case PedestalDefinitions.def_unchecked_assumption (PedestalDefinitions.lookup_cert nm) of
            NONE => NONE
          | SOME a => SOME ("Unchecked postulate " ^ a))
     | PWeakening_prf _ => NONE
     | PWeak_prf _ => NONE
     | PInCtx_prf _ => NONE
     | PA0_prf => NONE
     | PA1_prf => NONE
     | PA2_prf => NONE
     | PA3_prf => NONE
     | PA4_prf => NONE
     | PA5_prf => NONE
     | PA6_prf => NONE
     | PA7_prf => NONE
     | PA8_prf => NONE
     | PA9_prf => NONE
     | PA10_prf => NONE
     | PA11_prf => NONE
     | PA12_prf => NONE
     | PA13_prf => NONE
     | PMP_prf _ => NONE
     | PIdent_prf _ => NONE
     | PCut_prf _ => NONE
     | PConjL_prf _ => NONE
     | PConjR_prf _ => NONE
     | PDisjR_prf _ => NONE
     | PDisjL_prf _ => NONE
     | PImplL_prf _ => NONE
     | PImplR_prf _ => NONE
     | PNegL_prf _ => NONE
     | PNegR_prf _ => NONE
     | PForaL_prf _ => NONE
     | PExisR_prf _ => NONE
     | PForaR_prf _ => NONE
     | PExisL_prf _ => NONE
     | PComprElimAx_prf _ => NONE
     | PComprIntroAx_prf _ => NONE
     | PEpsIndAx_prf => NONE
     | PPowSetAx_prf => NONE
     | PEqElemAx_prf => NONE
     | PHeredityAx_prf => NONE
     | PSizeLimElimAx_prf => NONE
     | PSizeLimIntroAx_prf => NONE
     | PPairSetAx_prf => NONE
     | PEpsChoiceAx_prf _ => NONE
     | PEpsClassAx_prf _ => SOME "Class epsilon"
     | PEncAx_prf _ => SOME "Coding of syntax by classes"
     | PIffFwd_prf => NONE
     | PIffBwd_prf => NONE
     | PIffIntro_prf => NONE
     | PBinderDef_prf _ => NONE
     | PIfDef_prf _ => NONE
     | POmegaSetAx_prf => NONE
     | PThm_prf _ => NONE  (* principles_used reads the stored proof *)
     | PAlias_prf _ => NONE
     | PSlot_prf _ => NONE
     | PReflDec_prf _ => SOME "Syntactic predicates inside formulas"
     | PTarskiAx_prf => NONE

  fun principles_used (pp : Prf) : string list =
    let
      fun add (e, acc) = if List.exists (fn x => x = e) acc then acc else acc @ [e]
      fun rule (Prf_id (PThm_prf nm), acc) =
            let val e = named_entry nm
            in List.foldl add acc (cached (#exts e) (fn () => principles_used (stored_proof nm e))) end
        | rule (q, acc) = (case rule_principle q of SOME e => add (e, acc) | NONE => acc)
    in
      List.foldl rule [] (distinct_nodes pp)
    end;

  fun InT ((s1, p1) : Thm) : Thm = (InT_guard p1; (InT_Stmt_Expression s1, InT_prf p1));
  (* [WHY] The condition of InT first: a later InT on a proof that cites nm needs it, and it can no longer be computed. *)
  fun release_proof (nm : string) : unit = (InT_guard_rule (Prf_id (PThm_prf nm)); #proof (named_entry nm) := NONE);


  (* [WHY] D11 option 2: one rule for every binder definition of the
     registry.  The statement is computed and checked by PedestalDefinitions.binder_formula (the
     body is object-level, the instance captures no variable); it is a defining axiom of F, and
     of T as well, since a definition is part of T (D7). *)
  fun BinderDef name x phi aux : Thm =
    lr_thm (BinderDef_Stmt_Expression name x phi aux, BinderDef_prf name x phi aux);

  fun EpsChoiceAx_closed (x : Variable) : Thm = (EpsChoiceAx_Stmt_Expression x, EpsChoiceAx_prf x);

  fun EpsClassAx_closed (x : Variable) : Thm = (EpsClassAx_Stmt_Expression x, EpsClassAx_prf x);

  fun EncAx (former : string) (name : string) (vars : Variable list) : Thm =
    (EncAx_Stmt_Expression former name vars, EncAx_prf former name vars);

  (** Derivation of the statement using only proof class. **)
  
  fun inference_conclusion premise (Prf_id p:Prf) : Stmt.Expression =
    (lr_node (Prf_id p); case p of
      PWeakening_prf (A,p1) => Weakening_Stmt_Expression A (premise p1)
    | PWeak_prf      (l,p1) => Weak_Stmt_Expression      l (premise p1)
    | PInCtx_prf     (l,p1) => InCtx_Stmt_Expression     l (premise p1)
    | PA0_prf => A0_Stmt_Expression
    | PA1_prf => A1_Stmt_Expression
    | PA2_prf => A2_Stmt_Expression
    | PA3_prf => A3_Stmt_Expression
    | PA4_prf => A4_Stmt_Expression
    | PA5_prf => A5_Stmt_Expression
    | PA6_prf => A6_Stmt_Expression
    | PA7_prf => A7_Stmt_Expression
    | PA8_prf => A8_Stmt_Expression
    | PA9_prf => A9_Stmt_Expression
    | PA10_prf => A10_Stmt_Expression
    | PA11_prf => A11_Stmt_Expression
    | PA12_prf => A12_Stmt_Expression
    | PA13_prf => A13_Stmt_Expression
    | _ => case p of
      PCredo_prf     (p1) => Credo_guard (premise p1)
    | POmnis_prf     (p1) => Omnis_guard (premise p1)
    | PInT_prf       (p1) => (InT_guard p1; InT_Stmt_Expression (premise p1))

    | PMP_prf (p1,p2) => MP_Stmt_Expression (premise p1) (premise p2)
    | _ => case p of PIdent_prf (th,a) => Ident_Stmt_Expression th a
    | PCut_prf (p1, p2) => Cut_Stmt_Expression (premise p1) (premise p2)
    | PImplL_prf (p1, p2) => ImplL_Stmt_Expression (premise p1) (premise p2)
    | PImplR_prf p => ImplR_Stmt_Expression (premise p)

    | PConjL_prf (fs,gs,p) => ConjL_Stmt_Expression fs gs (premise p)
    | PConjR_prf ps => ConjR_Stmt_Expression (List.map premise ps)
    | PDisjR_prf (fs,gs,p) => DisjR_Stmt_Expression fs gs (premise p)
    | PDisjL_prf ps => DisjL_Stmt_Expression (List.map premise ps)

    | _ => case p of PNegR_prf  p    => NegR_Stmt_Expression (premise p)
    | PNegL_prf (f,p) => NegL_Stmt_Expression f (premise p)

    | PForaL_prf (A,va,x,p) => (quant_inst_guard "ForaL" A va; ForaL_Stmt_Expression A va x (premise p))
    | PExisR_prf (A,va,x,p) => (quant_inst_guard "ExisR" A va; ExisR_Stmt_Expression A va x (premise p))
    | PForaR_prf (A,y,x,ty,p) => ForaR_Stmt_Expression A y x ty (premise p)
    | PExisL_prf (A,y,x,ty,p) => ExisL_Stmt_Expression A y x ty (premise p)
    
    | _ => case p of  PComprElimAx_prf x => ComprElimAx_Stmt_Expression x
    | _ => case p of PComprIntroAx_prf x => ComprIntroAx_Stmt_Expression x
    | _ => case p of PEpsIndAx_prf        => EpsIndAx_Stmt_Expression
    | _ => case p of PPowSetAx_prf        => PowSetAx_Stmt_Expression

    
    | _ => case p of PIffFwd_prf => IffFwd_Stmt_Expression
    | _ => case p of PIffBwd_prf => IffBwd_Stmt_Expression
    | _ => case p of PIffIntro_prf => IffIntro_Stmt_Expression
    | PPedestalDef_prf (nm, vars) => PedestalDefinitions.lookup_stmt nm vars
    | PEqElemAx_prf => EqElemAx_Stmt_Expression
    | PHeredityAx_prf => HeredityAx_Stmt_Expression
    | PSizeLimElimAx_prf => SizeLimElimAx_Stmt_Expression
    | PSizeLimIntroAx_prf => SizeLimIntroAx_Stmt_Expression
    | PPairSetAx_prf => PairSetAx_Stmt_Expression
    | POmegaSetAx_prf => OmegaSetAx_Stmt_Expression ()
    | PThm_prf nm => #stmt (named_entry nm)
    | PAlias_prf _ => raise (excErr "inference_conclusion: PAlias_prf is derived by derive")
    | PSlot_prf _ => raise (excErr "inference_conclusion: PSlot_prf outside a proof alias")
    | PReflDec_prf p => ReflDec_Stmt_Expression p
    | PIfDef_prf (phi, A, B, z) => IfDef_Stmt_Expression phi A B z
    | PTarskiAx_prf => TarskiAx_Stmt_Expression ()
    | PEpsChoiceAx_prf x => EpsChoiceAx_Stmt_Expression x
    | PEpsClassAx_prf x => EpsClassAx_Stmt_Expression x
    | PEncAx_prf (former, name, vars) => EncAx_Stmt_Expression former name vars
    | PSigmaAx_prf (phi, t, x) => SigmaAx_Stmt_Expression phi t x
    | PSigmaClassAx_prf (a, t, x) => SigmaClassAx_Stmt_Expression a t x
    | PZetaAx_prf (x, t) => ZetaAx_Stmt_Expression x t
    | PZetaClassAx_prf (a, t, x, z) => ZetaClassAx_Stmt_Expression a t x z
    | PBinderDef_prf (n, x, phi, aux) => #1 (BinderDef n x phi aux))
  ;


  (* env: the statements that the premises of the nearest enclosing alias prove, read by its slots *)
  fun derive_in (env : Stmt.Expression list) (pp : Prf) : Stmt.Expression =
    let
      (* [WHY] one table per env: the statement of a slot depends on the enclosing alias *)
      val conclusions = NodeMemo.new node_hash : (Prf, Stmt.Expression) NodeMemo.table
      fun go (q as Prf_id p) = NodeMemo.lookup conclusions q (fn () =>
        case p of
            PSlot_prf i =>
              if i >= 0 andalso i < List.length env then List.nth (env, i)
              else raise (excErr "derive: PSlot_prf outside a proof alias")
          | PAlias_prf (_, ps, b) => derive_in (List.map go ps) b
          | _ => inference_conclusion go q)
    in go pp end
  fun derive p = derive_in [] p;

  (* [WHY] A derived rule (an SML function building pedestal steps) was inlined at
     every use, so derivation pages listed hundreds of steps per script line, and a premise proof
     stored next to an expansion containing it would double the size at every nesting level.  The
     rule is therefore run on slot theorems: the slot theorem i is the statement of premise i with the proof
     PSlot_prf i.  Soundness: that statement is already proved, by premise i, and the statement
     computed for the body from the statements of the premises must be the one the rule returned (#8206:
     a slot kept from another alias would be read as a premise of this one). *)
  fun alias (nm : string) (rule : Thm list -> Thm) (premises : Thm list) : Thm =
    let val slots = List.tabulate (List.length premises,
                                   fn i => (#1 (List.nth (premises, i)), Prf_id (PSlot_prf i)))
        val (st, body) = rule slots
    in if derive_in (List.map #1 premises) body = st then ()
       else raise (excErr ("Thm.alias: the body of " ^ nm ^ " derives another statement"));
       (st, Prf_id (PAlias_prf (nm, List.map #2 premises, body)))
    end

  (** NEW DEFINITION OF "check": **)
  fun check (p:Prf) : Thm = (derive p, p);

  (** OLD DEFINITION OF "check": **)
  fun slow_check (Prf_id p:Prf) : Thm =
    case p of
      PWeakening_prf (A,p1) => Weakening A (check p1)
    | PWeak_prf      (l,p1) => Weak      l (check p1)
    | PInCtx_prf     (l,p1) => InCtx     l (check p1)
    | PA0_prf => A0_closed

    | POmnis_prf p1 => Omnis (check p1)
    | PInT_prf p1 => InT (check p1)
    | PCredo_prf p1 => Credo (check p1)

    | PA1_prf => A1_closed
    | PA2_prf => A2_closed
    | PA3_prf => A3_closed
    | PA4_prf => A4_closed
    | PA5_prf => A5_closed
    | PA6_prf => A6_closed
    | PA7_prf => A7_closed
    | PA8_prf => A8_closed
    | PA9_prf => A9_closed
    | PA10_prf => A10_closed
    | PA11_prf => A11_closed
    | PA12_prf => A12_closed
    | PA13_prf => A13_closed
    | PMP_prf (p1,p2) => MP (check p1) (check p2)
    | PIdent_prf (th,a) => Ident th a
    | PCut_prf (p1, p2) => Cut (check p1) (check p2)
    | PImplL_prf (p1, p2) => ImplL (check p1) (check p2)
    | PImplR_prf p => ImplR (check p)

    | PConjL_prf (fs,gs,p) => ConjL fs gs (check p)
    | PConjR_prf ps => ConjR (List.map check ps)
    | PDisjR_prf (fs,gs,p) => DisjR fs gs (check p)
    | PDisjL_prf ps => DisjL (List.map check ps)

    | PNegR_prf  p    => NegR (check p)
    | PNegL_prf (f,p) => NegL f (check p)

    | PForaL_prf (A,va,x,p) => ForaL A va x (check p)
    | PExisR_prf (A,va,x,p) => ExisR A va x (check p)
    | PForaR_prf (A,y,x,ty,p) => ForaR A y x ty (check p)
    | PExisL_prf (A,y,x,ty,p) => ExisL A y x ty (check p)
    
    |  PComprElimAx_prf x => ComprElimAx_closed x
    | PComprIntroAx_prf x => ComprIntroAx_closed x
    | PEpsIndAx_prf => EpsIndAx_closed
    | PPowSetAx_prf => PowSetAx_closed

    
    | PIffFwd_prf => IffFwd_closed
    | PIffBwd_prf => IffBwd_closed
    | PIffIntro_prf => IffIntro_closed
    | PPedestalDef_prf (nm, vars) => PedestalDefByName nm vars
    | PEqElemAx_prf => EqElemAx_closed
    | PHeredityAx_prf => HeredityAx_closed
    | PSizeLimElimAx_prf => SizeLimElimAx_closed
    | PSizeLimIntroAx_prf => SizeLimIntroAx_closed
    | PPairSetAx_prf => PairSetAx_closed
    | POmegaSetAx_prf => OmegaSetAx ()
    | PThm_prf nm => (#stmt (named_entry nm), Prf_id (PThm_prf nm))
    | PAlias_prf _ => (derive (Prf_id p), Prf_id p)
    | PSlot_prf _ => raise (excErr "slow_check: PSlot_prf outside a proof alias")
    | PReflDec_prf p => ReflDec p
    | PIfDef_prf (phi, A, B, z) => IfDef phi A B z
    | PTarskiAx_prf => TarskiAx ()
    | PEpsChoiceAx_prf x => EpsChoiceAx_closed x
    | PEpsClassAx_prf x => EpsClassAx_closed x
    | PEncAx_prf (former, name, vars) => EncAx former name vars
    | PSigmaAx_prf (phi, t, x) => SigmaAx phi t x
    | PSigmaClassAx_prf (a, t, x) => SigmaClassAx a t x
    | PZetaAx_prf (x, t) => ZetaAx_closed x t
    | PZetaClassAx_prf (a, t, x, z) => ZetaClassAx a t x z
    | PBinderDef_prf (n, x, phi, aux) => BinderDef n x phi aux
  ;



  (* prints every step of the proof, premises first, one bar per level; the premises of a proof
     alias are shown, its body (whose slots have no statement of their own) is not *)
  fun show_proof (th : Thm) : unit =
    let
      fun go n (q as Prf_id p) =
        (List.app (go (n + 1)) (case p of PAlias_prf (_, ps, _) => ps | _ => prev_proofs q);
         print (concat (List.tabulate (n, fn _ => "|")));
         Thm_show (check q))
    in go 0 (prf th) end;

  fun syntacticVerifyRule (Prf_id p : Prf) : bool =
    case p of
        PA0_prf => true
      | PA1_prf => true
      | PA2_prf => true
      | PA3_prf => true
      | PA4_prf => true
      | PA5_prf => true
      | PA6_prf => true
      | PA7_prf => true
      | PA8_prf => true
      | PA9_prf => true
      | PA10_prf => true
      | PA11_prf => true
      | PA12_prf => true
      | PA13_prf => true
      | PIdent_prf _ => true
      | PImplR_prf _ => true
      | PConjL_prf _ => true
      | PConjR_prf _ => true
      | PDisjR_prf _ => true
      | PDisjL_prf _ => true
      | PNegR_prf _ => true
      | PNegL_prf _ => true
      | PForaL_prf _ => true
      | PExisR_prf _ => true
      | PForaR_prf _ => true
      | PExisL_prf _ => true
      | PWeakening_prf _ => true
      | PWeak_prf _ => true
      | PInCtx_prf _ => true
      | POmnis_prf _ => true
      | PInT_prf _ => true
      | PCredo_prf _ => true
      | PMP_prf _ => true
      | PCut_prf _ => true
      | PImplL_prf _ => true
      | PComprElimAx_prf x => x <> GlobVar.vphi
      | PComprIntroAx_prf x => x <> GlobVar.vphi
      | PEpsIndAx_prf => true
      | PPowSetAx_prf => true
      | PIffFwd_prf => true
      | PIffBwd_prf => true
      | PIffIntro_prf => true
      | PPedestalDef_prf (nm, _) =>
          if PedestalDefinitions.is_registered nm then true
          else raise (excErr ("syntacticVerifyPass: unregistered pedestal definition " ^ nm))
      | PEqElemAx_prf => true
      | PHeredityAx_prf => true
      | PSizeLimElimAx_prf => true
      | PSizeLimIntroAx_prf => true
      | PPairSetAx_prf => true
      | POmegaSetAx_prf => true
      | PThm_prf nm => (named_entry nm; true)
      | PAlias_prf _ => true
      | PSlot_prf _ => true
      | PReflDec_prf _ => true
      | PIfDef_prf (phi, A, B, _) =>
          PedestalDefinitions.is_object_level_fm0 phi andalso PedestalDefinitions.is_object_level_class0 A
          andalso PedestalDefinitions.is_object_level_class0 B
      | PTarskiAx_prf => true
      | PEpsChoiceAx_prf x => x <> GlobVar.vphi
      | PEpsClassAx_prf x => x <> GlobVar.vphi
      | PEncAx_prf (former, name, vars) => (ignore (EncAx_Stmt_Expression former name vars); true)
      | PSigmaAx_prf (phi, t, _) =>
          PedestalDefinitions.is_object_level_fm0 phi andalso PedestalDefinitions.is_object_level_class0 t
      | PSigmaClassAx_prf (a, t, _) =>
          PedestalDefinitions.is_object_level_class0 a andalso PedestalDefinitions.is_object_level_class0 t
      | PZetaAx_prf (x, t) => x <> t andalso x <> GlobVar.vphi andalso t <> GlobVar.vphi
      | PZetaClassAx_prf (a, t, _, _) =>
          PedestalDefinitions.is_object_level_class0 a andalso PedestalDefinitions.is_object_level_class0 t
      | PBinderDef_prf (n, _, phi, _) => PedestalDefinitions.is_binder_definition n andalso PedestalDefinitions.is_object_level_fm0 phi
  fun syntacticVerifyPass (p : Prf) : bool = List.all syntacticVerifyRule (distinct_nodes p);

  (* [WHY] #8082: the side conditions of every rule (syntacticVerifyPass), then the derivation of
     the statement; the list is empty (it was a trace of the steps). *)
  fun checkPipeline (p: Prf) : Thm * ((int * Thm * int) list) =
    if syntacticVerifyPass p then
      (check p, [])
    else
      raise (excErr "checkPipeline: verification pass failed");

  fun add_unique_str (s: string) (acc: string list) : string list =
    if List.exists (fn x => x = s) acc then acc else acc @ [s];

  fun merge_unique_strs (l1: string list) (l2: string list) : string list =
    List.foldl (fn (s, acc) => add_unique_str s acc) l1 l2;

  (* The axiom or the definition that one step of a proof uses itself.
     [WHY] No catch-all, as in rule_principle: a new rule must be classified here.
     An axiom about a defined symbol (axm_pair_set, axm_omega_is_set) counts as the axiom alone.
     A definition is reported by the name of its entry, not by an alias. *)
  datatype rule_use = UsesAxiom of string | UsesDefinition of string | UsesNothing
  fun rule_use (Prf_id p : Prf) : rule_use =
    case p of
        PPedestalDef_prf (nm, _) => UsesDefinition (PedestalDefinitions.canonical_name nm)
      | PBinderDef_prf (nm, _, _, _) => UsesDefinition nm
      | PIfDef_prf _ => UsesDefinition "def_class_conditional"
      | PA0_prf => UsesAxiom "axm_discourse_non_empty"
      | PA1_prf => UsesAxiom "axm_prop_weakening"
      | PA2_prf => UsesAxiom "axm_prop_frege"
      | PA3_prf => UsesAxiom "axm_prop_conj_left"
      | PA4_prf => UsesAxiom "axm_prop_conj_right"
      | PA5_prf => UsesAxiom "axm_prop_conj_intro"
      | PA6_prf => UsesAxiom "axm_prop_disj_left"
      | PA7_prf => UsesAxiom "axm_prop_disj_right"
      | PA8_prf => UsesAxiom "axm_prop_disj_elim"
      | PA9_prf => UsesAxiom "axm_prop_neg_elim"
      | PA10_prf => UsesAxiom "axm_prop_neg_intro"
      | PA11_prf => UsesAxiom "axm_prop_ex_falso"
      | PA12_prf => UsesAxiom "axm_prop_excluded_middle"
      | PA13_prf => UsesAxiom "axm_prop_verum"
      | PIffFwd_prf => UsesAxiom "axm_prop_iff_forward"
      | PIffBwd_prf => UsesAxiom "axm_prop_iff_backward"
      | PIffIntro_prf => UsesAxiom "axm_prop_iff_intro"
      | PComprElimAx_prf _ => UsesAxiom "axm_comprehension_elim"
      | PComprIntroAx_prf _ => UsesAxiom "axm_comprehension_intro"
      | PEpsIndAx_prf => UsesAxiom "axm_regularity"
      | PPowSetAx_prf => UsesAxiom "axm_exponent"
      | PEqElemAx_prf => UsesAxiom "axm_equal_elements"
      | PHeredityAx_prf => UsesAxiom "axm_heredity"
      | PSizeLimElimAx_prf => UsesAxiom "axm_size_limitation_elim"
      | PSizeLimIntroAx_prf => UsesAxiom "axm_size_limitation_intro"
      | PPairSetAx_prf => UsesAxiom "axm_pair_set"
      | POmegaSetAx_prf => UsesAxiom "axm_omega_is_set"
      | PTarskiAx_prf => UsesAxiom "axm_tarski_universes"
      | PEpsChoiceAx_prf _ => UsesAxiom "axm_global_choice"
      | PEpsClassAx_prf _ => UsesAxiom "axm_class_epsilon"
      | PEncAx_prf (former, _, _) => UsesAxiom ("axm_enc_" ^ former)
      | PSigmaAx_prf _ => UsesAxiom "axm_sigma"
      | PSigmaClassAx_prf _ => UsesAxiom "axm_sigma_class"
      | PZetaAx_prf _ => UsesAxiom "axm_zeta"
      | PZetaClassAx_prf _ => UsesAxiom "axm_zeta_class"
      | PThm_prf _ => UsesNothing  (* uses_of reads the stored proof *)
      | PAlias_prf _ => UsesNothing  (* premises and body are visited through distinct_nodes *)
      | PSlot_prf _ => UsesNothing
      | POmnis_prf _ => UsesNothing
      | PCredo_prf _ => UsesNothing
      | PInT_prf _ => UsesNothing
      | PWeakening_prf _ => UsesNothing
      | PWeak_prf _ => UsesNothing
      | PInCtx_prf _ => UsesNothing
      | PMP_prf _ => UsesNothing
      | PIdent_prf _ => UsesNothing
      | PCut_prf _ => UsesNothing
      | PConjL_prf _ => UsesNothing
      | PConjR_prf _ => UsesNothing
      | PDisjR_prf _ => UsesNothing
      | PDisjL_prf _ => UsesNothing
      | PImplL_prf _ => UsesNothing
      | PImplR_prf _ => UsesNothing
      | PNegL_prf _ => UsesNothing
      | PNegR_prf _ => UsesNothing
      | PForaL_prf _ => UsesNothing
      | PExisR_prf _ => UsesNothing
      | PForaR_prf _ => UsesNothing
      | PExisL_prf _ => UsesNothing
      | PReflDec_prf _ => UsesNothing

  (* The names that [own] gives for the steps of a proof, each once. A citation adds those of the stored proof, kept in [cell]. *)
  fun uses_of (cell : named_entry -> string list option ref) (own : Prf -> string option) (p : Prf) : string list =
    let
      fun step (Prf_id (PThm_prf nm), acc) =
            let val e = named_entry nm in merge_unique_strs acc (cached (cell e) (fn () => uses_of cell own (stored_proof nm e))) end
        | step (q, acc) = (case own q of SOME name => add_unique_str name acc | NONE => acc)
    in List.foldl step [] (distinct_nodes p) end

  val axioms_used = uses_of #axioms (fn q => case rule_use q of UsesAxiom a => SOME a | _ => NONE)
  val defs_used = uses_of #defs (fn q => case rule_use q of UsesDefinition d => SOME d | _ => NONE)

  (* [WHY] Read from the certificate that a step cites, not from the names in defs_used: an alias must not hide a
     postulate, and the rule IfDef is no use of the unchecked schema def_class_conditional. *)
  val unchecked_assumptions = uses_of #unchecked
    (fn Prf_id (PPedestalDef_prf (nm, _)) =>
          if PedestalDefinitions.is_registered nm
          then PedestalDefinitions.def_unchecked_assumption (PedestalDefinitions.lookup_cert nm) else NONE
      | _ => NONE)

  (* [WHY] #8225: a citation counts 1 in the proof as written; expanded, it counts the size of the
     proof it stands for, computed once per name. The expanded size grows exponentially with the
     depth of the citations and passed the 63-bit int on 2026-12-14 (Overflow in the page
     generator), so the counts are LargeInt. *)
  fun prf_count (cite : string -> LargeInt.int) (root : Prf) : LargeInt.int =
    let
      val counts = NodeMemo.new node_hash : (Prf, LargeInt.int) NodeMemo.table
      fun sum ps = List.foldl (fn (q, n) => LargeInt.+ (n, go q)) (LargeInt.fromInt 0) ps
      and go (q as Prf_id p) = NodeMemo.lookup counts q (fn () =>
        case p of
            PThm_prf nm => cite nm
          | PAlias_prf _ => sum (prev_proofs q)
          | _ => LargeInt.+ (LargeInt.fromInt 1, sum (prev_proofs q)))
    in go root end
  fun prf_node_count p = LargeInt.toInt (prf_count (fn _ => LargeInt.fromInt 1) p)
  fun prf_expanded_node_count p =
    prf_count (fn nm => let val e = named_entry nm in cached (#size e) (fn () => prf_expanded_node_count (stored_proof nm e)) end) p;

  fun prf_tree_summary (max_depth: int) (prf_root: Prf) : string =
    let
      fun indent 0 = ""
        | indent n = "  " ^ indent (n - 1)
      fun go d (q as Prf_id p) =
        let
          val pad = indent d
          fun node ctor [] = pad ^ ctor
            | node ctor ps =
                pad ^ ctor ^ " (" ^
                (if d >= max_depth then String.concatWith ", " (List.map (fn _ => "...") ps) ^ ")"
                 else "\n" ^ String.concatWith ",\n" (List.map (go (d + 1)) ps) ^ "\n" ^ pad ^ ")")
          fun named nm = ProofPasses.ctor_name p ^ " (\"" ^ nm ^ "\")"
        in
          case p of
              PPedestalDef_prf (nm, _) => node (named nm) []
            | PThm_prf nm => node (named nm) []
            | PAlias_prf (nm, _, b) => node (named nm) [b]
            | PSlot_prf i => node ("PSlot_prf " ^ Int.toString i) []
            | _ => node (ProofPasses.ctor_name p) (prev_proofs q)
        end
    in
      "(* Total pedestal Prf nodes: " ^ Int.toString (prf_node_count prf_root) ^ " *)\n" ^
      go 0 prf_root
    end;

end; 

structure Thm = struct
  open ThmWithPrf;
end;

open Thm;

(* some additional pretty printing, because it was not possible to define beforehand *)
fun Thm_dStr (A:Thm) : string = (
  Stmt_Expression_dStr dStr_init (Thm.Stmt_Expression A)
);

val  Thm_pp = ref  Thm_dStr;

(* show theorem *)
fun Thm_show (te:Thm) = print_endl (!Thm_pp te);

val Ded = ImplR;

(* The pedestal is complete: typetheory.ML, PedestalLoading. *)
val _ = PedestalLoading.finish ();
