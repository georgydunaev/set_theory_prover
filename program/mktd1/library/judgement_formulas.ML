(* The axioms and rules about truth and derivability: soundness, completeness, Omnis, Credo, InT, and the rules of binders, as the entries of the index show them (entries.ML).
   No library that proves a theorem uses this file. *)
use "mktd1/library/class_theory_formulas.ML";

fun soundness_def_entry_show () = (
  
);

fun soundness_of_T_axm_entry_fm () = (
  let
    open GlobVar;

    val right_fm = (EVar vphi);
    
    val ant = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpTau)))
      ,
        (*(EVar vG)*)
        empctx
      ,
        right_fm
        (***(EVar vphi)***)
      )
      )))
      )))
    );

       
    val eval_kon = (
      (EAnti
        (EVar vphi)
      )
    );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression)) 
      (EInject (HP (TpImpl
      (
        ant
      ,
        eval_kon
      )
      )))
      )
    );

  in
    f
  end
);


fun soundness_of_F_axm_entry_fm () = (
  let
    open GlobVar;
    val ant = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpFau)))
      ,
        (*(EVar vG)*)
        empctx
      ,
        (EVar vphi)
      )
      )))
      )))
    );
    
    val kon = (
      (EAnti
        (EVar vphi)
      )
    );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression)) 
      (EInject (HP (TpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
    );

  in
    f
  end
);

(* Omnis (pedestal rule POmnis_prf, Thm.Omnis): from a derivation of (T, G |- phi) in any theory T,
   derive (F, [] |- Holds(T, G |- phi)). The premise has no free variable of sort Variable or Type
   (PedestalDefinitions.free_codes_stmt, #8239). Displayed for T = F and G = []:
   premise <<alpha>>, conclusion Holds(F, [] |- alpha). *)
fun omnis_rul () : Rule = (
  let
    open GlobVar;
    val prem = EAnti (EVar valpha)
    val concl =
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (EInject (HI (IpFau)))
      ,
        empctx
      ,
        (EVar valpha)
      )
      )))
      )))
  in
    ("Omnis", [], [prem], concl)
  end
);

(* Credo (pedestal rule PCredo_prf, Thm.Credo), entry rul_soundness_of_full_theory: from (F, [] |- Holds(S)) derive S, the
   converse of Omnis. [WHY] Until then shown as the formula
   forall phi ((F, [] |- phi) --> eval(phi)), which reads as an axiom; the pedestal rule has a premise.
   Displayed like Omnis: premise Holds(F, [] |- alpha), conclusion <<alpha>>. *)
fun credo_rul () : Rule = (
  let
    open GlobVar;
    val prem =
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (EInject (HI (IpFau)))
      ,
        empctx
      ,
        (EVar valpha)
      )
      )))
      )))
  in
    ("Credo", [], [prem], EAnti (EVar valpha))
  end
);

(* The rule BinderDef with a registered binder definition of the pedestal (D11 option 2): the
   conclusion is the definition, shown with its body variable P. *)
fun binder_definition_rul (rule_name, definition) () : Rule =
  (rule_name, [], [], PedestalDefinitions.binder_canonical_formula definition);

val at_most_one_binder_rul = binder_definition_rul ("AtMostOneBinder", "def_at_most_one_binder");
val exists_unique_binder_rul = binder_definition_rul ("ExistsUniqueBinder", "def_exists_unique_binder");
val description_binder_rul = binder_definition_rul ("DescriptionBinder", "def_description_binder");

(* InT (pedestal rule PInT_prf, Thm.InT): from (F, G |- phi), derived without Omnis, Credo and
   axioms about Enc, derive (T, G |- phi). *)
fun in_t_rul () : Rule = (
  let
    open GlobVar;
    fun stmt th = EInject (HP (TpHolds (EInject (HA (ApStmt (EInject (HI th), EVar vGamma, EVar vphi))))))
  in
    ("InT", [TransferableProof],
     [stmt IpFau], stmt IpTau)
  end
);

fun soundness_def_entry_show () = (
  let
    val _ = Truth.Expression.show (soundness_of_T_axm_entry_fm ());
    val _ = Truth.Expression.show (soundness_of_F_axm_entry_fm ());
  in
    ()
  end
);

(* ========================================================================= *)
(* Decoupled Semantic Completeness (Omniscience, stm_semantic_completeness_of_full_theory) vs. Syntactic         *)
(* Negation-Completeness (stm_negation_completeness_of_full_theory) in MKTD1A-system (MKTD1A-theory) [Goal 4.1]:   *)
(*   Note: Fixes a previous AI model's erroneous comment that had described  *)
(*   syntactic negation-completeness on the semantic completeness formula    *)
(*   by completely decoupling the two principles into separate entries:      *)
(*   1. Semantic Completeness / Omniscience (Entry stm_semantic_completeness_of_full_theory                      *)
(*      stm_semantic_completeness_of_full_theory, pedestal constructor              *)
(*      POmnisSem_prf / POmnis_prf):                                         *)
(*        forall (phi:Fm) without free variables, [[phi]] ==> (F, [] |- phi)   *)
(*      Asserts that every sentence phi that evaluates to true under the     *)
(*      intended metatheoretic evaluation eval_M is                          *)
(*      derivable in the full theory F with empty undischarged context [].   *)
(*   2. Syntactic Negation-Completeness (Entry stm_negation_completeness_of_full_theory                          *)
(*      stm_negation_completeness_of_full_theory, pedestal constructor              *)
(*      POmnisNeg_prf):                                                      *)
(*        forall (phi:Fm) without free variables,                            *)
(*          not (F, [] |- not phi) ==> (F, [] |- phi)                        *)
(*      Asserts syntactic negation-completeness of the full theory F: if     *)
(*      the negation of sentence phi is not derivable in F from [], then     *)
(*      phi itself is derivable in F from [].                                *)
(*   3. Conditional Equivalence (reconciled with foundations/010_logic.tex): *)
(*      In a fixed classical interpretation M, soundness of F                *)
(*      ((F, [] |- psi) ==> eval_M(psi), Entry rul_soundness_of_full_theory)*)
(*      together with syntactic negation-completeness (stm_negation_completeness_of_full_theory) implies         *)
(*      semantic completeness (omniscience, stm_semantic_completeness_of_full_theory): if eval_M(phi) holds,     *)
(*      soundness rules out (F, [] |- not phi), so negation-completeness     *)
(*      yields (F, [] |- phi). Conversely, semantic completeness (stm_semantic_completeness_of_full_theory)      *)
(*      together with classical semantic bivalence (eval_M(phi) or           *)
(*      eval_M(not phi)) implies syntactic negation-completeness (stm_negation_completeness_of_full_theory).     *)
(* ========================================================================= *)

(* No variable is free in the formula phi: for all v : Variable, not Fm.IFV(v, phi).
   [WHY] The next two statements are false without it: x = {} is true at one value of x and false at others, so neither it nor its
   negation is derivable in F (docs/reference/models/mktd1_model.tex, "Three statements about F"; GitHub #28). *)
fun no_free_variable phi : Truth.Expression =
  Fora (TyVariable_id (GlobVar.vv,TVariable))
    (EInject (HP (TpNeg (EInject (HP (TpIFV (EVar GlobVar.vv,EInject (HLT (VFm (EVar phi))))))))));

fun semantic_completeness_of_F_axm_entry_fm () = (
  let
    open GlobVar;
    
    val kon = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpFau)))
      ,
        (*(EVar vG)*)
        empctx
      ,
        (EVar vphi)
      )
      )))
      )))
    );
    
    val ant = (
      (EAnti
        (EVar vphi)
      )
    );
    
    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression)) 
      (Impl (no_free_variable vphi) (Impl ant kon))
      )
    );
  in
    f
  end
);

val completeness_of_F_axm_entry_fm = semantic_completeness_of_F_axm_entry_fm;

fun negation_completeness_of_F_axm_entry_fm () = (
  let
    open GlobVar;

    val neg_phi = (
      EInject (HP (TpNeg
      (
        EAnti (EVar vphi) (* inside a formula, 'phi : Fm' is used through its antiquotation *)
      )))
    );

    val not_f_derives_neg_phi = (
      EInject (HP (TpNeg
      (
        EInject (HP (TpHolds
        (EInject (HA (ApStmt
        (
          EInject (HI (IpFau)),
          empctx,
          Fm_EQuote neg_phi (* D1: the slot holds the formula <~[phi]> *)
        )
        )))
        ))
      )))
    );

    val f_derives_phi = (
      EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        EInject (HI (IpFau)),
        empctx,
        EVar vphi
      )
      )))
      ))
    );

    val f : Truth.Expression = (
      (Fora (TyVariable_id (vphi,TTruth_Expression)) 
      (Impl (no_free_variable vphi) (Impl not_f_derives_neg_phi f_derives_phi))
      )
    );

  in
    f
  end
);

(* If F proves that phi is derivable from Gamma in F, then phi is derivable from Gamma in F. *)
fun conecessitation_stm_fm () : Truth.Expression =
  let
    open GlobVar
    fun derivable_in_F (context, formula) =
      EInject (HP (TpHolds (EInject (HA (ApStmt (EInject (HI IpFau), context, formula))))))
    val derivable = derivable_in_F (EVar vGamma, EVar vphi)
  in
    Fora (TyVariable_id (vGamma, TCtx))
      (Fora (TyVariable_id (vphi, TTruth_Expression))
        (EInject (HP (TpImpl (derivable_in_F (Ctx_EQuote (XCtx []), Fm_EQuote derivable), derivable)))))
  end;

fun in_T_then_in_F_axm_entry_fm () = (
  let
    open GlobVar;
    
    (** Local variables: **)
    val localctxvar = vGamma;
    

    val ant = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpTau)))
      ,
        (*(EVar vG)*)
        
        ( (EVar localctxvar))
      ,
        (EVar vphi)
      )
      )))
      )))
    );

    val kon = (
      (EInject (HP (TpHolds
      (EInject (HA (ApStmt
      (
        (*(EVar vF)*)
        (EInject (HI (IpFau)))
      ,
        (*(EVar vG)*)
        
        ( (EVar localctxvar))
      ,
        (EVar vphi)
      )
      )))
      )))
    );
    (**  **)
    val f : Truth.Expression = (
      (Fora (TyVariable_id (localctxvar,TCtx))
      (Fora (TyVariable_id (vphi,TTruth_Expression))
      (EInject (HP (TpImpl
      (
        ant
      ,
        kon
      )
      )))
      )
      )
    );
  in
    f
  end
);


(*********************************************************)
