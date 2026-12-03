(**
  program/newchecker/07_theorems.ML
  Component lines 10277..11226 of newchecker architecture.
**)

(* ":>" is needed here to avoid the fatal direct access to the type "Thm" *)
(*
signature THMS =
sig
  structure ThmWithoutPrf:ThmWithoutPrf
  structure ThmWithPrf:ThmWithPrf
end
  (*
  val q:Thm = (([],Top), PCheat_prf ([],Bot));
  *)

structure THMS:>THMS =
struct
...
end
; (*THMS*)
open THMS;

*)

(**** TODO! WIP, UNCOMMENT
structure ThmWithoutPrf:>ThmWithoutPrf =
struct
  type Thm = Stmt_Expression

  (** Getters **)
  fun Stmt_Expression (t:Thm): Stmt.Expression = t;

  (** Inference rules **)

  val cheat = cheat_Stmt_Expression;
  val Weakening = Weakening_Stmt_Expression;
  val Weak = Weak_Stmt_Expression;
  val InCtx = InCtx_Stmt_Expression;
  val Ident = Ident_Stmt_Expression;
  val Cut = Cut_Stmt_Expression;
  val ImplL = ImplL_Stmt_Expression;
  val ImplR : Thm->Thm = ImplR_Stmt_Expression;
  val Or1R = Or1R_Stmt_Expression;
  val Or2R = Or2R_Stmt_Expression;
  val OrL = OrL_Stmt_Expression;
  val And1L = And1L_Stmt_Expression;
  val And2L = And2L_Stmt_Expression;
  val AndR = AndR_Stmt_Expression;

  val NegL = NegL_Stmt_Expression;
  val NegR = NegR_Stmt_Expression;
  (*val ForaL = ForaL_Stmt_Expression;*)
  (*val ForaL = ForaL_Stmt_Expression; *)
  val ForaL = ForaL_Stmt_Expression;
  val ExisR = ExisR_Stmt_Expression;
  val ForaR = ForaR_Stmt_Expression;
  val ExisL = ExisL_Stmt_Expression;
  val SubDef = SubDef_Stmt_Expression;
  val SetDef = SetDef_Stmt_Expression;

  val A0 = A0_Stmt_Expression;
  val MP = MP_Stmt_Expression;
  (* val MP = MP_Stmt_Expression; *)
  val IffDef = IffDef_Stmt_Expression;
  val EqDef = EqDef_Stmt_Expression;
  val ComprAx = ComprAx_Stmt_Expression;
  val EpsIndAx = EpsIndAx_Stmt_Expression;
  val PowSetAx = PowSetAx_Stmt_Expression;
  val PowDef = PowDef_Stmt_Expression;

  fun show_proof (th:Thm) = (print_endl "(proof is not stored in memory)"; Stmt.Expression.show th);
  fun prf_show (th:Thm) = (print_endl "(proof is not stored in memory)"; Stmt.Expression.show th);
end
;
****)
(* [WHY] LCF trust boundary (GitLab #8080).  `Thm` is ABSTRACT outside
   ThmWithPrf: the only ways to obtain a Thm are the inference rules, axioms,
   kernel definitions and the proof checkers (`check`, `slow_check`,
   `checkPipeline`, ...).  Before #8080 the ascription was commented out and
   `type Thm = Stmt.Expression * Prf` was transparent, so any SML code could
   build `(anyStmt, anyPrf) : Thm`.  Never make Thm transparent again; add new
   rules to this signature instead.  Generic pairing helpers (par, par2, par3,
   app) and internal checker helpers (calcPlusT, calcPlusV) are not exported. *)
signature THM_KERNEL =
sig
  type Thm
  datatype PrePrint = CStage of int * Stmt.Expression

  (* accessors *)
  val Stmt_Expression : Thm -> Stmt.Expression
  val prf : Thm -> Prf
  val Thm_show : Thm -> unit
  val show_proof : Thm -> unit
  val prf_show : Thm -> unit
  val prf_show' : Thm -> unit

  (* proof checkers: the only way to turn a Prf into a Thm *)
  val derive : Prf -> Stmt.Expression
  val check : Prf -> Thm
  val slow_check : Prf -> Thm
  val checkPlus : int -> Prf -> int -> Thm * (int * Thm * int) list
  val checkPipeline : Prf -> Thm * (int * Thm * int) list
  val axiomDischargePass : int -> Prf -> int -> Thm * (int * Thm * int) list
  val syntacticVerifyPass : Prf -> bool
  val typingVerifyPass : Prf -> bool
  val solveTrivialSubgoal : Theory.Expression -> Truth.Expression list -> Truth.Expression -> Thm option

  (* proof inspection *)
  val axioms_used : Prf -> string list
  val defs_used : Prf -> string list
  (* The unchecked statements a proof depends on, directly or through other theorems: the
     general definitions on KernelDefinitions.general_definition_allowlist (5.01, 5.02, ...).
     (Thm.cheat is disabled, and Prf_p has no cheat constructor since D9.) Computed from the proof
     inside the sealed Thm, so no code outside the kernel can hide the dependency. Empty means
     the proof is fully checked. *)
  val unchecked_assumptions : Prf -> string list
  (* Goal 1 (#8114): the extension of the core (MK + global choice + Tarski, docs/extensions.txt)
     that the last rule of a proof belongs to, NONE for a core rule; and the extensions a whole
     proof uses.  Empty means the proof uses only core axioms, core rules and definitions. *)
  val rule_extension : Prf -> string option
  val extensions_used : Prf -> string list
  val prev_proofs : Prf -> Prf list
  val linearize : int -> Prf -> (int * Prf) list
  val prf_node_count : Prf -> int
  val prf_tree_summary : int -> Prf -> string
  val print_line_of_proof : int -> Prf -> unit
  val add_unique_str : string -> string list -> string list
  val merge_unique_strs : string list -> string list -> string list
  val repeat : ('a -> 'a) -> int -> 'a -> 'a

  (* disabled development escape hatch: always raises *)
  val cheat : Theory.Expression -> Ctx.Expression -> Truth.Expression -> Thm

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

  (* Hilbert-style propositional axioms in the Henkin theory *)
  val A0 : Variable -> Thm
  val A1 : Ctx.Expression -> Truth.Expression -> Truth.Expression -> Thm
  val A2 : Ctx.Expression -> Truth.Expression -> Truth.Expression -> Truth.Expression -> Thm
  val A3 : Ctx.Expression -> Truth.Expression -> Truth.Expression -> Thm
  val A4 : Ctx.Expression -> Truth.Expression -> Truth.Expression -> Thm
  val A5 : Ctx.Expression -> Truth.Expression -> Truth.Expression -> Thm
  val A6 : Ctx.Expression -> Truth.Expression -> Truth.Expression -> Thm
  val A7 : Ctx.Expression -> Truth.Expression -> Truth.Expression -> Thm
  val A8 : Ctx.Expression -> Truth.Expression -> Truth.Expression -> Truth.Expression -> Thm
  val A9 : Ctx.Expression -> Truth.Expression -> Thm
  val A10 : Ctx.Expression -> Truth.Expression -> Truth.Expression -> Thm
  val A11 : Ctx.Expression -> Truth.Expression -> Thm
  val A12 : Ctx.Expression -> Truth.Expression -> Thm
  val A13 : Ctx.Expression -> Thm

  (* MK/NBG axioms *)
  val ComprAx : Fm_TyBound_t -> Thm
  val EpsChoiceAx : Fm_TyBound_t -> Thm
  val EpsIndAx : Class.Expression -> Thm
  val PowSetAx : Class.Expression -> Thm
  val HeredityAx : LVariable -> LVariable -> Thm
  val LeftInSoundAx : LVariable -> LVariable -> LVariable -> Thm
  val RightInSoundAx : LVariable -> LVariable -> LVariable -> Thm
  val PairSetAx : LVariable -> LVariable -> Thm
  val SizeLimAx : LVariable -> Thm
  val OmegaSetAx : unit -> Thm
  val CardLessOrderAx : LVariable -> LVariable -> Thm
  val IfTrueAx : Truth.Expression -> Class.Expression -> Class.Expression -> Thm
  val IfFalseAx : Truth.Expression -> Class.Expression -> Class.Expression -> Thm
  val VUniverseAx : unit -> Thm
  val TarskiAx : unit -> Thm
  val UnionSetAx : unit -> Thm
  val SigmaAx : Truth.Expression -> Class.Expression -> Variable -> Thm
  val SigmaClassAx : Class.Expression -> Class.Expression -> Variable -> Thm
  val ZetaAx : Truth.Expression -> Class.Expression -> Variable -> Thm
  val ZetaClassAx : Class.Expression -> Class.Expression -> Variable -> Variable -> Thm
  (* D11 option 2: BinderDef name x phi aux = (F, [] |- B x.phi <-> delta[phi/P])  (or = for a class binder) *)
  val BinderDef : string -> Variable -> Truth.Expression -> Variable list -> Thm

  (* conservative definitions *)
  val KernelDef : KernelDefinitions.def_cert -> LVariable list -> Thm
  val KernelDefByName : string -> LVariable list -> Thm
  val IffDef : Truth.Expression -> Truth.Expression -> Thm
  val EqDef : LVariable -> LVariable -> Thm
  val SubDef : LVariable -> LVariable -> LVariable -> Thm
  val SetDef : LVariable -> LVariable -> Thm
  val ProperClassDef : LVariable -> Thm
  val EmptySetDef : LVariable -> Thm
  val UnivClassDef : LVariable -> Thm
  val PowClassDef : LVariable -> LVariable -> Thm
  val TransDef : LVariable -> LVariable -> Thm
  val OrdDef : LVariable -> LVariable -> Thm
  val ClassOfOrdinalsDef : LVariable -> Thm
  val UnaryUnionDef : LVariable -> LVariable -> LVariable -> Thm
  val UnaryInterDef : LVariable -> LVariable -> LVariable -> Thm
  val BinUnionDef : LVariable -> LVariable -> LVariable -> Thm
  val BinInterDef : LVariable -> LVariable -> LVariable -> Thm
  val BigDomainDef : LVariable -> LVariable -> LVariable -> Thm
  val SingletonSetDef : LVariable -> LVariable -> Thm
  val UPairDef : LVariable -> LVariable -> LVariable -> Thm
  val DunaevOPairDef : LVariable -> LVariable -> Thm
  val SemiSingletonDef : LVariable -> LVariable -> LVariable -> Thm
  val SemiSingletonSubclassDef : LVariable -> LVariable -> Thm
  val CardLessEqDef : LVariable -> LVariable -> LVariable -> Thm
  val CardLessDef : LVariable -> LVariable -> Thm
  val CardinalityDef : LVariable -> LVariable -> Thm
  val IsCardinalDef : LVariable -> LVariable -> Thm
  val HereditaryDef : LVariable -> LVariable -> LVariable -> Thm
  val PowerfulDef : LVariable -> LVariable -> Thm
  val PairfulDef : LVariable -> LVariable -> LVariable -> Thm
  val TightDef : LVariable -> LVariable -> Thm
  val UniverseDef : LVariable -> Thm
  val NatModelDef : LVariable -> LVariable -> Thm
  val IndDef : LVariable -> LVariable -> Thm
  val OmegaDef : LVariable -> LVariable -> Thm
end;

structure ThmWithPrf :> THM_KERNEL =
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
(*  fun last ((s,p):Thm) = (s,Prf_id p);*)
  (*fun app4 (fs,fp) ((s,p):Thm) = ((fs a1 a2 a3 s),(fp p)); NO, IDEA IS FUTILE*)
(*GOOD*)
  (* The untrusted development escape hatch is disabled.  A theorem may only
     be obtained through a real derivation; Prf_p has no cheat constructor (D9). *)
  fun cheat (_ : Theory.Expression) (_ : Ctx.Expression)
            (_ : Truth.Expression) : Thm =
    raise (excErr "ThmWithPrf.cheat: untrusted development rule is disabled")
(*  freezes!
  val cheat = par3 (cheat_Stmt_Expression, cheat_prf);
*)
  val Weakening = app o par (Weakening_Stmt_Expression,Weakening_prf);

  val Weak = app o par (Weak_Stmt_Expression,Weak_prf);
  val InCtx = app o par (InCtx_Stmt_Expression,InCtx_prf);

  val Credo : Thm -> Thm = app (Credo_Stmt_Expression, Credo_prf);
  val Omnis : Thm -> Thm = app (Omnis_Stmt_Expression, Omnis_prf);

  val Ident = par2 (Ident_Stmt_Expression , Ident_prf );

  val Cut = app o app (Cut_Stmt_Expression,Cut_prf);
  val ImplL = app o app (ImplL_Stmt_Expression,ImplL_prf);
  val ImplR : Thm->Thm = app (ImplR_Stmt_Expression,ImplR_prf);
  val Or1R = app o par (Or1R_Stmt_Expression,Or1R_prf);
  val Or2R = app o par (Or2R_Stmt_Expression,Or2R_prf);
  val OrL = app o app (OrL_Stmt_Expression,OrL_prf);
  val And1L = app o par (And1L_Stmt_Expression,And1L_prf);
  val And2L = app o par (And2L_Stmt_Expression,And2L_prf);
  val AndR = app o app (AndR_Stmt_Expression,AndR_prf);
  val NegL = app o par (NegL_Stmt_Expression,NegL_prf);
  val NegR = app (NegR_Stmt_Expression,NegR_prf);
  (*val ForaL =  par3 (ForaL_Stmt_Expression,ForaL_prf);*)
  (*fun ForaL A t x (s,p) = (ForaL_Stmt_Expression A t x s, ForaL_prf A t x p);*)
  (* [WHY] Stratification of quantifier instances (audit 2026-11-26): instantiating an
     object-level body (Fm_0) with a reflective class term (antiquotation, eval, FV, Enc, ...)
     produced object-level statements such as (z) in y outside any quotation. As for ComprAx,
     an object-level body takes only an object-level (Class_0) term. Reflective bodies are
     unrestricted. *)
  fun quant_inst_guard (rule: string) (A: Truth.Expression expression) (va: Large.Obj.Expression) : unit =
    case (A, va) of
      (EInject (HQuote f), EInject (HLO (VClass t))) =>
        if KernelDefinitions.is_object_level_fm0 f andalso
           not (KernelDefinitions.is_object_level_class0 t)
        then raise (excErr (rule ^ ": an object-level formula cannot be instantiated with a reflective class term"))
        else ()
    (* [WHY] SOUNDNESS (#8109, external report 2026-11-28): VDec (t, A) only asserts that t has
       type A; nothing proves it. ExisR with VDec (0, Void) derived (exists (x : Void) Top).
       No proof uses VDec as an instance; refuse it until objects carry a checked type (#8105). *)
    | (_, EInject (HLO (VDec _))) =>
        raise (excErr (rule ^ ": an instance must be a class or a formula, not an object VDec (t, A) with an unchecked type"))
    | _ => ()
  fun ForaL A va x : Thm -> Thm =
    (quant_inst_guard "ForaL" A va; app (ForaL_Stmt_Expression A va x, ForaL_prf A va x))
  fun ExisR A va x : Thm -> Thm =
    (quant_inst_guard "ExisR" A va; app (ExisR_Stmt_Expression A va x, ExisR_prf A va x))
  fun ForaR A y x ty : Thm -> Thm = app (ForaR_Stmt_Expression A y x ty, ForaR_prf A y x ty);
  fun ExisL A y x ty : Thm -> Thm = app (ExisL_Stmt_Expression A y x ty, ExisL_prf A y x ty);
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  fun SubDef A' B' x' : Thm = (SubDef_Stmt_Expression A' B' x', SubDef_prf A' B' x');
  fun SetDef B' x' : Thm = (SetDef_Stmt_Expression B' x', SetDef_prf B' x');
  **)
  fun SubDef A' B' x' : Thm = (KernelDefinitions.lookup_stmt "DefSubclass" [A', B', x'], SubDef_prf A' B' x');
  fun SetDef B' x' : Thm = (KernelDefinitions.lookup_stmt "DefIsSet" [B', x'], SetDef_prf B' x');

  fun A0 (x:Variable) : Thm = (A0_Stmt_Expression x, A0_prf x);
  fun A1 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A1_Stmt_Expression l A B, A1_prf l A B);
  fun A2 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) (C:Truth.Expression) : Thm = (A2_Stmt_Expression l A B C, A2_prf l A B C);
  fun A3 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A3_Stmt_Expression l A B, A3_prf l A B);
  fun A4 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A4_Stmt_Expression l A B, A4_prf l A B);
  fun A5 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A5_Stmt_Expression l A B, A5_prf l A B);
  fun A6 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A6_Stmt_Expression l A B, A6_prf l A B);
  fun A7 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A7_Stmt_Expression l A B, A7_prf l A B);
  fun A8 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) (C:Truth.Expression) : Thm = (A8_Stmt_Expression l A B C, A8_prf l A B C);
  fun A9 (l:Ctx.Expression) (A:Truth.Expression) : Thm = (A9_Stmt_Expression l A, A9_prf l A);
  fun A10 (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Thm = (A10_Stmt_Expression l A B, A10_prf l A B);
  fun A11 (l:Ctx.Expression) (A:Truth.Expression) : Thm = (A11_Stmt_Expression l A, A11_prf l A);
  fun A12 (l:Ctx.Expression) (A:Truth.Expression) : Thm = (A12_Stmt_Expression l A, A12_prf l A);
  fun A13 (l:Ctx.Expression) : Thm = (A13_Stmt_Expression l, A13_prf l);
  val MP = app o app (MP_Stmt_Expression,MP_prf);
  (* fun MP ((s1,p1):Thm) ((s2,p2):Thm) : Thm = (MP_Stmt_Expression s1 s2, MP_prf p1 p2); *)
  fun IffDef (A(*:Truth.Expression*))(B(*:Truth.Expression*)) : Thm = (IffDef_Stmt_Expression A B, IffDef_prf A B)
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  fun EqDef (A':LVariable) (B':LVariable) : Thm = (EqDef_Stmt_Expression A' B', EqDef_prf A' B');
  **)
  fun EqDef (A':LVariable) (B':LVariable) : Thm = (KernelDefinitions.lookup_stmt "DefClassEq" [A', B'], EqDef_prf A' B');
  fun ComprAx (bphi as Fm_TyBound_id (TyBound_id (_, phi)) : Fm_TyBound_t) : Thm =
    if KernelDefinitions.is_object_level_fm0 phi then
      (ComprAx_Stmt_Expression bphi, ComprAx_prf bphi)
    else
      raise (excErr "ComprAx: requires object-level formula phi in Fm_0 (no TpHolds/EEval/FFI/IFV)");

  fun EpsIndAx (K:Class.Expression) : Thm = (EpsIndAx_Stmt_Expression K, EpsIndAx_prf K);
  fun PowSetAx (A:Class.Expression) : Thm = (PowSetAx_Stmt_Expression A, PowSetAx_prf A);
  (*|  PPowSetAx_prf of Class.Expression (* (A set) -> (Pow(A))*)*)
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  fun PowDef (v: LVariable) (K:Class.Expression) : Thm = (PowDef_Stmt_Expression v K, PowDef_prf v K);
  **)
  fun PowClassDef (K': LVariable) (x': LVariable) : Thm = (KernelDefinitions.lookup_stmt "DefPowerClass" [K', x'], PowClassDef_prf K' x');
  (** HOL4-Inspired Conservative Kernel Definition Rules **)
  fun KernelDef (cert: KernelDefinitions.def_cert) (vars: LVariable list) : Thm =
    (KernelDefinitions.def_stmt cert vars, KernelDef_prf (KernelDefinitions.def_name cert) vars);
  fun KernelDefByName (nm: string) (vars: LVariable list) : Thm =
    (KernelDefinitions.lookup_stmt nm vars, KernelDef_prf nm vars);
  (** PREVIOUS:
  fun UnivClassDef (x': LVariable) : Thm = (UnivClassDef_Stmt_Expression x', UnivClassDef_prf x');
  **)
  fun UnivClassDef (x': LVariable) : Thm = KernelDefByName "DefUniversalClass" [x'];
  fun LeftInSoundAx (X': LVariable) (Y': LVariable) (Z': LVariable) : Thm = (LeftInSoundAx_Stmt_Expression X' Y' Z', LeftInSoundAx_prf X' Y' Z');
  fun RightInSoundAx (X': LVariable) (Y': LVariable) (W': LVariable) : Thm = (RightInSoundAx_Stmt_Expression X' Y' W', RightInSoundAx_prf X' Y' W');
  fun HeredityAx (A': LVariable) (B': LVariable) : Thm = (HeredityAx_Stmt_Expression A' B', HeredityAx_prf A' B');
  (** PREVIOUS:
  fun TransDef (A': LVariable) (B': LVariable) : Thm = (TransDef_Stmt_Expression A' B', TransDef_prf A' B');
  **)
  fun TransDef (A': LVariable) (B': LVariable) : Thm = KernelDefByName "DefTransitiveClass" [A', B'];
  fun SizeLimAx (X': LVariable) : Thm = (SizeLimAx_Stmt_Expression X', SizeLimAx_prf X');
  fun CardLessOrderAx (A': LVariable) (B': LVariable) : Thm = (CardLessOrderAx_Stmt_Expression A' B', CardLessOrderAx_prf A' B');
  (** PREVIOUS:
  fun HereditaryDef (A': LVariable) (B': LVariable) (X': LVariable) : Thm = (HereditaryDef_Stmt_Expression A' B' X', HereditaryDef_prf A' B' X');
  fun PowerfulDef (U': LVariable) (B': LVariable) : Thm = (PowerfulDef_Stmt_Expression U' B', PowerfulDef_prf U' B');
  fun PairfulDef (U': LVariable) (A': LVariable) (B': LVariable) : Thm = (PairfulDef_Stmt_Expression U' A' B', PairfulDef_prf U' A' B');
  **)
  fun HereditaryDef (A': LVariable) (B': LVariable) (X': LVariable) : Thm = KernelDefByName "DefHereditaryClass" [A', B', X'];
  fun PowerfulDef (U': LVariable) (B': LVariable) : Thm = KernelDefByName "DefPowerfulClass" [U', B'];
  fun PairfulDef (U': LVariable) (A': LVariable) (B': LVariable) : Thm = KernelDefByName "DefPairfulClass" [U', A', B'];
  fun PairSetAx (A': LVariable) (B': LVariable) : Thm = (PairSetAx_Stmt_Expression A' B', PairSetAx_prf A' B');
  (** PREVIOUS:
  fun TightDef (U': LVariable) (B': LVariable) : Thm = (TightDef_Stmt_Expression U' B', TightDef_prf U' B');
  **)
  fun TightDef (U': LVariable) (B': LVariable) : Thm = KernelDefByName "DefTightClass" [U', B'];
  fun OmegaSetAx () : Thm = (OmegaSetAx_Stmt_Expression (), OmegaSetAx_prf ());
  fun IfTrueAx (phi: Truth.Expression) (A: Class.Expression) (B: Class.Expression) : Thm =
    (IfTrueAx_Stmt_Expression phi A B, IfTrueAx_prf phi A B);
  fun IfFalseAx (phi: Truth.Expression) (A: Class.Expression) (B: Class.Expression) : Thm =
    (IfFalseAx_Stmt_Expression phi A B, IfFalseAx_prf phi A B);
  (** PREVIOUS:
  fun UniverseDef (U': LVariable) : Thm = (UniverseDef_Stmt_Expression U', UniverseDef_prf U');
  **)
  fun UniverseDef (U': LVariable) : Thm = KernelDefByName "DefGrothendieckUniverse" [U'];
  fun ProperClassDef (K': LVariable) : Thm = KernelDefByName "DefIsProperClass" [K'];
  fun EmptySetDef (x': LVariable) : Thm = KernelDefByName "DefEmptySet" [x'];
  fun OrdDef (A': LVariable) (B': LVariable) : Thm = KernelDefByName "DefOrdinalClass" [A', B'];
  fun ClassOfOrdinalsDef (w': LVariable) : Thm = KernelDefByName "DefClassOfOrdinals" [w'];
  fun UnaryUnionDef (K': LVariable) (x': LVariable) (y': LVariable) : Thm = KernelDefByName "DefUnaryUnion" [K', x', y'];
  fun UnaryInterDef (K': LVariable) (x': LVariable) (y': LVariable) : Thm = KernelDefByName "DefUnaryIntersection" [K', x', y'];
  fun BigDomainDef (F': LVariable) (x': LVariable) (b': LVariable) : Thm = KernelDefByName "DefBigDomain" [F', x', b'];
  fun SingletonSetDef (a': LVariable) (x': LVariable) : Thm = KernelDefByName "DefSingletonSet" [a', x'];
  fun UPairDef (a': LVariable) (b': LVariable) (x': LVariable) : Thm = KernelDefByName "DefUnorderedPair" [a', b', x'];
  fun BinUnionDef (A': LVariable) (B': LVariable) (x': LVariable) : Thm = KernelDefByName "DefBinaryUnion" [A', B', x'];
  fun BinInterDef (A': LVariable) (B': LVariable) (x': LVariable) : Thm = KernelDefByName "DefBinaryIntersection" [A', B', x'];
  fun IndDef (X': LVariable) (a': LVariable) : Thm = KernelDefByName "DefInductiveClass" [X', a'];
  fun OmegaDef (x': LVariable) (Q': LVariable) : Thm = KernelDefByName "DefOmega" [x', Q'];
  fun CardLessEqDef (A': LVariable) (B': LVariable) (f': LVariable) : Thm = KernelDefByName "DefCardLessEq" [A', B', f'];
  fun CardinalityDef (K': LVariable) (a': LVariable) : Thm = KernelDefByName "DefCardinality" [K', a'];
  fun CardLessDef (A': LVariable) (B': LVariable) : Thm = KernelDefByName "DefCardLess" [A', B'];
  fun IsCardinalDef (C': LVariable) (K': LVariable) : Thm = KernelDefByName "DefIsCardinal" [C', K'];
  fun DunaevOPairDef (A': LVariable) (B': LVariable) : Thm = KernelDefByName "DefDunaevOrderedPair" [A', B'];
  fun SemiSingletonDef (s': LVariable) (x': LVariable) (y': LVariable) : Thm = KernelDefByName "DefSemiSingleton" [s', x', y'];
  fun SemiSingletonSubclassDef (s': LVariable) (A': LVariable) : Thm = KernelDefByName "DefSemiSingletonSubclass" [s', A'];
  fun NatModelDef (M': LVariable) (n': LVariable) : Thm = KernelDefByName "DefNaturalNumberModels" [M', n'];
  fun VUniverseAx () : Thm = (VUniverseAx_Stmt_Expression (), VUniverseAx_prf ());
  fun TarskiAx () : Thm = (TarskiAx_Stmt_Expression (), TarskiAx_prf ());
  fun UnionSetAx () : Thm = (UnionSetAx_Stmt_Expression (), UnionSetAx_prf ());
  fun SigmaAx phi t x : Thm = (SigmaAx_Stmt_Expression phi t x, SigmaAx_prf phi t x);
  fun SigmaClassAx a t x : Thm = (SigmaClassAx_Stmt_Expression a t x, SigmaClassAx_prf a t x);
  fun ZetaAx phi t x : Thm = (ZetaAx_Stmt_Expression phi t x, ZetaAx_prf phi t x);
  fun ZetaClassAx a t x z : Thm = (ZetaClassAx_Stmt_Expression a t x z, ZetaClassAx_prf a t x z);




  (* [WHY] prev_proofs is defined before derive because is_T_derivation needs it. It matches
     every constructor of Prf_p without a wildcard, so a new constructor that carries a subproof
     cannot be skipped silently (the compiler reports the missing case). *)
  fun prev_proofs (Prf_id p:Prf) : Prf list = (
  case p of
    PWeakening_prf (A, p1) => [p1]
  | PWeak_prf      (l, p1) => [p1]
  | PInCtx_prf     (l, p1) => [p1]

  | PCredo_prf     (p1) => [p1]
  | POmnis_prf     (p1) => [p1]
  | PInT_prf       (p1) => [p1]
  (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf  (p1) => [p1] *)
  (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf  (p1) => [p1] *)

  | PA0_prf v => []
  | PA1_prf _ => []
  | PA2_prf _ => []
  | PA3_prf _ => []
  | PA4_prf _ => []
  | PA5_prf _ => []
  | PA6_prf _ => []
  | PA7_prf _ => []
  | PA8_prf _ => []
  | PA9_prf _ => []
  | PA10_prf _ => []
  | PA11_prf _ => []
  | PA12_prf _ => []
  | PA13_prf _ => []
  | PMP_prf (p1,p2) => [p1, p2]
  | PIdent_prf a => []
  | PCut_prf (p1, p2) => [p1, p2]
  | PImplL_prf (p1, p2) => [p1, p2]
  | PImplR_prf p => [p]

  | PAnd1L_prf (f,p) => [p]
  | PAnd2L_prf (f,p) => [p]
  | PAndR_prf (p1,p2) => [p1, p2]

  | POr1R_prf (f,p)   => [p]
  | POr2R_prf (f,p)   => [p]
  | POrL_prf  (p1,p2) => [p1, p2]

  | PNegR_prf  p    => [p]
  | PNegL_prf (f,p) => [p]

  | PForaL_prf (A,va,x,p) => [p]
  | PExisR_prf (A,va,x,p) => [p]
  | PForaR_prf (A,y,x,ty,p) => [p]
  | PExisL_prf (A,y,x,ty,p) => [p]
  (** Axioms **)
  |  PComprAx_prf bphi => []
  | PEpsIndAx_prf K        => []
  | PPowSetAx_prf A        => []

  (** Definitions **)
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PEqDef_prf    (s,t) => []
  **)
  | PIffDef_prf   (A,B) => []
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PSetDef_prf   (B,x) => []
  | PSubDef_prf (A,B,x) => []
  | PPowDef_prf   (v,K) => []
  **)
  | PKernelDef_prf _ => []
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PUnivClassDef_prf _ => []
  **)
  | PLeftInSoundAx_prf _ => []
  | PRightInSoundAx_prf _ => []
  | PHeredityAx_prf _ => []
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PTransDef_prf _ => []
  **)
  | PSizeLimAx_prf _ => []
  | PCardLessOrderAx_prf _ => []
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PHereditaryDef_prf _ => []
  | PPowerfulDef_prf _ => []
  | PPairfulDef_prf _ => []
  **)
  | PPairSetAx_prf _ => []
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PTightDef_prf _ => []
  **)
  | POmegaSetAx_prf => []
  | PIfTrueAx_prf _ => []
  | PIfFalseAx_prf _ => []
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PUniverseDef_prf _ => []
  | PSemiSingletonDef_prf _ => []
  | PSemiSingletonSubclassDef_prf _ => []
  | PNatModelDef_prf _ => []
  **)
  | PVUniverseAx_prf => []
  | PTarskiAx_prf => []
  | PUnionSetAx_prf => []
  | PEpsChoiceAx_prf _ => []
  | PSigmaAx_prf _ => []
  | PSigmaClassAx_prf _ => []
  | PZetaAx_prf _ => []
  | PZetaClassAx_prf _ => []
  | PBinderDef_prf _ => []
 );

  (* [WHY] D7 (operator 2026-12-03): T is the r.e., incomplete theory and F = Th(M) its complete,
     non-r.e. extension. The axioms, definitions and logical rules belong to T; only Omnis and
     Credo, and the general definitions that are unchecked assumptions (5.01, 5.02, ...), are
     specific to F. A derivation of (F, G |- phi) that uses none of them is a derivation from the
     axioms of T, and InT records it as (T, G |- phi). *)
  fun is_T_derivation (pp as Prf_id p : Prf) : bool =
    (case p of
       POmnis_prf _ => false
     | PCredo_prf _ => false
     | PKernelDef_prf (nm, _) =>
         KernelDefinitions.is_registered nm andalso
         (case KernelDefinitions.def_unchecked_assumption (KernelDefinitions.lookup_cert nm) of
            NONE => true
          | SOME _ => false)
     (* [WHY] no catch-all: every rule is listed, so a new rule must be classified here.  The
        logical and structural rules, the axioms and the checked definitions belong to T (D7). *)
     | PWeakening_prf _ => true
     | PWeak_prf _ => true
     | PInCtx_prf _ => true
     | PA0_prf _ => true
     | PA1_prf _ => true
     | PA2_prf _ => true
     | PA3_prf _ => true
     | PA4_prf _ => true
     | PA5_prf _ => true
     | PA6_prf _ => true
     | PA7_prf _ => true
     | PA8_prf _ => true
     | PA9_prf _ => true
     | PA10_prf _ => true
     | PA11_prf _ => true
     | PA12_prf _ => true
     | PA13_prf _ => true
     | PInT_prf _ => true
     | PMP_prf _ => true
     | PIdent_prf _ => true
     | PCut_prf _ => true
     | PAnd1L_prf _ => true
     | PAnd2L_prf _ => true
     | PAndR_prf _ => true
     | POr1R_prf _ => true
     | POr2R_prf _ => true
     | POrL_prf _ => true
     | PImplL_prf _ => true
     | PImplR_prf _ => true
     | PNegL_prf _ => true
     | PNegR_prf _ => true
     | PForaL_prf _ => true
     | PExisR_prf _ => true
     | PForaR_prf _ => true
     | PExisL_prf _ => true
     | PComprAx_prf _ => true
     | PEpsIndAx_prf _ => true
     | PPowSetAx_prf _ => true
     | PIffDef_prf _ => true
     | PLeftInSoundAx_prf _ => true
     | PRightInSoundAx_prf _ => true
     | PHeredityAx_prf _ => true
     | PSizeLimAx_prf _ => true
     | PCardLessOrderAx_prf _ => true
     | PPairSetAx_prf _ => true
     | PIfTrueAx_prf _ => true
     | PIfFalseAx_prf _ => true
     | PSigmaAx_prf _ => true
     | PSigmaClassAx_prf _ => true
     | PZetaAx_prf _ => true
     | PZetaClassAx_prf _ => true
     | PBinderDef_prf _ => true
     | PEpsChoiceAx_prf _ => true
     | POmegaSetAx_prf => true
     | PVUniverseAx_prf => true
     | PTarskiAx_prf => true
     | PUnionSetAx_prf => true
    )
    andalso List.all is_T_derivation (prev_proofs pp);

  (* [WHY] Goal 1 (#8114, docs/extensions.txt).  No catch-all: a new rule must be classified
     here.  Core: the logical and structural rules and the axioms of MK with global choice and
     Tarski's axiom; UnionSetAx and VUniverseAx, which are proved from them in the library (3.100,
     3.69).  CardLessOrderAx is a theorem of the core on paper but not yet derived, so it is
     reported as an extension until it is (docs/PLAN_6_UNION_AND_CARD_ORDER.md).  Definitions (KernelDef with a checked
     definition, IffDef, BinderDef) are kind D and count as core; an unchecked general
     definition is an unchecked postulate and is reported by name.  The strings are the item
     headings of docs/extensions.txt. *)
  fun rule_extension (Prf_id p : Prf) : string option =
    case p of
       POmnis_prf _ => SOME "Reflection rules Omnis and Credo"
     | PCredo_prf _ => SOME "Reflection rules Omnis and Credo"
     | PInT_prf _ => SOME "Theories as part of the language, and Holds"
     | PIfTrueAx_prf _ => SOME "Conditionals"
     | PIfFalseAx_prf _ => SOME "Conditionals"
     | PSigmaAx_prf _ => SOME "Four let and substitution constructs"
     | PSigmaClassAx_prf _ => SOME "Four let and substitution constructs"
     | PZetaAx_prf _ => SOME "Four let and substitution constructs"
     | PZetaClassAx_prf _ => SOME "Four let and substitution constructs"
     | PKernelDef_prf (nm, _) =>
         if not (KernelDefinitions.is_registered nm) then SOME ("Unregistered definition " ^ nm) else
         (case KernelDefinitions.def_unchecked_assumption (KernelDefinitions.lookup_cert nm) of
            NONE => NONE
          | SOME a => SOME ("Unchecked postulate " ^ a))
     | PWeakening_prf _ => NONE
     | PWeak_prf _ => NONE
     | PInCtx_prf _ => NONE
     | PA0_prf _ => NONE
     | PA1_prf _ => NONE
     | PA2_prf _ => NONE
     | PA3_prf _ => NONE
     | PA4_prf _ => NONE
     | PA5_prf _ => NONE
     | PA6_prf _ => NONE
     | PA7_prf _ => NONE
     | PA8_prf _ => NONE
     | PA9_prf _ => NONE
     | PA10_prf _ => NONE
     | PA11_prf _ => NONE
     | PA12_prf _ => NONE
     | PA13_prf _ => NONE
     | PMP_prf _ => NONE
     | PIdent_prf _ => NONE
     | PCut_prf _ => NONE
     | PAnd1L_prf _ => NONE
     | PAnd2L_prf _ => NONE
     | PAndR_prf _ => NONE
     | POr1R_prf _ => NONE
     | POr2R_prf _ => NONE
     | POrL_prf _ => NONE
     | PImplL_prf _ => NONE
     | PImplR_prf _ => NONE
     | PNegL_prf _ => NONE
     | PNegR_prf _ => NONE
     | PForaL_prf _ => NONE
     | PExisR_prf _ => NONE
     | PForaR_prf _ => NONE
     | PExisL_prf _ => NONE
     | PComprAx_prf _ => NONE
     | PEpsIndAx_prf _ => NONE
     | PPowSetAx_prf _ => NONE
     | PLeftInSoundAx_prf _ => NONE
     | PRightInSoundAx_prf _ => NONE
     | PHeredityAx_prf _ => NONE
     | PSizeLimAx_prf _ => NONE
     | PPairSetAx_prf _ => NONE
     | PEpsChoiceAx_prf _ => NONE
     | PCardLessOrderAx_prf _ => SOME "Cardinal order axiom"
     | PIffDef_prf _ => NONE
     | PBinderDef_prf _ => NONE
     | POmegaSetAx_prf => NONE
     | PVUniverseAx_prf => NONE
     | PTarskiAx_prf => NONE
     | PUnionSetAx_prf => NONE

  fun extensions_used (pp : Prf) : string list =
    let
      fun add (e, acc) = if List.exists (fn x => x = e) acc then acc else acc @ [e]
      fun go (q, acc) =
        List.foldl go (case rule_extension q of SOME e => add (e, acc) | NONE => acc) (prev_proofs q)
    in
      go (pp, [])
    end;

  fun InT_guard (p1 : Prf) : unit =
    if is_T_derivation p1 then ()
    else raise (excErr "InT: the derivation uses Omnis, Credo or an unchecked general definition, so it is not a derivation in T");

  fun InT ((s1, p1) : Thm) : Thm = (InT_guard p1; (InT_Stmt_Expression s1, InT_prf p1));


  (* [WHY] D11 option 2 (docs/PLAN_4_BINDERS.md): one rule for every binder definition of the
     registry.  The statement is computed and checked by KernelDefinitions.binder_formula (the
     body is object-level, the instance captures no variable); it is a defining axiom of F, and
     of T as well, since a definition is part of T (D7). *)
  fun BinderDef name x phi aux : Thm =
    (BinderDef_Stmt_Expression name x phi aux, BinderDef_prf name x phi aux);

  fun EpsChoiceAx (bphi as Fm_TyBound_id (TyBound_id (_, phi)) : Fm_TyBound_t) : Thm =
    if KernelDefinitions.is_object_level_fm0 phi then
      (EpsChoiceAx_Stmt_Expression bphi, EpsChoiceAx_prf bphi)
    else
      raise (excErr "EpsChoiceAx: requires object-level formula phi in Fm_0 (no TpHolds/EEval/FFI/IFV)");

  (** Derivation of the statement using only proof class. **)
  (* derivation *)
  fun derive (Prf_id p:Prf) : Stmt.Expression =
    case p of
      PWeakening_prf (A,p1) => Weakening_Stmt_Expression A (derive p1)
    | PWeak_prf      (l,p1) => Weak_Stmt_Expression      l (derive p1)
    | PInCtx_prf     (l,p1) => InCtx_Stmt_Expression     l (derive p1)
    | PA0_prf v => A0_Stmt_Expression v
    | PA1_prf (c,f1,f2) => A1_Stmt_Expression c f1 f2
    | PA2_prf (c,f1,f2,f3) => A2_Stmt_Expression c f1 f2 f3
    | PA3_prf (c,f1,f2) => A3_Stmt_Expression c f1 f2
    | PA4_prf (c,f1,f2) => A4_Stmt_Expression c f1 f2
    | PA5_prf (c,f1,f2) => A5_Stmt_Expression c f1 f2
    | PA6_prf (c,f1,f2) => A6_Stmt_Expression c f1 f2
    | PA7_prf (c,f1,f2) => A7_Stmt_Expression c f1 f2
    | PA8_prf (c,f1,f2,f3) => A8_Stmt_Expression c f1 f2 f3
    | PA9_prf (c,f1) => A9_Stmt_Expression c f1
    | PA10_prf (c,f1,f2) => A10_Stmt_Expression c f1 f2
    | PA11_prf (c,f1) => A11_Stmt_Expression c f1
    | PA12_prf (c,f1) => A12_Stmt_Expression c f1
    | PA13_prf c => A13_Stmt_Expression c
  (*
    | CA1_prf (c,f1,f2) => A1_Stmt_Expression c f1 f2 (* Ctx.Expression * Truth.Expression * Truth_Expression*)
    | CA2_prf (c,f1,f2,f3) => A2_Stmt_Expression c f1 f2 f3 (* Ctx.Expression * Truth.Expression * Truth.Expression * Truth_Expression*)
  *)
    | _ => case p of
      PCredo_prf     (p1) => Credo_Stmt_Expression (derive p1)
    | POmnis_prf     (p1) => Omnis_Stmt_Expression (derive p1)
    | PInT_prf       (p1) => (InT_guard p1; InT_Stmt_Expression (derive p1))
    (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf  (p1) => Omnis_Stmt_Expression (derive p1) *)
    (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf  (p1) => Omnis_Stmt_Expression (derive p1) *)

    | PMP_prf (p1,p2) => MP_Stmt_Expression (derive p1) (derive p2)
    | _ => case p of PIdent_prf (th,a) => Ident_Stmt_Expression th a
    | PCut_prf (p1, p2) => Cut_Stmt_Expression (derive p1) (derive p2)
    | PImplL_prf (p1, p2) => ImplL_Stmt_Expression (derive p1) (derive p2)
    | PImplR_prf p => ImplR_Stmt_Expression (derive p)

    | PAnd1L_prf (f,p) => And1L_Stmt_Expression f (derive p)
    | PAnd2L_prf (f,p) => And2L_Stmt_Expression f (derive p)
    | PAndR_prf (p1,p2) => AndR_Stmt_Expression (derive p1) (derive p2)

    | POr1R_prf (f,p)   => Or1R_Stmt_Expression f (derive p)
    | POr2R_prf (f,p)   => Or2R_Stmt_Expression f (derive p)
    | POrL_prf  (p1,p2) => OrL_Stmt_Expression  (derive p1) (derive p2)

    | _ => case p of PNegR_prf  p    => NegR_Stmt_Expression (derive p)
    | PNegL_prf (f,p) => NegL_Stmt_Expression f (derive p)

    | PForaL_prf (A,va,x,p) => (quant_inst_guard "ForaL" A va; ForaL_Stmt_Expression A va x (derive p))
    | PExisR_prf (A,va,x,p) => (quant_inst_guard "ExisR" A va; ExisR_Stmt_Expression A va x (derive p))
    | PForaR_prf (A,y,x,ty,p) => ForaR_Stmt_Expression A y x ty (derive p)
    | PExisL_prf (A,y,x,ty,p) => ExisL_Stmt_Expression A y x ty (derive p)
    (** Axioms **)
    | _ => case p of  PComprAx_prf (bphi as Fm_TyBound_id (TyBound_id (_, phi))) =>
        if KernelDefinitions.is_object_level_fm0 phi then
          ComprAx_Stmt_Expression bphi
        else
          raise (excErr "derive: PComprAx_prf requires object-level formula phi in Fm_0 (no TpHolds/EEval/FFI/IFV)")
    | _ => case p of PEpsIndAx_prf K        => EpsIndAx_Stmt_Expression K
    | _ => case p of PPowSetAx_prf A        => PowSetAx_Stmt_Expression A

    (** Definitions **)
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | _ => case p of PEqDef_prf   (x,y) => EqDef_Stmt_Expression x y
    **)
    | _ => case p of PIffDef_prf  (A,B) => IffDef_Stmt_Expression A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PSetDef_prf  (B,x) => SetDef_Stmt_Expression B x  (* forall B: ( (B set) <-> exists x: x in B) *)
    (* only if x is not free in B !!! *)
    | PSubDef_prf (A,B,x) => SubDef_Stmt_Expression A B x
    | PPowDef_prf (v,K) => PowDef_Stmt_Expression v K  (* Pow K = Class v (Sub v K) *)
    **)
    | PKernelDef_prf (nm, vars) => KernelDefinitions.lookup_stmt nm vars
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PUnivClassDef_prf x => KernelDefinitions.lookup_stmt "DefUniversalClass" [x]
    **)
    | PLeftInSoundAx_prf (X,Y,Z) => LeftInSoundAx_Stmt_Expression X Y Z
    | PRightInSoundAx_prf (X,Y,W) => RightInSoundAx_Stmt_Expression X Y W
    | PHeredityAx_prf (A,B) => HeredityAx_Stmt_Expression A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PTransDef_prf (A,B) => KernelDefinitions.lookup_stmt "DefTransitiveClass" [A, B]
    **)
    | PSizeLimAx_prf X => SizeLimAx_Stmt_Expression X
    | PCardLessOrderAx_prf (A,B) => CardLessOrderAx_Stmt_Expression A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PHereditaryDef_prf (A,B,X) => KernelDefinitions.lookup_stmt "DefHereditaryClass" [A, B, X]
    | PPowerfulDef_prf (U,B) => KernelDefinitions.lookup_stmt "DefPowerfulClass" [U, B]
    | PPairfulDef_prf (U,A,B) => KernelDefinitions.lookup_stmt "DefPairfulClass" [U, A, B]
    **)
    | PPairSetAx_prf (A,B) => PairSetAx_Stmt_Expression A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PTightDef_prf (U,B) => KernelDefinitions.lookup_stmt "DefTightClass" [U, B]
    **)
    | POmegaSetAx_prf => OmegaSetAx_Stmt_Expression ()
    | PIfTrueAx_prf (phi, A, B) => IfTrueAx_Stmt_Expression phi A B
    | PIfFalseAx_prf (phi, A, B) => IfFalseAx_Stmt_Expression phi A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PUniverseDef_prf U => KernelDefinitions.lookup_stmt "DefGrothendieckUniverse" [U]
    | PSemiSingletonDef_prf (s,x,y) => KernelDefinitions.lookup_stmt "DefSemiSingleton" [s,x,y]
    | PSemiSingletonSubclassDef_prf (s,A) => KernelDefinitions.lookup_stmt "DefSemiSingletonSubclass" [s,A]
    | PNatModelDef_prf (M,n) => KernelDefinitions.lookup_stmt "DefNaturalNumberModels" [M,n]
    **)
    | PVUniverseAx_prf => VUniverseAx_Stmt_Expression ()
    | PTarskiAx_prf => TarskiAx_Stmt_Expression ()
    | PUnionSetAx_prf => UnionSetAx_Stmt_Expression ()
    | PEpsChoiceAx_prf bphi => #1 (EpsChoiceAx bphi)
    | PSigmaAx_prf (phi, t, x) => SigmaAx_Stmt_Expression phi t x
    | PSigmaClassAx_prf (a, t, x) => SigmaClassAx_Stmt_Expression a t x
    | PZetaAx_prf (phi, t, x) => ZetaAx_Stmt_Expression phi t x
    | PZetaClassAx_prf (a, t, x, z) => ZetaClassAx_Stmt_Expression a t x z
    | PBinderDef_prf (n, x, phi, aux) => #1 (BinderDef n x phi aux)
  ;


  (** NEW DEFINITION OF "check": **)
  fun check (p:Prf) : Thm = (derive p, p);

  (** OLD DEFINITION OF "check": **)
  fun slow_check (Prf_id p:Prf) : Thm =
    case p of
      PWeakening_prf (A,p1) => Weakening A (check p1)
    | PWeak_prf      (l,p1) => Weak      l (check p1)
    | PInCtx_prf     (l,p1) => InCtx     l (check p1)
    | PA0_prf v => A0 v

    | POmnis_prf p1 => Omnis (check p1)
    | PInT_prf p1 => InT (check p1)
    (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf p1 => Omnis (check p1) *)
    (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf p1 => Omnis (check p1) *)
    | PCredo_prf p1 => Credo (check p1)

    | PA1_prf (c,f1,f2) => A1 c f1 f2
    | PA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3
    | PA3_prf (c,f1,f2) => A3 c f1 f2
    | PA4_prf (c,f1,f2) => A4 c f1 f2
    | PA5_prf (c,f1,f2) => A5 c f1 f2
    | PA6_prf (c,f1,f2) => A6 c f1 f2
    | PA7_prf (c,f1,f2) => A7 c f1 f2
    | PA8_prf (c,f1,f2,f3) => A8 c f1 f2 f3
    | PA9_prf (c,f1) => A9 c f1
    | PA10_prf (c,f1,f2) => A10 c f1 f2
    | PA11_prf (c,f1) => A11 c f1
    | PA12_prf (c,f1) => A12 c f1
    | PA13_prf c => A13 c
  (*
    | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctx.Expression * Truth.Expression * Truth_Expression*)
    | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctx.Expression * Truth.Expression * Truth.Expression * Truth_Expression*)
  *)
    | PMP_prf (p1,p2) => MP (check p1) (check p2)
    | PIdent_prf (th,a) => Ident th a
    | PCut_prf (p1, p2) => Cut (check p1) (check p2)
    | PImplL_prf (p1, p2) => ImplL (check p1) (check p2)
    | PImplR_prf p => ImplR (check p)

    | PAnd1L_prf (f,p) => And1L f (check p)
    | PAnd2L_prf (f,p) => And2L f (check p)
    | PAndR_prf (p1,p2) => AndR (check p1) (check p2)

    | POr1R_prf (f,p)   => Or1R f (check p)
    | POr2R_prf (f,p)   => Or2R f (check p)
    | POrL_prf  (p1,p2) => OrL  (check p1) (check p2)

    | PNegR_prf  p    => NegR (check p)
    | PNegL_prf (f,p) => NegL f (check p)

    | PForaL_prf (A,va,x,p) => ForaL A va x (check p)
    | PExisR_prf (A,va,x,p) => ExisR A va x (check p)
    | PForaR_prf (A,y,x,ty,p) => ForaR A y x ty (check p)
    | PExisL_prf (A,y,x,ty,p) => ExisL A y x ty (check p)
    (** Axioms **)
    |  PComprAx_prf (bphi as Fm_TyBound_id (TyBound_id (_, phi))) =>
        if KernelDefinitions.is_object_level_fm0 phi then
          ComprAx bphi
        else
          raise (excErr "slow_check: PComprAx_prf requires object-level formula phi in Fm_0 (no TpHolds/EEval/FFI/IFV)")
    | PEpsIndAx_prf K        => EpsIndAx K
    | PPowSetAx_prf A        => PowSetAx A

    (** Definitions **)
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PEqDef_prf   (x,y) => EqDef x y
    **)
    | PIffDef_prf  (A,B) => IffDef A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PSetDef_prf   (B,x) => SetDef   B x  (* forall B: ( (B set) <-> exists x: x in B) *)
    | PSubDef_prf (A,B,x) => SubDef A B x
    | PPowDef_prf (v,K) => PowDef v K  (* Pow K = Class v (Sub v K) *)
    **)
    | PKernelDef_prf (nm, vars) => KernelDefByName nm vars
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PUnivClassDef_prf x => UnivClassDef x
    **)
    | PLeftInSoundAx_prf (X,Y,Z) => LeftInSoundAx X Y Z
    | PRightInSoundAx_prf (X,Y,W) => RightInSoundAx X Y W
    | PHeredityAx_prf (A,B) => HeredityAx A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PTransDef_prf (A,B) => TransDef A B
    **)
    | PSizeLimAx_prf X => SizeLimAx X
    | PCardLessOrderAx_prf (A,B) => CardLessOrderAx A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PHereditaryDef_prf (A,B,X) => HereditaryDef A B X
    | PPowerfulDef_prf (U,B) => PowerfulDef U B
    | PPairfulDef_prf (U,A,B) => PairfulDef U A B
    **)
    | PPairSetAx_prf (A,B) => PairSetAx A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PTightDef_prf (U,B) => TightDef U B
    **)
    | POmegaSetAx_prf => OmegaSetAx ()
    | PIfTrueAx_prf (phi, A, B) => IfTrueAx phi A B
    | PIfFalseAx_prf (phi, A, B) => IfFalseAx phi A B
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PUniverseDef_prf U => UniverseDef U
    | PSemiSingletonDef_prf (s,x,y) => SemiSingletonDef s x y
    | PSemiSingletonSubclassDef_prf (s,A) => SemiSingletonSubclassDef s A
    | PNatModelDef_prf (M,n) => NatModelDef M n
    **)
    | PVUniverseAx_prf => VUniverseAx ()
    | PTarskiAx_prf => TarskiAx ()
    | PUnionSetAx_prf => UnionSetAx ()
    | PEpsChoiceAx_prf bphi => EpsChoiceAx bphi
    | PSigmaAx_prf (phi, t, x) => SigmaAx phi t x
    | PSigmaClassAx_prf (a, t, x) => SigmaClassAx a t x
    | PZetaAx_prf (phi, t, x) => ZetaAx phi t x
    | PZetaClassAx_prf (a, t, x, z) => ZetaClassAx a t x z
    | PBinderDef_prf (n, x, phi, aux) => BinderDef n x phi aux
  ;


(* old
fun Thm_toPrf (thm:Thm) : Prf =
  case thm of
    (*CERROR s => raise (excErr ("Thm.prf: "^s))*)
  (st,pr) => pr
;
*)

(*val li : Prf ref;*)

  fun linearize (n:int) (p:Prf) : (int*Prf) list = (
    (n,p)::(List.concat (map (linearize (n+1)) (prev_proofs p)))
  );

  fun prf_show' (t:Thm) = (
   (*
   Thm_show t;
   map (prf_show' o check) (prev_proofs (Thm.prf t));
   *)
   ()
  );

  fun print_line_of_proof (n:int) (p:Prf) : unit = (
    print (concat (List.tabulate (n, fn _ => "|")));
    (*print "*";*)
    (Thm_show o check) p;
    ()
  );

  fun prf_show (th:Thm) = (
   (*li := [];*)
   (*prf_show' t*)
   let
     val li = (linearize 0 (prf th));
   in
     List.app (fn (n,p) => print_line_of_proof n p) (List.rev li)
   end;
   ()
  );

  (** Everything connected with various printings of Theorems & Proofs **)

  fun head_ln ([] : (int * Thm * int) list) : int = 0
    | head_ln ((_, _, n) :: _) = n

  fun calcPlusT (acc:int) (p:Prf) (ln:int)
  (ForaL_f: (Truth.Expression expression) -> Large.Obj.Expression -> Variable -> Thm -> Thm) A (va:Large.Obj.Expression) x =
    let
      val (oldthm, h) = (checkPlus acc (p) ln)
      val oldln = head_ln h
      val newthm = (ForaL_f A va x oldthm)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
  and calcPlusV (acc:int) (p:Prf) (ln:int)
  (ForaR_f: (Truth.Expression expression) -> Variable -> Variable -> Huge_Col_Expre sion-> Thm -> Thm) A (y: Variable) x ty =
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val oldln = head_ln h
      val newthm = (ForaR_f A y x ty oldthm)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
  and checkPlus (acc:int) (Prf_id p:Prf) (ln:int): Thm * ((int * Thm * int) list) =
  case p of
    PA0_prf v => (A0 v, [])
  | PA1_prf (c,f1,f2) => (A1 c f1 f2, [])
  | PA2_prf (c,f1,f2,f3) => (A2 c f1 f2 f3, [])
  | PA3_prf (c,f1,f2) => (A3 c f1 f2, [])
  | PA4_prf (c,f1,f2) => (A4 c f1 f2, [])
  | PA5_prf (c,f1,f2) => (A5 c f1 f2, [])
  | PA6_prf (c,f1,f2) => (A6 c f1 f2, [])
  | PA7_prf (c,f1,f2) => (A7 c f1 f2, [])
  | PA8_prf (c,f1,f2,f3) => (A8 c f1 f2 f3, [])
  | PA9_prf (c,f1) => (A9 c f1, [])
  | PA10_prf (c,f1,f2) => (A10 c f1 f2, [])
  | PA11_prf (c,f1) => (A11 c f1, [])
  | PA12_prf (c,f1) => (A12 c f1, [])
  | PA13_prf c => (A13 c, [])
(*  | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctx.Expression * Truth.Expression * Truth_Expression*)
  | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctx.Expression * Truth.Expression * Truth.Expression * Truth_Expression*)
  | PMP_prf (t1,t2) => MP (checkPlus (acc+1) t1) (checkPlus (acc+1) t2)(*Thm * Thm*)
*)
  | PIdent_prf (th,a) => (Ident th a, [])
(*
  | PCut_prf (p1, p2) => Cut (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
  | PImplL_prf (p1, p2) => ImplL (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
*)
  | PImplR_prf p => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val oldln = head_ln h
      val newthm = ImplR oldthm
    in
      (newthm, (acc,oldthm, oldln+ln+1)::h) 
    end)
  | PAnd1L_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val oldln = head_ln h
      val newthm = And1L f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | PAnd2L_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val oldln = head_ln h
      val newthm = And2L f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | PAndR_prf (p1,p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = AndR th1 th2
      val oldln1 = head_ln h1
      val oldln2 = head_ln h2
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)

  | POr1R_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val oldln = head_ln h
      val newthm = Or1R f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | POr2R_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val oldln = head_ln h
      val newthm = Or2R f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | POrL_prf (p1,p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = OrL th1 th2
      val oldln1 = head_ln h1
      val oldln2 = head_ln h2
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)

  | PNegR_prf p => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val oldln = head_ln h
      val newthm = NegR oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)
  | PNegL_prf (f,p) => (
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val oldln = head_ln h
      val newthm = NegL f oldthm
    in
      (newthm, (acc,newthm, oldln+ln+1)::h) 
    end)

  | PForaL_prf (A,va,x,p) => (calcPlusT acc p ln ForaL A va x)
  | PExisR_prf (A,va,x,p) => (calcPlusT acc p ln ExisR A va x)
  | PForaR_prf (A,y,x,ty,p) => (calcPlusV acc p ln ForaR A y x ty)
  | PExisL_prf (A,y,x,ty,p) => (calcPlusV acc p ln ExisL A y x ty)
  | PWeakening_prf (A, p1) => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val oldln = head_ln h
      val newthm = Weakening A oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | PWeak_prf (l, p1) => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val oldln = head_ln h
      val newthm = Weak l oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | PInCtx_prf (l, p1) => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val oldln = head_ln h
      val newthm = InCtx l oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | POmnis_prf p1 => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val oldln = head_ln h
      val newthm = Omnis oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | PInT_prf p1 => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val oldln = head_ln h
      val newthm = InT oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf p1 => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val oldln = head_ln h
      val newthm = Omnis oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end) *)
  (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf p1 => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val oldln = head_ln h
      val newthm = Omnis oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end) *)
  | PCredo_prf p1 => (
    let
      val (oldthm, h) = checkPlus acc p1 ln
      val oldln = head_ln h
      val newthm = Credo oldthm
    in
      (newthm, (acc, newthm, oldln+ln+1)::h)
    end)
  | PMP_prf (p1, p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = MP th1 th2
      val oldln1 = head_ln h1
      val oldln2 = head_ln h2
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)
  | PCut_prf (p1, p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = Cut th1 th2
      val oldln1 = head_ln h1
      val oldln2 = head_ln h2
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)
  | PImplL_prf (p1, p2) => (
    let
      val (th1, h1) = checkPlus acc p1 ln
      val (th2, h2) = checkPlus acc p2 ln
      val newthm = ImplL th1 th2
      val oldln1 = head_ln h1
      val oldln2 = head_ln h2
      val maxln = if oldln1 > oldln2 then oldln1 else oldln2
    in
      (newthm, (acc, newthm, maxln+ln+1)::(h1 @ h2))
    end)
  | PComprAx_prf (bphi as Fm_TyBound_id (TyBound_id (_, phi))) =>
      if KernelDefinitions.is_object_level_fm0 phi then
        (ComprAx bphi, [])
      else
        raise (excErr "checkPlus: PComprAx_prf requires object-level formula phi in Fm_0 (no TpHolds/EEval/FFI/IFV)")
  | PEpsIndAx_prf K => (EpsIndAx K, [])
  | PPowSetAx_prf A => (PowSetAx A, [])
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PEqDef_prf (x, y) => (EqDef x y, [])
  **)
  | PIffDef_prf (A, B) => (IffDef A B, [])
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PSetDef_prf (B, x) => (SetDef B x, [])
  | PSubDef_prf (A, B, x) => (SubDef A B x, [])
  | PPowDef_prf (v, K) => (PowDef v K, [])
  **)
  | PKernelDef_prf (nm, vars) => (KernelDefByName nm vars, [])
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PUnivClassDef_prf x => (UnivClassDef x, [])
  **)
  | PLeftInSoundAx_prf (X, Y, Z) => (LeftInSoundAx X Y Z, [])
  | PRightInSoundAx_prf (X, Y, W) => (RightInSoundAx X Y W, [])
  | PHeredityAx_prf (A, B) => (HeredityAx A B, [])
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PTransDef_prf (A, B) => (TransDef A B, [])
  **)
  | PSizeLimAx_prf X => (SizeLimAx X, [])
  | PCardLessOrderAx_prf (A, B) => (CardLessOrderAx A B, [])
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PHereditaryDef_prf (A, B, X) => (HereditaryDef A B X, [])
  | PPowerfulDef_prf (U, B) => (PowerfulDef U B, [])
  | PPairfulDef_prf (U, A, B) => (PairfulDef U A B, [])
  **)
  | PPairSetAx_prf (A, B) => (PairSetAx A B, [])
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PTightDef_prf (U, B) => (TightDef U B, [])
  **)
  | POmegaSetAx_prf => (OmegaSetAx (), [])
  | PIfTrueAx_prf (phi, A, B) => (IfTrueAx phi A B, [])
  | PIfFalseAx_prf (phi, A, B) => (IfFalseAx phi A B, [])
  (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
  | PUniverseDef_prf U => (UniverseDef U, [])
  | PSemiSingletonDef_prf (s, x, y) => (SemiSingletonDef s x y, [])
  | PSemiSingletonSubclassDef_prf (s, A) => (SemiSingletonSubclassDef s A, [])
  | PNatModelDef_prf (M, n) => (NatModelDef M n, [])
  **)
  | PVUniverseAx_prf => (VUniverseAx (), [])
  | PTarskiAx_prf => (TarskiAx (), [])
  | PUnionSetAx_prf => (UnionSetAx (), [])
  | PEpsChoiceAx_prf bphi => (EpsChoiceAx bphi, [])
  | PSigmaAx_prf (phi, t, x) => (SigmaAx phi t x, [])
  | PSigmaClassAx_prf (a, t, x) => (SigmaClassAx a t x, [])
  | PZetaAx_prf (phi, t, x) => (ZetaAx phi t x, [])
  | PZetaClassAx_prf (a, t, x, z) => (ZetaClassAx a t x z, [])
  | PBinderDef_prf (n, x, phi, aux) => (BinderDef n x phi aux, [])
;

  (* Ticket 7511: Modular 3-Pass Proof Checking Pipeline & Fast Subgoal Solver *)
  fun syntacticVerifyPass (Prf_id p : Prf) : bool =
    case p of
        PA0_prf _ => true
      | PA1_prf _ => true
      | PA2_prf _ => true
      | PA3_prf _ => true
      | PA4_prf _ => true
      | PA5_prf _ => true
      | PA6_prf _ => true
      | PA7_prf _ => true
      | PA8_prf _ => true
      | PA9_prf _ => true
      | PA10_prf _ => true
      | PA11_prf _ => true
      | PA12_prf _ => true
      | PA13_prf _ => true
      | PIdent_prf _ => true
      | PImplR_prf p1 => syntacticVerifyPass p1
      | PAnd1L_prf (_, p1) => syntacticVerifyPass p1
      | PAnd2L_prf (_, p1) => syntacticVerifyPass p1
      | PAndR_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | POr1R_prf (_, p1) => syntacticVerifyPass p1
      | POr2R_prf (_, p1) => syntacticVerifyPass p1
      | POrL_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | PNegR_prf p1 => syntacticVerifyPass p1
      | PNegL_prf (_, p1) => syntacticVerifyPass p1
      | PForaL_prf (_, _, _, p1) => syntacticVerifyPass p1
      | PExisR_prf (_, _, _, p1) => syntacticVerifyPass p1
      | PForaR_prf (_, _, _, _, p1) => syntacticVerifyPass p1
      | PExisL_prf (_, _, _, _, p1) => syntacticVerifyPass p1
      | PWeakening_prf (_, p1) => syntacticVerifyPass p1
      | PWeak_prf (_, p1) => syntacticVerifyPass p1
      | PInCtx_prf (_, p1) => syntacticVerifyPass p1
      | POmnis_prf p1 => syntacticVerifyPass p1
      | PInT_prf p1 => syntacticVerifyPass p1
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf p1 => syntacticVerifyPass p1 *)
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf p1 => syntacticVerifyPass p1 *)
      | PCredo_prf p1 => syntacticVerifyPass p1
      | PMP_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | PCut_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | PImplL_prf (p1, p2) => syntacticVerifyPass p1 andalso syntacticVerifyPass p2
      | PComprAx_prf (Fm_TyBound_id (TyBound_id (_, phi))) =>
          if KernelDefinitions.is_object_level_fm0 phi then true
          else raise (excErr "syntacticVerifyPass: PComprAx_prf requires object-level formula phi in Fm_0 (no TpHolds/EEval/FFI/IFV)")
      | PEpsIndAx_prf _ => true
      | PPowSetAx_prf _ => true
      (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
      | PEqDef_prf _ => true
      **)
      | PIffDef_prf _ => true
      (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
      | PSetDef_prf _ => true
      | PSubDef_prf _ => true
      | PPowDef_prf _ => true
      **)
      | PKernelDef_prf (nm, _) =>
          if KernelDefinitions.is_registered nm then true
          else raise (excErr ("syntacticVerifyPass: unregistered kernel definition " ^ nm))
      (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
      | PUnivClassDef_prf _ => true
      **)
      | PLeftInSoundAx_prf _ => true
      | PRightInSoundAx_prf _ => true
      | PHeredityAx_prf _ => true
      (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
      | PTransDef_prf _ => true
      **)
      | PSizeLimAx_prf _ => true
      | PCardLessOrderAx_prf _ => true
      (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
      | PHereditaryDef_prf _ => true
      | PPowerfulDef_prf _ => true
      | PPairfulDef_prf _ => true
      **)
      | PPairSetAx_prf _ => true
      (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
      | PTightDef_prf _ => true
      **)
      | POmegaSetAx_prf => true
      | PIfTrueAx_prf (phi, A, B) =>
          KernelDefinitions.is_object_level_fm0 phi andalso KernelDefinitions.is_object_level_class0 A
          andalso KernelDefinitions.is_object_level_class0 B
      | PIfFalseAx_prf (phi, A, B) =>
          KernelDefinitions.is_object_level_fm0 phi andalso KernelDefinitions.is_object_level_class0 A
          andalso KernelDefinitions.is_object_level_class0 B
      (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
      | PUniverseDef_prf _ => true
      | PSemiSingletonDef_prf _ => true
      | PSemiSingletonSubclassDef_prf _ => true
      | PNatModelDef_prf _ => true
      **)
      | PVUniverseAx_prf => true
      | PTarskiAx_prf => true
      | PUnionSetAx_prf => true
      | PEpsChoiceAx_prf (Fm_TyBound_id (TyBound_id (_, phi))) => KernelDefinitions.is_object_level_fm0 phi
      | PSigmaAx_prf (phi, t, _) =>
          KernelDefinitions.is_object_level_fm0 phi andalso KernelDefinitions.is_object_level_class0 t
      | PSigmaClassAx_prf (a, t, _) =>
          KernelDefinitions.is_object_level_class0 a andalso KernelDefinitions.is_object_level_class0 t
      | PZetaAx_prf (phi, t, _) =>
          KernelDefinitions.is_object_level_fm0 phi andalso KernelDefinitions.is_object_level_class0 t
      | PZetaClassAx_prf (a, t, _, _) =>
          KernelDefinitions.is_object_level_class0 a andalso KernelDefinitions.is_object_level_class0 t
      | PBinderDef_prf (n, _, phi, _) => KernelDefinitions.is_binder_definition n andalso KernelDefinitions.is_object_level_fm0 phi
;

  fun typingVerifyPass (Prf_id p : Prf) : bool =
    case p of
        PForaR_prf (_, y, x, ty, p1) =>
          let val _ = TyVariable_id (x, ty)
              val _ = TyVariable_id (y, ty)
          in typingVerifyPass p1 end
      | PExisL_prf (_, y, x, ty, p1) =>
          let val _ = TyVariable_id (x, ty)
              val _ = TyVariable_id (y, ty)
          in typingVerifyPass p1 end
      | PForaL_prf (_, _, _, p1) => typingVerifyPass p1
      | PExisR_prf (_, _, _, p1) => typingVerifyPass p1
      | PImplR_prf p1 => typingVerifyPass p1
      | PAnd1L_prf (_, p1) => typingVerifyPass p1
      | PAnd2L_prf (_, p1) => typingVerifyPass p1
      | PAndR_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | POr1R_prf (_, p1) => typingVerifyPass p1
      | POr2R_prf (_, p1) => typingVerifyPass p1
      | POrL_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | PNegR_prf p1 => typingVerifyPass p1
      | PNegL_prf (_, p1) => typingVerifyPass p1
      | PWeakening_prf (_, p1) => typingVerifyPass p1
      | PWeak_prf (_, p1) => typingVerifyPass p1
      | PInCtx_prf (_, p1) => typingVerifyPass p1
      | POmnis_prf p1 => typingVerifyPass p1
      | PInT_prf p1 => typingVerifyPass p1
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf p1 => typingVerifyPass p1 *)
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf p1 => typingVerifyPass p1 *)
      | PCredo_prf p1 => typingVerifyPass p1
      | PMP_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | PCut_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | PImplL_prf (p1, p2) => typingVerifyPass p1 andalso typingVerifyPass p2
      | _ => true;

  fun axiomDischargePass (acc: int) (p: Prf) (ln: int) : Thm * ((int * Thm * int) list) =
    checkPlus acc p ln;

  (* [WHY] #8082: checkPipeline verifies syntacticVerifyPass, typingVerifyPass, and
     bottom-up rule derivation (derive) in O(N) time without building the O(N^2)
     intermediate (int * Thm * int) list trace of checkPlus (which caused 25,000-node
     congruence proofs in eq_subst.ML to allocate 300M+ list cells). *)
  fun checkPipeline (p: Prf) : Thm * ((int * Thm * int) list) =
    if syntacticVerifyPass p andalso typingVerifyPass p then
      (check p, [])
    else
      raise (excErr "checkPipeline: verification pass failed");

  fun solveTrivialSubgoal (th: Theory.Expression) (ctx: Truth.Expression list) (goal: Truth.Expression) : Thm option =
    if Truth_Expression_in goal ctx then
      SOME (Weak (EInject (Ctx_t2Expre_tmp (XCtx ctx))) (Ident th goal))
    else
      NONE;

  fun add_unique_str (s: string) (acc: string list) : string list =
    if List.exists (fn x => x = s) acc then acc else acc @ [s];

  fun merge_unique_strs (l1: string list) (l2: string list) : string list =
    List.foldl (fn (s, acc) => add_unique_str s acc) l1 l2;

  fun axioms_used (Prf_id p : Prf) : string list =
    case p of
        PA0_prf _ => ["AxmDiscourseNonEmpty"]
      | PA1_prf _ => ["AxmPropWeakening"]
      | PA2_prf _ => ["AxmPropFrege"]
      | PA3_prf _ => ["AxmPropConjLeft"]
      | PA4_prf _ => ["AxmPropConjRight"]
      | PA5_prf _ => ["AxmPropConjIntro"]
      | PA6_prf _ => ["AxmPropDisjLeft"]
      | PA7_prf _ => ["AxmPropDisjRight"]
      | PA8_prf _ => ["AxmPropDisjElim"]
      | PA9_prf _ => ["AxmPropNegElim"]
      | PA10_prf _ => ["AxmPropNegIntro"]
      | PA11_prf _ => ["AxmPropExFalso"]
      | PA12_prf _ => ["AxmPropExcludedMiddle"]
      | PA13_prf _ => ["AxmPropVerum"]
      | PComprAx_prf _ => ["RulClassComprehension"]
      | PEpsIndAx_prf _ => ["AxmRegularity"]
      | PPowSetAx_prf _ => ["AxmExponent"]
      | PLeftInSoundAx_prf _ => ["AxmLeftInSound"]
      | PRightInSoundAx_prf _ => ["AxmRightInSound"]
      | PHeredityAx_prf _ => ["AxmHeredity"]
      | PSizeLimAx_prf _ => ["AxmSizeLimitation"]
      | PCardLessOrderAx_prf _ => ["CardLessOrderAx"]
      | PPairSetAx_prf _ => ["PairSetAx"]
      | POmegaSetAx_prf => ["AxmOmegaIsSet"]
      | PIfTrueAx_prf _ => ["AxmIfTrue"]
      | PIfFalseAx_prf _ => ["AxmIfFalse"]
      | PVUniverseAx_prf => ["AxmUniversalClassIsUniverseBackup"]
      | PTarskiAx_prf => ["AxmTarskiUniverses"]
      | PUnionSetAx_prf => ["AxmUnion"]
      | PEpsChoiceAx_prf _ => ["RulGlobalChoice"]
      | PSigmaAx_prf _ => ["AxmSigma"]
      | PSigmaClassAx_prf _ => ["AxmSigmaClass"]
      | PZetaAx_prf _ => ["AxmZeta"]
      | PZetaClassAx_prf _ => ["AxmZetaClass"]
      | PBinderDef_prf _ => []
      | PImplR_prf p1 => axioms_used p1
      | PAnd1L_prf (_, p1) => axioms_used p1
      | PAnd2L_prf (_, p1) => axioms_used p1
      | PAndR_prf (p1, p2) => merge_unique_strs (axioms_used p1) (axioms_used p2)
      | POr1R_prf (_, p1) => axioms_used p1
      | POr2R_prf (_, p1) => axioms_used p1
      | POrL_prf (p1, p2) => merge_unique_strs (axioms_used p1) (axioms_used p2)
      | PNegR_prf p1 => axioms_used p1
      | PNegL_prf (_, p1) => axioms_used p1
      | PForaL_prf (_, _, _, p1) => axioms_used p1
      | PExisR_prf (_, _, _, p1) => axioms_used p1
      | PForaR_prf (_, _, _, _, p1) => axioms_used p1
      | PExisL_prf (_, _, _, _, p1) => axioms_used p1
      | PWeakening_prf (_, p1) => axioms_used p1
      | PWeak_prf (_, p1) => axioms_used p1
      | PInCtx_prf (_, p1) => axioms_used p1
      | POmnis_prf p1 => axioms_used p1
      | PInT_prf p1 => axioms_used p1
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf p1 => axioms_used p1 *)
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf p1 => axioms_used p1 *)
      | PCredo_prf p1 => axioms_used p1
      | PMP_prf (p1, p2) => merge_unique_strs (axioms_used p1) (axioms_used p2)
      | PCut_prf (p1, p2) => merge_unique_strs (axioms_used p1) (axioms_used p2)
      | PImplL_prf (p1, p2) => merge_unique_strs (axioms_used p1) (axioms_used p2)
      | _ => [];

  fun defs_used (Prf_id p : Prf) : string list =
    case p of
        PKernelDef_prf (nm, _) => [nm]
      | PBinderDef_prf (nm, _, _, _) => [nm]
      | PIffDef_prf _ => ["DefIff"]
      | PCardLessOrderAx_prf _ => ["DefCardLess"]
      | PPairSetAx_prf _ => ["DefUnorderedPair"]
      | PImplR_prf p1 => defs_used p1
      | PAnd1L_prf (_, p1) => defs_used p1
      | PAnd2L_prf (_, p1) => defs_used p1
      | PAndR_prf (p1, p2) => merge_unique_strs (defs_used p1) (defs_used p2)
      | POr1R_prf (_, p1) => defs_used p1
      | POr2R_prf (_, p1) => defs_used p1
      | POrL_prf (p1, p2) => merge_unique_strs (defs_used p1) (defs_used p2)
      | PNegR_prf p1 => defs_used p1
      | PNegL_prf (_, p1) => defs_used p1
      | PForaL_prf (_, _, _, p1) => defs_used p1
      | PExisR_prf (_, _, _, p1) => defs_used p1
      | PForaR_prf (_, _, _, _, p1) => defs_used p1
      | PExisL_prf (_, _, _, _, p1) => defs_used p1
      | PWeakening_prf (_, p1) => defs_used p1
      | PWeak_prf (_, p1) => defs_used p1
      | PInCtx_prf (_, p1) => defs_used p1
      | POmnis_prf p1 => defs_used p1
      | PInT_prf p1 => defs_used p1
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf p1 => defs_used p1 *)
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf p1 => defs_used p1 *)
      | PCredo_prf p1 => defs_used p1
      | PMP_prf (p1, p2) => merge_unique_strs (defs_used p1) (defs_used p2)
      | PCut_prf (p1, p2) => merge_unique_strs (defs_used p1) (defs_used p2)
      | PImplL_prf (p1, p2) => merge_unique_strs (defs_used p1) (defs_used p2)
      | _ => [];


  fun unchecked_assumptions (p : Prf) : string list =
    (* [WHY] Filtering display names against the allowlist let aliases erase
       unchecked provenance. Read the immutable origin from each certificate. *)
    List.foldl
      (fn (nm, acc) =>
        if KernelDefinitions.is_registered nm then
          (case KernelDefinitions.def_unchecked_assumption (KernelDefinitions.lookup_cert nm) of
             SOME origin => merge_unique_strs acc [origin]
           | NONE => acc)
        else acc)
      [] (defs_used p)

  fun prf_node_count (Prf_id p : Prf) : int =
    case p of
        PImplR_prf p1 => 1 + prf_node_count p1
      | PAnd1L_prf (_, p1) => 1 + prf_node_count p1
      | PAnd2L_prf (_, p1) => 1 + prf_node_count p1
      | PAndR_prf (p1, p2) => 1 + prf_node_count p1 + prf_node_count p2
      | POr1R_prf (_, p1) => 1 + prf_node_count p1
      | POr2R_prf (_, p1) => 1 + prf_node_count p1
      | POrL_prf (p1, p2) => 1 + prf_node_count p1 + prf_node_count p2
      | PNegR_prf p1 => 1 + prf_node_count p1
      | PNegL_prf (_, p1) => 1 + prf_node_count p1
      | PForaL_prf (_, _, _, p1) => 1 + prf_node_count p1
      | PExisR_prf (_, _, _, p1) => 1 + prf_node_count p1
      | PForaR_prf (_, _, _, _, p1) => 1 + prf_node_count p1
      | PExisL_prf (_, _, _, _, p1) => 1 + prf_node_count p1
      | PWeakening_prf (_, p1) => 1 + prf_node_count p1
      | PWeak_prf (_, p1) => 1 + prf_node_count p1
      | PInCtx_prf (_, p1) => 1 + prf_node_count p1
      | POmnis_prf p1 => 1 + prf_node_count p1
      | PInT_prf p1 => 1 + prf_node_count p1
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf p1 => 1 + prf_node_count p1 *)
      (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf p1 => 1 + prf_node_count p1 *)
      | PCredo_prf p1 => 1 + prf_node_count p1
      | PMP_prf (p1, p2) => 1 + prf_node_count p1 + prf_node_count p2
      | PCut_prf (p1, p2) => 1 + prf_node_count p1 + prf_node_count p2
      | PImplL_prf (p1, p2) => 1 + prf_node_count p1 + prf_node_count p2
      | _ => 1;

  fun prf_tree_summary (max_depth: int) (prf_root: Prf) : string =
    let
      fun indent 0 = ""
        | indent n = "  " ^ indent (n - 1)
      fun go d (Prf_id p) =
        let
          val pad = indent d
          fun leaf s = pad ^ s
          fun unary ctor p1 =
            if d >= max_depth then pad ^ ctor ^ " (...)"
            else pad ^ ctor ^ " (\n" ^ go (d + 1) p1 ^ "\n" ^ pad ^ ")"
          fun binary ctor p1 p2 =
            if d >= max_depth then pad ^ ctor ^ " (..., ...)"
            else pad ^ ctor ^ " (\n" ^ go (d + 1) p1 ^ ",\n" ^ go (d + 1) p2 ^ "\n" ^ pad ^ ")"
        in
          case p of
              PA0_prf _ => leaf "PA0_prf"
            | PA1_prf _ => leaf "PA1_prf"
            | PA2_prf _ => leaf "PA2_prf"
            | PA3_prf _ => leaf "PA3_prf"
            | PA4_prf _ => leaf "PA4_prf"
            | PA5_prf _ => leaf "PA5_prf"
            | PA6_prf _ => leaf "PA6_prf"
            | PA7_prf _ => leaf "PA7_prf"
            | PA8_prf _ => leaf "PA8_prf"
            | PA9_prf _ => leaf "PA9_prf"
            | PA10_prf _ => leaf "PA10_prf"
            | PA11_prf _ => leaf "PA11_prf"
            | PA12_prf _ => leaf "PA12_prf"
            | PA13_prf _ => leaf "PA13_prf"
            | PIdent_prf _ => leaf "PIdent_prf"
            | PComprAx_prf _ => leaf "PComprAx_prf"
            | PEpsIndAx_prf _ => leaf "PEpsIndAx_prf"
            | PPowSetAx_prf _ => leaf "PPowSetAx_prf"
            | PIffDef_prf _ => leaf "PIffDef_prf"
            | PKernelDef_prf (nm, _) => leaf ("PKernelDef_prf (\"" ^ nm ^ "\")")
            | PLeftInSoundAx_prf _ => leaf "PLeftInSoundAx_prf"
            | PRightInSoundAx_prf _ => leaf "PRightInSoundAx_prf"
            | PHeredityAx_prf _ => leaf "PHeredityAx_prf"
            | PSizeLimAx_prf _ => leaf "PSizeLimAx_prf"
            | PCardLessOrderAx_prf _ => leaf "PCardLessOrderAx_prf"
            | PPairSetAx_prf _ => leaf "PPairSetAx_prf"
            | POmegaSetAx_prf => leaf "POmegaSetAx_prf"
            | PIfTrueAx_prf _ => leaf "PIfTrueAx_prf"
            | PIfFalseAx_prf _ => leaf "PIfFalseAx_prf"
            | PVUniverseAx_prf => leaf "PVUniverseAx_prf"
            | PTarskiAx_prf => leaf "PTarskiAx_prf"
            | PUnionSetAx_prf => leaf "PUnionSetAx_prf"
            | PEpsChoiceAx_prf _ => leaf "PEpsChoiceAx_prf"
            | PSigmaAx_prf _ => leaf "PSigmaAx_prf"
            | PSigmaClassAx_prf _ => leaf "PSigmaClassAx_prf"
            | PZetaAx_prf _ => leaf "PZetaAx_prf"
            | PZetaClassAx_prf _ => leaf "PZetaClassAx_prf"
            | PBinderDef_prf _ => leaf "PBinderDef_prf"
            | PImplR_prf p1 => unary "PImplR_prf" p1
            | PAnd1L_prf (_, p1) => unary "PAnd1L_prf" p1
            | PAnd2L_prf (_, p1) => unary "PAnd2L_prf" p1
            | PAndR_prf (p1, p2) => binary "PAndR_prf" p1 p2
            | POr1R_prf (_, p1) => unary "POr1R_prf" p1
            | POr2R_prf (_, p1) => unary "POr2R_prf" p1
            | POrL_prf (p1, p2) => binary "POrL_prf" p1 p2
            | PNegR_prf p1 => unary "PNegR_prf" p1
            | PNegL_prf (_, p1) => unary "PNegL_prf" p1
            | PForaL_prf (_, _, _, p1) => unary "PForaL_prf" p1
            | PExisR_prf (_, _, _, p1) => unary "PExisR_prf" p1
            | PForaR_prf (_, _, _, _, p1) => unary "PForaR_prf" p1
            | PExisL_prf (_, _, _, _, p1) => unary "PExisL_prf" p1
            | PWeakening_prf (_, p1) => unary "PWeakening_prf" p1
            | PWeak_prf (_, p1) => unary "PWeak_prf" p1
            | PInCtx_prf (_, p1) => unary "PInCtx_prf" p1
            | POmnis_prf p1 => unary "POmnis_prf" p1
            | PInT_prf p1 => unary "PInT_prf" p1
            (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisSem_prf p1 => unary "POmnisSem_prf" p1 *)
            (* RETIRED 2026-11-25, alias of POmnis_prf: | POmnisNeg_prf p1 => unary "POmnisNeg_prf" p1 *)
            | PCredo_prf p1 => unary "PCredo_prf" p1
            | PMP_prf (p1, p2) => binary "PMP_prf" p1 p2
            | PCut_prf (p1, p2) => binary "PCut_prf" p1 p2
            | PImplL_prf (p1, p2) => binary "PImplL_prf" p1 p2
            | _ => leaf "Prf"
        end
    in
      "(* Total kernel Prf nodes: " ^ Int.toString (prf_node_count prf_root) ^ " *)\n" ^
      go 0 prf_root
    end;

  (*List.last ((0,oldthm,0)::h)*)
      (*List.hd (List.concat [h, [(0,oldthm,0)]])*)
  (* of Stmt_Expression * Prf *)
  (* for printing purposes *)
  datatype PrePrint =
    CStage of int * Stmt.Expression (* \209\131\209\128\208\190\208\178\208\181\208\189\209\140 \209\129\208\187\208\190\208\182\208\181\208\189\208\189\208\190\209\129\209\130\208\184 \208\184 \208\178\209\139\209\128\208\176\208\182\208\181\208\189\208\184\208\181*)
  ;

  fun repeat f n x = (
  case n of
    0 => x
  | n => repeat f (n-1) (f x)
  );



  fun show_proof shen_test_thm : unit = (
  let
    val shen_prf:Prf = (prf shen_test_thm);
    val (tmp_th, li) = (checkPlus 0 shen_prf 0);
    val li = (0,tmp_th, (length li)+1)::li; (* List.concat [li , [(0,tmp_th)]];*)
    val li = List.rev li;
    val m = (map (fn (i,t,ln) =>
      let
        val _ = print ((Int.toString ln)^(repeat (fn y => y^"|") (i+1) "\t"))
      in
        Thm_show t
      end
    ) li)
  in
    ()
  end
  );

end; (**struct**)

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




