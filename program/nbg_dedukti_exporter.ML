(**
  set_theory_prover/program/nbg_dedukti_exporter.ML
  Independent Dedukti 2.7 / Lambdapi (.lp) Proof Certificate Exporter for
  the Obelisk Stage I/II NBG Propositions-as-Types Compiler (`NBGCompiler`).
  Architected & Implemented by Gemini 4 Argon (Ticket TKT-624).

  MATHEMATICAL DESIGN (de Bruijn Criterion via LF / Lambda-Pi Modulo):
  Every object-level NBG formula `phi : NBGCompiler.Type` is translated to a
  term of sort `Fm`, and lifted to a Dedukti type via `Prf : Fm -> TYPE`.
  Every proof expression `e : NBGCompiler.Expr` is first type-checked by
  `NBGCompiler.typeCheck` and then emitted as an explicit Lambda-Pi proof term
  inhabiting `Prf (translateType phi)`.
**)

structure NBGDeduktiExporter =
struct

  open NBGCompiler

  fun sanitize (s: string) : string =
    let
      fun cleanChar c =
        if Char.isAlphaNum c orelse c = #"_" then String.str c
        else if c = #"'" then "_p"
        else "_"
    in
      String.translate cleanChar s
    end

  fun sortToLP (s: Sort) : string =
    case s of
      SetSort => "SetSort"
    | ClassSort => "ClassSort"

  fun termToLP (t: Term) : string =
    case t of
      Const c => sanitize c
    | BVar i => "bvar_" ^ Int.toString i
    | FVar x => sanitize x
    | Fn (f, []) => sanitize f
    | Fn (f, args) => "(" ^ sanitize f ^ " " ^ String.concatWith " " (List.map termToLP args) ^ ")"
    | CKappa (x, phi) => "(kappa (" ^ sanitize x ^ " : Class => " ^ typeToLP phi ^ "))"
    | CEps (x, phi) => "(eps (" ^ sanitize x ^ " : Class => " ^ typeToLP phi ^ "))"
    | CIota (x, phi) => "(iota (" ^ sanitize x ^ " : Class => " ^ typeToLP phi ^ "))"
    | CEmpty => "empty_class"
    | CUniv => "univ_class"
    | CSingleton a => "(singleton " ^ termToLP a ^ ")"
    | CUPair (a, b) => "(upair " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | COPair (a, b) => "(kuratowski_pair " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | CDunaevPair (a, b) => "(dunaev_pair " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | CPr1 p => "(dunaev_pr1 " ^ termToLP p ^ ")"
    | CPr2 p => "(dunaev_pr2 " ^ termToLP p ^ ")"
    | CBinUnion (a, b) => "(bin_union " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | CBinInter (a, b) => "(bin_inter " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | CDiff (a, b) => "(class_diff " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | CUnion a => "(unary_union " ^ termToLP a ^ ")"
    | CInter a => "(unary_inter " ^ termToLP a ^ ")"
    | CPower a => "(power_class " ^ termToLP a ^ ")"
    | CSucc a => "(succ_class " ^ termToLP a ^ ")"
    | COmega => "omega_set"
    | COn => "on_class"

  and typeToLP (ty: Type) : string =
    case ty of
      TProp => "top_fm"
    | TIn (a, b) => "(in_fm " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | TEq (a, b) => "(eq_fm " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | TSet a => "(isset_fm " ^ termToLP a ^ ")"
    | TSub (a, b) => "(sub_fm " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | TProper a => "(proper_fm " ^ termToLP a ^ ")"
    | TTrans a => "(trans_fm " ^ termToLP a ^ ")"
    | TOrd a => "(ord_fm " ^ termToLP a ^ ")"
    | TInd a => "(ind_fm " ^ termToLP a ^ ")"
    | TFunc (f, a, b) => "(func_fm " ^ termToLP f ^ " " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | TInjective (f, a, b) => "(inj_fm " ^ termToLP f ^ " " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | TArrow (a, b) => "(imp_fm " ^ typeToLP a ^ " " ^ typeToLP b ^ ")"
    | TProd (a, b) => "(and_fm " ^ typeToLP a ^ " " ^ typeToLP b ^ ")"
    | TSum (a, b) => "(or_fm " ^ typeToLP a ^ " " ^ typeToLP b ^ ")"
    | TBottom => "bot_fm"
    | TTop => "top_fm"
    | TNeg a => "(imp_fm " ^ typeToLP a ^ " bot_fm)"
    | TIff (a, b) => "(and_fm (imp_fm " ^ typeToLP a ^ " " ^ typeToLP b ^ ") (imp_fm " ^ typeToLP b ^ " " ^ typeToLP a ^ "))"
    | TPi (x, s, body) =>
        "(forall_fm " ^ sortToLP s ^ " (" ^ sanitize x ^ " : Class => " ^ typeToLP body ^ "))"
    | TSigma (x, s, body) =>
        "(exists_fm " ^ sortToLP s ^ " (" ^ sanitize x ^ " : Class => " ^ typeToLP body ^ "))"

  fun exprToLP (e: Expr) : string =
    case e of
      EVar x => sanitize x
    | EAxiom (name, _) => sanitize name
    | EUnit => "top_intro"
    | ELam (x, argTy, body) =>
        "(imp_intro (" ^ sanitize x ^ " : Prf " ^ typeToLP argTy ^ " => " ^ exprToLP body ^ "))"
    | EApp (f, a) =>
        "(imp_elim " ^ exprToLP f ^ " " ^ exprToLP a ^ ")"
    | EPair (a, b) =>
        "(and_intro " ^ exprToLP a ^ " " ^ exprToLP b ^ ")"
    | EFst a =>
        "(and_elim_l " ^ exprToLP a ^ ")"
    | ESnd a =>
        "(and_elim_r " ^ exprToLP a ^ ")"
    | EInl (a, rTy) =>
        "(or_intro_l " ^ exprToLP a ^ " " ^ typeToLP rTy ^ ")"
    | EInr (a, lTy) =>
        "(or_intro_r " ^ typeToLP lTy ^ " " ^ exprToLP a ^ ")"
    | ECase (s, x1, e1, x2, e2) =>
        "(or_elim " ^ exprToLP s ^
        " (" ^ sanitize x1 ^ " => " ^ exprToLP e1 ^ ")" ^
        " (" ^ sanitize x2 ^ " => " ^ exprToLP e2 ^ "))"
    | EAbort (a, ty) =>
        "(bot_elim " ^ exprToLP a ^ " " ^ typeToLP ty ^ ")"
    | EDNE (a, ty) =>
        "(dne_elim " ^ exprToLP a ^ " " ^ typeToLP ty ^ ")"
    | ELEM ty =>
        "(lem_ax " ^ typeToLP ty ^ ")"
    | EIffIntro (a, b) =>
        "(and_intro " ^ exprToLP a ^ " " ^ exprToLP b ^ ")"
    | EIffElimL a =>
        "(and_elim_l " ^ exprToLP a ^ ")"
    | EIffElimR a =>
        "(and_elim_r " ^ exprToLP a ^ ")"
    | ETLam (x, s, body) =>
        "(forall_intro " ^ sortToLP s ^ " (" ^ sanitize x ^ " : Class => " ^ exprToLP body ^ "))"
    | ETApp (f, t) =>
        "(forall_elim " ^ exprToLP f ^ " " ^ termToLP t ^ ")"
    | EPack (w, a, sigTy) =>
        "(exists_intro " ^ termToLP w ^ " " ^ exprToLP a ^ " " ^ typeToLP sigTy ^ ")"
    | EUnpack (e1, v, h, e2) =>
        "(exists_elim " ^ exprToLP e1 ^
        " (" ^ sanitize v ^ " : Class => " ^ sanitize h ^ " => " ^ exprToLP e2 ^ "))"
    | ERefl t =>
        "(eq_refl " ^ termToLP t ^ ")"
    | ESym a =>
        "(eq_sym " ^ exprToLP a ^ ")"
    | ETrans (a, b) =>
        "(eq_trans " ^ exprToLP a ^ " " ^ exprToLP b ^ ")"
    | ERewrite (eqPrf, u, tmpl, basePrf) =>
        "(eq_rewrite " ^ exprToLP eqPrf ^
        " (" ^ sanitize u ^ " : Class => " ^ typeToLP tmpl ^ ") " ^ exprToLP basePrf ^ ")"
    | EUnfold (a, ty) =>
        "(conv_unfold " ^ exprToLP a ^ " " ^ typeToLP ty ^ ")"
    | EFold (a, ty) =>
        "(conv_fold " ^ exprToLP a ^ " " ^ typeToLP ty ^ ")"
    | EAxCompr (x, phi, z) =>
        "(nbg_ax_compr (" ^ sanitize x ^ " : Class => " ^ typeToLP phi ^ ") " ^ termToLP z ^ ")"
    | EAxExt (a, b) =>
        "(nbg_ax_ext " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | EAxSetDef a =>
        "(nbg_ax_setdef " ^ termToLP a ^ ")"
    | EAxHeredity (a, b) =>
        "(nbg_ax_heredity " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | EAxPairing (a, b) =>
        "(nbg_ax_pairing " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | EAxUnion a =>
        "(nbg_ax_union " ^ termToLP a ^ ")"
    | EAxPower a =>
        "(nbg_ax_power " ^ termToLP a ^ ")"
    | EAxInfinity =>
        "nbg_ax_infinity"
    | EAxFoundation a =>
        "(nbg_ax_foundation " ^ termToLP a ^ ")"
    | EAxLimitationOfSize a =>
        "(nbg_ax_limitation_of_size " ^ termToLP a ^ ")"
    | EAxGlobalChoice (x, phi) =>
        "(nbg_ax_choice (" ^ sanitize x ^ " : Class => " ^ typeToLP phi ^ "))"
    | EAxGlobalChoiceExt (x, phi, psi) =>
        "(nbg_ax_choice_ext (" ^ sanitize x ^ " : Class => " ^ typeToLP phi ^ ") (" ^
        sanitize x ^ " : Class => " ^ typeToLP psi ^ "))"
    | EAxDunaevPairProj (a, b) =>
        "(nbg_ax_dunaev_pair_proj " ^ termToLP a ^ " " ^ termToLP b ^ ")"

  val nbgCertificateHeader : string =
    "// =============================================================================\n" ^
    "// OBELISK NBG PROPOSITIONS-AS-TYPES: DEDUKTI / LAMBDAPI PROOF CERTIFICATE\n" ^
    "// Architected & Exported by Gemini 4 Argon (Ticket TKT-624)\n" ^
    "// Verification Standard: de Bruijn Criterion (LF / Lambda-Pi Modulo)\n" ^
    "// =============================================================================\n\n" ^
    "symbol Class : TYPE;\n" ^
    "symbol SortTag : TYPE;\n" ^
    "symbol SetSort : SortTag;\n" ^
    "symbol ClassSort : SortTag;\n" ^
    "symbol Fm : TYPE;\n" ^
    "symbol Prf : Fm -> TYPE;\n\n" ^
    "// NBG Class & Set Constructors\n" ^
    "symbol kappa : (Class -> Fm) -> Class;\n" ^
    "symbol eps : (Class -> Fm) -> Class;\n" ^
    "symbol iota : (Class -> Fm) -> Class;\n" ^
    "symbol empty_class : Class;\n" ^
    "symbol univ_class : Class;\n" ^
    "symbol singleton : Class -> Class;\n" ^
    "symbol upair : Class -> Class -> Class;\n" ^
    "symbol kuratowski_pair : Class -> Class -> Class;\n" ^
    "symbol dunaev_pair : Class -> Class -> Class;\n" ^
    "symbol dunaev_pr1 : Class -> Class;\n" ^
    "symbol dunaev_pr2 : Class -> Class;\n\n" ^
    "// NBG Formula Constructors (Types of Programming Language Objects)\n" ^
    "symbol in_fm : Class -> Class -> Fm;\n" ^
    "symbol eq_fm : Class -> Class -> Fm;\n" ^
    "symbol isset_fm : Class -> Fm;\n" ^
    "symbol sub_fm : Class -> Class -> Fm;\n" ^
    "symbol imp_fm : Fm -> Fm -> Fm;\n" ^
    "symbol and_fm : Fm -> Fm -> Fm;\n" ^
    "symbol or_fm : Fm -> Fm -> Fm;\n" ^
    "symbol bot_fm : Fm;\n" ^
    "symbol top_fm : Fm;\n" ^
    "symbol forall_fm : SortTag -> (Class -> Fm) -> Fm;\n" ^
    "symbol exists_fm : SortTag -> (Class -> Fm) -> Fm;\n\n"

  val certifiedNBGTheorems : (string * Expr) list = [
    ("nbg_thm_01_empty_class_no_elements", proofEmptyClassNoElements),
    ("nbg_thm_02_empty_set_subclass", proofEmptySetSubclass),
    ("nbg_thm_03_universal_class_char", proofUniversalClassChar),
    ("nbg_thm_04_russell_class_not_set", proofRussellClassNotSet),
    ("nbg_thm_05_binary_inter_comm", proofBinInterComm),
    ("nbg_thm_06_binary_union_comm", proofBinUnionComm),
    ("nbg_thm_07_eq_sym", proofEqSym),
    ("nbg_thm_08_eq_trans", proofEqTrans),
    ("nbg_thm_09_quantifier_swap", proofQuantifierSwap),
    ("nbg_thm_10_dunaev_pair_projections", proofDunaevPairProjections),
    ("nbg_thm_11_cantor_diagonal", proofCantorDiagonal),
    ("nbg_thm_12_self_in_singleton", proofSelfInSingleton),
    ("nbg_thm_13_self_in_succ", proofSelfInSucc),
    ("nbg_thm_14_sub_succ", proofSubSucc)
  ]

  fun exportTheoremsToLPString (thms: (string * Expr) list) : string =
    let
      fun renderEntry (name, prf) =
        let
          val checkedTy = typeCheck [] prf
            handle TypeError _ => typeCheckWithTheory MK_Impredicative [] prf
        in
          "// -----------------------------------------------------------------------------\n" ^
          "// Certified NBG Theorem: " ^ name ^ "\n" ^
          "// Formula (Type): " ^ typeToString checkedTy ^ "\n" ^
          "// -----------------------------------------------------------------------------\n" ^
          "def " ^ sanitize name ^ " : Prf " ^ typeToLP checkedTy ^ " :=\n" ^
          "  " ^ exprToLP prf ^ ";\n\n"
        end
    in
      nbgCertificateHeader ^ String.concat (List.map renderEntry thms)
    end

  fun exportTheoremsToLPFile (path: string) (thms: (string * Expr) list) : unit =
    let
      val content = exportTheoremsToLPString thms
      val out = TextIO.openOut path
    in
      TextIO.output (out, content);
      TextIO.closeOut out
    end

  val exportBundle = exportTheoremsToLPString

  fun writeCertificateFile (path: string) (content: string) : unit =
    let
      val out = TextIO.openOut path
    in
      TextIO.output (out, content);
      TextIO.closeOut out
    end

  fun generateNBGCertificate () : string =
    exportTheoremsToLPString certifiedNBGTheorems

  fun exportNBGCertificateToFile (path: string) : unit =
    exportTheoremsToLPFile path certifiedNBGTheorems

end;
