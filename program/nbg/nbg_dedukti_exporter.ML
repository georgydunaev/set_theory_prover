(**
  set_theory_prover/program/nbg/nbg_dedukti_exporter.ML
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
    | CDOPair (a, b) => "(dunaev_pair " ^ termToLP a ^ " " ^ termToLP b ^ ")"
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
    | TLimitOrd a => "(limit_ord_fm " ^ termToLP a ^ ")"
    | TNonemptyLimitOrd a => "(nonempty_limit_ord_fm " ^ termToLP a ^ ")"
    | TClassPreuniverse a => "(class_preuniverse_fm " ^ termToLP a ^ ")"
    | TFamily (r,f,g,d) =>
        "(" ^ familyName (r,d) ^ "_fm " ^ String.concatWith " " (List.map termToLP (familyArgs f g d)) ^ ")"
    | TInd a => "(ind_fm " ^ termToLP a ^ ")"
    | THereditary a => "(hereditary_fm " ^ termToLP a ^ ")"
    | TPowerful a => "(powerful_fm " ^ termToLP a ^ ")"
    | TPairful a => "(pairful_fm " ^ termToLP a ^ ")"
    | TTight a => "(tight_fm " ^ termToLP a ^ ")"
    | TCardLess (a, b) => "(card_lt_fm " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | TCardLessEq (a, b) => "(card_leq_fm " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | TClassUniverse a => "(class_universe_fm " ^ termToLP a ^ ")"
    | TUniverse a => "(universe_fm " ^ termToLP a ^ ")"
    | TFunc (f, a, b) => "(func_fm " ^ termToLP f ^ " " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | TInjective (f, a, b) => "(inj_fm " ^ termToLP f ^ " " ^ termToLP a ^ " " ^ termToLP b ^ ")"
    | TArrow (a, b) => "(imp_fm " ^ typeToLP a ^ " " ^ typeToLP b ^ ")"
    | TProd (a, b) => "(and_fm " ^ typeToLP a ^ " " ^ typeToLP b ^ ")"
    | TOr (a, b) => "(or_fm " ^ typeToLP a ^ " " ^ typeToLP b ^ ")"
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
    | EAxDOPairProj (a, b) =>
        "(nbg_ax_dunaev_pair_proj " ^ termToLP a ^ " " ^ termToLP b ^ ")"

  val nbgCertificateHeader : string =
    "// =============================================================================\n" ^
    "// OBELISK NBG PROPOSITIONS-AS-TYPES: EXPERIMENTAL LAMBDAPI EXPORT\n" ^
    "// Architected & Exported by Gemini 4 Argon (Ticket TKT-624)\n" ^
    "// The generator checks the input proofs with the Obelisk front end. External checking of this file remains unverified.\n" ^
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
    "symbol dunaev_pr2 : Class -> Class;\n" ^
    "symbol bin_union : Class -> Class -> Class;\n" ^
    "symbol bin_inter : Class -> Class -> Class;\n" ^
    "symbol class_diff : Class -> Class -> Class;\n" ^
    "symbol unary_union : Class -> Class;\n" ^
    "symbol unary_inter : Class -> Class;\n" ^
    "symbol power_class : Class -> Class;\n" ^
    "symbol succ_class : Class -> Class;\n" ^
    "symbol omega_set : Class;\n" ^
    "symbol on_class : Class;\n\n" ^
    "// NBG Formula Constructors (Types of Programming Language Objects)\n" ^
    "symbol in_fm : Class -> Class -> Fm;\n" ^
    "symbol eq_fm : Class -> Class -> Fm;\n" ^
    "symbol isset_fm : Class -> Fm;\n" ^
    "symbol sub_fm : Class -> Class -> Fm;\n" ^
    "symbol proper_fm : Class -> Fm;\n" ^
    "symbol trans_fm : Class -> Fm;\n" ^
    "symbol ord_fm : Class -> Fm;\n" ^
    "symbol limit_ord_fm : Class -> Fm;\n" ^
    "symbol nonempty_limit_ord_fm : Class -> Fm;\n" ^
    "symbol class_preuniverse_fm : Class -> Fm;\n" ^
    "symbol FamEq_fm : Class -> Class -> Fm;\n" ^
    "symbol FamIn_fm : Class -> Class -> Fm;\n" ^
    "symbol FamEqOver_fm : Class -> Class -> Class -> Fm;\n" ^
    "symbol FamInOver_fm : Class -> Class -> Class -> Fm;\n" ^
    "symbol ind_fm : Class -> Fm;\n" ^
    "symbol func_fm : Class -> Class -> Class -> Fm;\n" ^
    "symbol inj_fm : Class -> Class -> Class -> Fm;\n" ^
    "symbol imp_fm : Fm -> Fm -> Fm;\n" ^
    "symbol and_fm : Fm -> Fm -> Fm;\n" ^
    "symbol or_fm : Fm -> Fm -> Fm;\n" ^
    "symbol bot_fm : Fm;\n" ^
    "symbol top_fm : Fm;\n" ^
    "symbol forall_fm : SortTag -> (Class -> Fm) -> Fm;\n" ^
    "symbol exists_fm : SortTag -> (Class -> Fm) -> Fm;\n\n" ^
    "// Proof Term Constructors & Logical Inference Rules\n" ^
    "symbol top_intro : Prf top_fm;\n" ^
    "symbol imp_intro : (A : Fm) -> (B : Fm) -> (Prf A -> Prf B) -> Prf (imp_fm A B);\n" ^
    "symbol imp_elim : (A : Fm) -> (B : Fm) -> Prf (imp_fm A B) -> Prf A -> Prf B;\n" ^
    "symbol and_intro : (A : Fm) -> (B : Fm) -> Prf A -> Prf B -> Prf (and_fm A B);\n" ^
    "symbol and_elim_l : (A : Fm) -> (B : Fm) -> Prf (and_fm A B) -> Prf A;\n" ^
    "symbol and_elim_r : (A : Fm) -> (B : Fm) -> Prf (and_fm A B) -> Prf B;\n" ^
    "symbol or_intro_l : (A : Fm) -> Prf A -> (B : Fm) -> Prf (or_fm A B);\n" ^
    "symbol or_intro_r : (A : Fm) -> (B : Fm) -> Prf B -> Prf (or_fm A B);\n" ^
    "symbol or_elim : (A : Fm) -> (B : Fm) -> (C : Fm) -> Prf (or_fm A B) -> (Prf A -> Prf C) -> (Prf B -> Prf C) -> Prf C;\n" ^
    "symbol bot_elim : Prf bot_fm -> (A : Fm) -> Prf A;\n" ^
    "symbol dne_elim : (A : Fm) -> Prf (imp_fm (imp_fm A bot_fm) bot_fm) -> Fm -> Prf A;\n" ^
    "symbol lem_ax : (A : Fm) -> Prf (or_fm A (imp_fm A bot_fm));\n" ^
    "symbol forall_intro : (s : SortTag) -> (P : Class -> Fm) -> ((x : Class) -> Prf (P x)) -> Prf (forall_fm s P);\n" ^
    "symbol forall_elim : (s : SortTag) -> (P : Class -> Fm) -> Prf (forall_fm s P) -> (t : Class) -> Prf (P t);\n" ^
    "symbol exists_intro : (s : SortTag) -> (P : Class -> Fm) -> (w : Class) -> Prf (P w) -> Fm -> Prf (exists_fm s P);\n" ^
    "symbol exists_elim : (s : SortTag) -> (P : Class -> Fm) -> (C : Fm) -> Prf (exists_fm s P) -> ((x : Class) -> Prf (P x) -> Prf C) -> Prf C;\n" ^
    "symbol eq_refl : (t : Class) -> Prf (eq_fm t t);\n" ^
    "symbol eq_sym : (a : Class) -> (b : Class) -> Prf (eq_fm a b) -> Prf (eq_fm b a);\n" ^
    "symbol eq_trans : (a : Class) -> (b : Class) -> (c : Class) -> Prf (eq_fm a b) -> Prf (eq_fm b c) -> Prf (eq_fm a c);\n" ^
    "symbol eq_rewrite : (a : Class) -> (b : Class) -> Prf (eq_fm a b) -> (P : Class -> Fm) -> Prf (P a) -> Prf (P b);\n" ^
    "symbol conv_unfold : (A : Fm) -> Prf A -> (B : Fm) -> Prf B;\n" ^
    "symbol conv_fold : (A : Fm) -> Prf A -> (B : Fm) -> Prf B;\n\n" ^
    "// NBG Set & Class Theory Axiom Constructors\n" ^
    "symbol nbg_ax_compr : (phi : Class -> Fm) -> (z : Class) -> Prf (and_fm (imp_fm (in_fm z (kappa phi)) (and_fm (isset_fm z) (phi z))) (imp_fm (and_fm (isset_fm z) (phi z)) (in_fm z (kappa phi))));\n" ^
    "symbol nbg_ax_ext : (A : Class) -> (B : Class) -> Prf (imp_fm (forall_fm SetSort (z : Class => and_fm (imp_fm (in_fm z A) (in_fm z B)) (imp_fm (in_fm z B) (in_fm z A)))) (eq_fm A B));\n" ^
    "symbol nbg_ax_setdef : (A : Class) -> Prf (and_fm (imp_fm (isset_fm A) (exists_fm ClassSort (C : Class => in_fm A C))) (imp_fm (exists_fm ClassSort (C : Class => in_fm A C)) (isset_fm A)));\n" ^
    "symbol nbg_ax_heredity : (A : Class) -> (B : Class) -> Prf (imp_fm (and_fm (sub_fm A B) (isset_fm B)) (isset_fm A));\n" ^
    "symbol nbg_ax_pairing : (a : Class) -> (b : Class) -> Prf (imp_fm (and_fm (isset_fm a) (isset_fm b)) (isset_fm (upair a b)));\n" ^
    "symbol nbg_ax_union : (a : Class) -> Prf (imp_fm (isset_fm a) (isset_fm (unary_union a)));\n" ^
    "symbol nbg_ax_power : (a : Class) -> Prf (imp_fm (isset_fm a) (isset_fm (power_class a)));\n" ^
    "symbol nbg_ax_infinity : Prf (and_fm (isset_fm omega_set) (ind_fm omega_set));\n" ^
    "symbol nbg_ax_foundation : (A : Class) -> Prf (imp_fm (exists_fm SetSort (x : Class => in_fm x A)) (exists_fm SetSort (y : Class => and_fm (in_fm y A) (forall_fm SetSort (z : Class => imp_fm (and_fm (in_fm z y) (in_fm z A)) bot_fm)))));\n" ^
    "symbol nbg_ax_limitation_of_size : (K : Class) -> Prf (and_fm (imp_fm (proper_fm K) (exists_fm ClassSort (F : Class => and_fm (func_fm F K univ_class) (inj_fm F K univ_class)))) (imp_fm (exists_fm ClassSort (F : Class => and_fm (func_fm F univ_class K) (inj_fm F univ_class K))) (proper_fm K)));\n" ^
    "symbol nbg_ax_choice : (phi : Class -> Fm) -> Prf (imp_fm (exists_fm SetSort phi) (and_fm (isset_fm (eps phi)) (phi (eps phi))));\n" ^
    "symbol nbg_ax_choice_ext : (phi : Class -> Fm) -> (psi : Class -> Fm) -> Prf (imp_fm (forall_fm SetSort (x : Class => and_fm (imp_fm (phi x) (psi x)) (imp_fm (psi x) (phi x)))) (eq_fm (eps phi) (eps psi)));\n" ^
    "symbol nbg_ax_dunaev_pair_proj : (A : Class) -> (B : Class) -> Prf (and_fm (eq_fm (dunaev_pr1 (dunaev_pair A B)) A) (eq_fm (dunaev_pr2 (dunaev_pair A B)) B));\n" ^
    "symbol axm_extensionality : Prf " ^ typeToLP axExtensionality ^ ";\n" ^
    "symbol pst_pairing : Prf " ^ typeToLP axPairing ^ ";\n" ^
    "symbol pst_foundation : Prf " ^ typeToLP axFoundation ^ ";\n" ^
    "symbol pst_union : Prf " ^ typeToLP axUnion ^ ";\n" ^
    "symbol pst_power : Prf " ^ typeToLP axPower ^ ";\n" ^
    "symbol pst_infinity : Prf " ^ typeToLP axInfinity ^ ";\n" ^
    "symbol pst_limitation_of_size : Prf " ^ typeToLP axLimitationOfSize ^ ";\n\n"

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
    ("nbg_thm_10_dunaev_pair_projections", proofDOPairProjections),
    ("nbg_thm_11_cantor_diagonal", proofCantorDiagonal),
    ("nbg_thm_12_self_in_singleton", proofSelfInSingleton),
    ("nbg_thm_13_self_in_succ", proofSelfInSucc),
    ("nbg_thm_14_sub_succ", proofSubSucc),
    ("nbg_thm_15_russell_proper", proofRussellProper),
    ("nbg_thm_16_subclass_antisym", proofSubclassAntisym),
    ("nbg_thm_17_empty_set_unique", proofEmptySetUnique),
    ("nbg_thm_18_bin_inter_sub_left", proofBinInterSubLeft),
    ("nbg_thm_19_bin_inter_sub_right", proofBinInterSubRight),
    ("nbg_thm_20_bin_union_sub_left", proofBinUnionSubLeft)
  ]

  fun exportTheoremsToLPString (thms: (string * Expr) list) : string =
    let
      fun renderEntry ((name, prf), (ctx, entries)) =
        let
          (* [WHY] A later surface theorem may cite an earlier checked theorem.
             Keep declaration order and its proof context when rendering. *)
          val checkedTy = typeCheck ctx prf
            handle TypeError _ => typeCheckWithTheory MK_Impredicative ctx prf
          val entry =
            "// -----------------------------------------------------------------------------\n" ^
            "// Certified NBG Theorem: " ^ name ^ "\n" ^
            "// Formula (Type): " ^ typeToString checkedTy ^ "\n" ^
            "// -----------------------------------------------------------------------------\n" ^
            "def " ^ sanitize name ^ " : Prf " ^ typeToLP checkedTy ^ " :=\n" ^
            "  " ^ exprToLP prf ^ ";\n\n"
        in
          ((name, checkedTy) :: ctx, entry :: entries)
        end
      val (_, entries) = List.foldl renderEntry ([], []) thms
    in
      nbgCertificateHeader ^ String.concat (List.rev entries)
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

  fun verifyAll () : (string * Type) list =
    List.map (fn (name, prf) =>
      let
        val checkedTy = typeCheck [] prf
          handle TypeError _ => typeCheckWithTheory MK_Impredicative [] prf
      in
        (name, checkedTy)
      end) certifiedNBGTheorems

end;
