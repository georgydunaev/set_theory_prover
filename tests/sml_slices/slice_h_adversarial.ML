(**
  set_theory_prover/tests/sml_slices/slice_h_adversarial.ML
  MKTD1 kernel soundness audit (2026-11-26): attempts to derive unjustified statements.
  Every "reject" case must raise; a raise that is a pattern-match crash (Match, Bind) is
  reported separately, because it means the rule rejects by accident, not by a check.
  "accept" cases check that a correct derivation still goes through.

  Run from the repository root:
    poly -q --maxheap 2000 --use tests/sml_slices/slice_h_adversarial.ML </dev/null
**)

val _ = OS.FileSys.chDir "program";
val _ = PolyML.use "newchecker/00_preamble.ML";
val _ = PolyML.use "newchecker/01_core_ast.ML";
val _ = PolyML.use "newchecker/02_globvars.ML";
val _ = PolyML.use "newchecker/03_printers.ML";
val _ = PolyML.use "newchecker/04_subst.ML";
val _ = PolyML.use "newchecker/05_rules.ML";
val _ = PolyML.use "newchecker/06_definitions.ML";
val _ = PolyML.use "newchecker/07_theorems.ML";
val _ = PolyML.use "newchecker/08_tactics.ML";
val _ = OS.FileSys.chDir "..";

structure SliceH_Adversarial =
struct
  datatype outcome = Rejected of string | Crashed of string | Accepted

  fun attempt (f : unit -> 'a) : outcome =
    (ignore (f ()); Accepted)
    handle Match => Crashed "Match"
         | Bind => Crashed "Bind"
         | Subscript => Crashed "Subscript"
         | Empty => Crashed "Empty"
         | e => Rejected (exnMessage e)

  val vx = GlobVar.vx
  val vy = GlobVar.vy
  val vz = GlobVar.vz
  val x = CEVar vx
  val y = CEVar vy
  val z = CEVar vz
  fun lo c = EInject (HLO (VClass c))
  fun inF a b = EInject (HP (TpIn (a, b)))
  fun ctx1 f = Ctx_EQuote (XCtx_of_formulas [f])
  val ectx = Ctx_EQuote (XCtx [])
  fun exisC v f = Exis (TyVariable_id (v, TClass)) f
  fun foraC v f = Fora (TyVariable_id (v, TClass)) f
  (* a reflective formula: an antiquotation of a formula variable *)
  val metaFm : Truth.Expression = EAnti (EVar vz)
  val evalFm : Truth.Expression = EEval (EVar vz)
  (* a reflective class term: the evaluation of a class-expression variable. [[z]] is admitted
     (Class_0+, #8239); tests/kernel_closed_axioms.ML tests it. *)
  val evalC : Class.Expression = EEval (EVar vz)
  val lvx = LVariable_id vx
  val lvy = LVariable_id vy

  val reject : (string * (unit -> Thm)) list = [
    ("cheat is disabled",
       fn () => Thm.cheat Fau ectx (Bot)),
    ("ForaR: eigenvariable free in the context",
       fn () => Thm.ForaR (Fm_EQuote (inF x y)) vx vx TClass (Thm.Ident Fau (inF x y))),
    ("ExisL: eigenvariable free in the conclusion",
       fn () => Thm.ExisL (Fm_EQuote (inF x y)) vx vx TClass (Thm.Ident Fau (inF x y))),
    ("ForaL: instantiation that would capture (exists y, x in y)[y/x]",
       fn () => Thm.ForaL (Fm_EQuote (exisC vy (inF x y))) (lo y) vx
                  (Thm.Ident Fau (exisC vy (inF y y)))),
    ("ExisR: witness that would capture (forall y, x in y)[y/x]",
       fn () => Thm.ExisR (Fm_EQuote (foraC vy (inF x y))) (lo y) vx
                  (Thm.Ident Fau (foraC vy (inF y y)))),
    ("MP: antecedent differs from the premise",
       fn () => Thm.MP (Thm.Ident Fau (inF x y))
                  (Thm.Weak (ctx1 (inF x y)) (Thm.ImplR (Thm.Ident Fau (inF y x))))),
    ("MP: premises from different theories",
       fn () => Thm.MP (Thm.Ident Tau (inF x y))
                  (Thm.Weak (ctx1 (inF x y)) (Thm.ImplR (Thm.Ident Fau (inF x y))))),
    ("Credo on a statement that is not (F, [] |- Holds(S))",
       fn () => Thm.Credo (A13 ectx)),
    ("ComprAx with a reflective formula",
       fn () => ComprAx (ClassBound vx evalFm)),
    ("IfDef with a reflective condition (D12)",
       fn () => Thm.IfDef metaFm x y vz),
    ("IfDef: member variable free in a branch (D12)",
       fn () => Thm.IfDef (inF x y) (EInject (CHSingleton z)) y vz),
    ("SigmaAx: substitution that would capture",
       fn () => Thm.SigmaAx (exisC vy (inF x y)) y vx),
    ("SigmaAx with a reflective body",
       fn () => Thm.SigmaAx metaFm y vx),
    ("ZetaAx: let-variable free in its value",
       fn () => ZetaAx (inF x x) x vx),
    ("ZetaClassAx: member variable not fresh",
       fn () => Thm.ZetaClassAx (EInject (CHSingleton z)) y vx vz),
    ("ZetaAx with a reflective body",
       fn () => ZetaAx evalFm y vx),
    ("redefine omega := V (omega is predefined by the kernel, TKT-8105)",
       fn () => Thm.KernelDef (KernelDefinitions.new_class_definition {
         name = "DefEvilOmega", params = [], extra_bound = [],
         lhs = fn _ => EInject (CHOmega), rhs = fn _ => (fn _ => EInject (CHSets)) }) []),
    ("redefine {a, b} := V (unordered pair is predefined, TKT-8105)",
       fn () => Thm.KernelDef (KernelDefinitions.new_class_definition {
         name = "DefEvilUPair", params = [LVariable_id vx, LVariable_id vy], extra_bound = [],
         lhs = fn [a, b] => EInject (CHUPair (a, b)) | _ => raise Fail "arity",
         rhs = fn _ => (fn _ => EInject (CHSets)) }) [LVariable_id vx, LVariable_id vy]),
    ("redefine 'universe' (predefined, TKT-8105)",
       fn () => Thm.KernelDef (KernelDefinitions.new_pred_definition {
         name = "DefEvilUniverse", params = [LVariable_id vx], extra_bound = [],
         lhs = fn [a] => EInject (HPUniverse a) | _ => raise Fail "arity",
         rhs = fn _ => (fn _ => EInject (HP TpTop)) }) [LVariable_id vx]),
    ("BinderDef at most one with equal variables (would read !x.phi as trivially true)",
       fn () => Thm.BinderDef "def_at_most_one" vx (inF x z) [vx]),
    ("BinderDef at most one: second variable free in the body",
       fn () => Thm.BinderDef "def_at_most_one" vx (inF x y) [vy]),
    ("BinderDef at most one: phi[y/x] would capture y",
       fn () => Thm.BinderDef "def_at_most_one" vx (exisC vy (inF x y)) [vy]),
    ("BinderDef at most one with a reflective body",
       fn () => Thm.BinderDef "def_at_most_one" vx metaFm [vy]),
    ("BinderDef exists unique with a reflective body",
       fn () => Thm.BinderDef "def_exists_unique" vx metaFm []),
    ("KernelDefByName: unknown definition",
       fn () => Thm.KernelDefByName "NoSuchDefinition" []),
    ("ImplL/Cut with mismatched contexts",
       fn () => Thm.Cut (Thm.Ident Fau (inF x y)) (Thm.Ident Fau (inF y x))),
    ("AndR across different contexts",
       fn () => Thm.AndR (Thm.Ident Fau (inF x y)) (Thm.Ident Fau (inF y x))),
    ("ExisL: eigenvariable free in another hypothesis",
       fn () => Thm.ExisL (Fm_EQuote (inF x x)) vx vx TClass
                  (Thm.Weak (ctx1 (inF x x)) (Thm.Ident Fau (inF x y)))),
    ("ForaL: object-level body instantiated with an evaluation",
       fn () => Thm.ForaL (Fm_EQuote (inF x y)) (lo evalC) vx (Thm.Ident Fau (inF evalC y))),
    ("ExisR: object-level body with an evaluation as witness",
       fn () => Thm.ExisR (Fm_EQuote (inF x y)) (lo evalC) vx (Thm.Ident Fau (inF evalC y))),
    ("RightInSoundAx with a repeated variable (would capture)",
       fn () => RightInSoundAx lvx lvy lvx),
    ("LeftInSoundAx with a repeated variable",
       fn () => LeftInSoundAx lvx lvy lvx),
    ("HeredityAx with a repeated variable",
       fn () => HeredityAx lvx lvx),
    ("PairSetAx with a repeated variable",
       fn () => PairSetAx lvx lvx),
    ("SubDef with colliding variables",
       fn () => Thm.SubDef lvx lvy lvx),
    ("EqDef with colliding variables",
       fn () => Thm.EqDef lvx lvx)
  ]

  (* correct derivations that must still succeed *)
  val accept : (string * (unit -> Thm)) list = [
    ("ForaL respects the binder of ESubst: (x in x)(|y/x|) unchanged under x := z",
       fn () =>
         let val f = ESubst (inF x x, lo y, vx) in
           Thm.ForaL (Fm_EQuote f) (lo z) vx (Thm.Ident Fau f)
         end),
    ("ForaL respects the binder of ELet",
       fn () =>
         let val f = ELet (inF x x, lo y, vx) in
           Thm.ForaL (Fm_EQuote f) (lo z) vx (Thm.Ident Fau f)
         end),
    ("ForaR with a fresh eigenvariable",
       fn () => Thm.ForaR (Fm_EQuote (Impl (inF x y) (inF x y))) vx vx TClass
                  (Thm.ImplR (Thm.Ident Fau (inF x y)))),
    ("SigmaAx on an object-level formula",
       fn () => Thm.SigmaAx (inF x z) y vx),
    ("ComprAx at a formula variable",
       fn () => ComprAx (ClassBound vx metaFm)),
    ("ZetaAx at a formula variable",
       fn () => ZetaAx metaFm y vx),
    ("ZetaAx with a fresh let-variable",
       fn () => ZetaAx (inF x z) y vx),
    ("BinderDef at most one with a fresh second variable",
       fn () => Thm.BinderDef "def_at_most_one" vx (inF x z) [vy]),
    ("BinderDef exists unique on an object-level body",
       fn () => Thm.BinderDef "def_exists_unique" vx (inF x z) [])
  ]

  fun run () : bool =
    let
      fun showR (name, f) =
        case attempt f of
          Rejected m => (print ("[PASS] rejects: " ^ name ^ "\n       (" ^
                                String.substring (m, 0, Int.min (String.size m, 110)) ^ ")\n"); true)
        | Crashed e => (print ("[CRASH] rejects only by a " ^ e ^ " crash: " ^ name ^ "\n"); false)
        | Accepted => (print ("[FAIL] ACCEPTED: " ^ name ^ "\n"); false)
      fun showA (name, f) =
        case attempt f of
          Accepted => (print ("[PASS] accepts: " ^ name ^ "\n"); true)
        | Crashed e => (print ("[FAIL] crashes (" ^ e ^ "): " ^ name ^ "\n"); false)
        | Rejected m => (print ("[FAIL] rejects a correct derivation: " ^ name ^ ": " ^ m ^ "\n"); false)
      val rs = List.map showR reject @ List.map showA accept
      val passed = List.length (List.filter (fn b => b) rs)
      val _ = print ("slice_h: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length rs) ^ " passed\n")
    in
      passed = List.length rs
    end
end;

val _ = if SliceH_Adversarial.run () then ()
        else raise Fail "slice_h_adversarial: assertion failure";
