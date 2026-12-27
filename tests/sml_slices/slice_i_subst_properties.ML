(**
  set_theory_prover/tests/sml_slices/slice_i_subst_properties.ML
  MKTD1A pedestal audit (2026-11-26): properties of substitution and free variables for every
  binder kind (forall, exists, at-most-one, exists-unique, comprehension, epsilon, iota,
  explicit substitution, explicit let).

  For a binder B binding y in a body:
    capture   x := y in B(y. x in y)  must be refused or keep the inserted y free
    shadow    y := z in B(y. y in x)  must not touch the bound y (z does not appear)
    replace   x := z in B(y. x in y)  removes x and introduces z
    isFree    x is free in B(y. x in y); y is not
  Run from the repository root:
    poly -q --maxheap 2000 --use tests/sml_slices/slice_i_subst_properties.ML </dev/null
**)

val _ = OS.FileSys.chDir "program";
val _ = PolyML.use "mktd1/pedestal/00_preamble.ML";
val _ = PolyML.use "mktd1/pedestal/01_core_ast.ML";
val _ = PolyML.use "mktd1/pedestal/02_globvars.ML";
val _ = PolyML.use "mktd1/pedestal/03_printers.ML";
val _ = PolyML.use "mktd1/pedestal/04_subst.ML";
val _ = PolyML.use "mktd1/pedestal/05_rules.ML";
val _ = PolyML.use "mktd1/pedestal/06_definitions.ML";
val _ = PolyML.use "mktd1/pedestal/07_theorems.ML";
val _ = OS.FileSys.chDir "..";

structure SliceI_SubstProperties =
struct
  val vx = GlobVar.vx
  val vy = GlobVar.vy
  val vz = GlobVar.vz
  val x : Class.Expression = CEVar vx
  val y : Class.Expression = CEVar vy
  val z : Class.Expression = CEVar vz
  fun lo (c: Class.Expression) : Large.Obj.Expression = EInject (HLO (VClass c))
  fun inF a b : Truth.Expression = EInject (HP (TpIn (a, b)))
  fun tyb v body = Fm_TyBound_id (TyBound_id (TyVariable_id (v, TClass), body))
  fun lb v body = (ClassBound v body)
  fun asFm (c: Class.Expression) : Truth.Expression = inF c c   (* puts a class term into a formula *)

  (* binder kinds: given the bound variable and a body, a formula *)
  val binders : (string * (Variable -> Truth.Expression -> Truth.Expression)) list = [
    ("forall", fn v => fn b => Fora (TyVariable_id (v, TClass)) b),
    ("exists", fn v => fn b => Exis (TyVariable_id (v, TClass)) b),
    ("at-most-one", fn v => fn b => EInject (HP (TpBinder ("AtMostOne", tyb v b)))),
    ("exists-unique", fn v => fn b => EInject (HP (TpBinder ("ExistsUnique", tyb v b)))),
    ("comprehension", fn v => fn b => asFm (CKappa (lb v b))),
    ("epsilon", fn v => fn b => asFm (CEps (lb v b))),
    ("iota", fn v => fn b => asFm (CIota (lb v b))),
    ("explicit substitution", fn v => fn b => ESubst (b, lo z, v)),
    ("explicit let", fn v => fn b => ELet (b, lo z, v))
  ]

  fun subst (v: Variable) (t: Class.Expression) (f: Truth.Expression) : Truth.Expression option =
    Truth_Expression_subst (lo t) Nat.zero v f
  fun free (v: Variable) (f: Truth.Expression) : bool =
    Truth.Expression.isFree (isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero) f

  fun cases (name, mk) = [
    (name ^ ": capture refused or avoided",
       fn () =>
         case (subst vx y (mk vy (inF x y)) handle _ => NONE) of
           NONE => true
         | SOME r => free vy r),
    (name ^ ": substitution does not enter a binder of the same variable",
       fn () =>
         case subst vy x (mk vy (inF y x)) of
           NONE => false
         | SOME r => r = mk vy (inF y x)),
    (name ^ ": x := w removes x and introduces w",
       fn () =>
         let val w = CEVar GlobVar.vw in
           case subst vx w (mk vy (inF x y)) of
             NONE => false
           | SOME r => not (free vx r) andalso free GlobVar.vw r
         end),
    (name ^ ": isFree sees x and not the bound y",
       fn () => free vx (mk vy (inF x y)) andalso not (free vy (mk vy (inF x y))))
  ]

  (* All these occurrences print as V. Only four come from the constant Sets. *)
  fun printedScopes () =
    let open PrintOccurrence
        val v = GlobVar.vV
        val body = inF (CEVar v) CSets
        fun bind f = Fora (TyVariable_id (v, TClass)) f
        val formula = And body (bind (And body (And (bind body) body)))
        val marks = ref []
        val saved = !writer
        fun record role spelling =
          (if spelling = "V" then marks := role :: !marks else (); spelling)
        val _ = writer := SOME record
        val _ = (Truth.Expression.dStr dStr_init formula before writer := saved)
                handle e => (writer := saved; raise e)
        val variables = List.filter (fn Named _ => false | _ => true) (List.rev (!marks))
        val constants = List.filter (fn Named (Operator,"Sets",0) => true | _ => false) (!marks)
    in List.length constants = 4 andalso
       (case variables of
          [Free, Declaration outer, Bound first, Declaration inner, Bound second, Bound last] =>
            outer <> inner andalso first = outer andalso last = outer andalso second = inner
        | _ => false)
    end

  (* The condition in this type is the only occurrence of x in the formula. *)
  val conditionalTy = EIf (inF x z, TClass, TSet)
  val nestedTy = hugf (UBinaryProduct (TClass, hugf (UList (addexpr conditionalTy))))
  val annotated = Fora (TyVariable_id (vy, nestedTy)) (inF z z)
  val extra = [
    ("printed V respects shadowing and the universal-class constructor", printedScopes),
    ("a compound binder annotation contributes its free variables",
       fn () => free vx annotated),
    ("substitution refuses a target in a compound binder annotation",
       fn () => subst vx z annotated = NONE),
    ("a disjoint substitution still reaches the quantified body",
       fn () => subst GlobVar.vw x (Exis (TyVariable_id (vy, nestedTy)) (inF (CEVar GlobVar.vw) z))
                = SOME (Exis (TyVariable_id (vy, nestedTy)) (inF x z))),
    ("a binder scopes over its body but leaves its own domain outside",
       fn () => let val binder = TyVariable_id (vx, conditionalTy)
                    val fm = Fora binder (inF x x)
                in Truth.Expression.isFree (isFree_cons [] binder Nat.zero) fm end),
    ("an enclosing class binder shadows x in an inner annotation",
       fn () => let val closed = Fora (TyVariable_id (vx, TClass)) annotated
                in not (free vx closed) andalso subst vx z closed = SOME closed end),
    ("ExisR rejects an unchanged instance when the target occurs in its domain",
       fn () => ((Thm.ExisR (Fm_EQuote annotated) (lo z) vx (Thm.Ident Fau annotated); false)
                 handle excErr msg => msg = "ExisR: " ^ eClassSubst)),
    ("explicit substitution: the value is substituted",
       fn () => case subst vx z (ESubst (inF y y, lo x, vy)) of
                  SOME r => r = ESubst (inF y y, lo z, vy)
                | NONE => false),
    ("explicit let: a free variable of the value is free",
       fn () => free vx (ELet (inF y y, lo x, vy)))
  ]

  fun run () : bool =
    let
      val all = List.concat (List.map cases binders) @ extra
      fun one (name, f) =
        let val ok = (f () handle e => (print ("  exception " ^ exnMessage e ^ "\n"); false)) in
          print ((if ok then "[PASS] " else "[FAIL] ") ^ name ^ "\n"); ok
        end
      val rs = List.map one all
      val passed = List.length (List.filter (fn b => b) rs)
      val _ = print ("slice_i: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length rs) ^ " passed\n")
    in
      passed = List.length rs
    end
end;

val _ = if SliceI_SubstProperties.run () then ()
        else raise Fail "slice_i_subst_properties: assertion failure";
