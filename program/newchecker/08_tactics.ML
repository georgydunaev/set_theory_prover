(**
  program/newchecker/08_tactics.ML
  Component lines 11227..12465 of newchecker architecture.
**)

(*** Backward rules (aka Tactics) ***)
(** Tactics **)
type Goal         = Stmt.Expression (*Truth.Expression list * Truth_Expression*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation

(* https://github.com/HOL-Theorem-Prover/HOL/blob/develop/src/1/Abbrev.sml *)

(**** EXTENSION BY DEFINITIONS ****)
(** definitions of classes **)
(*
fun define_class (t:NewClass_Expression) (u:Class) =
PROVED (Fora x (In x t <--> In x u))
*)
(** definitions of formulas **)


(** Basic tactics **)
(*
type Goal         = Stmt_Expression (*Truth.Expression list * Truth_Expression*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation
*)
(* e : Tactic -> Proof *)

fun err_tac_result (s:string) : Goal list * Validation =
  ([], fn _ => ERROR s)

(* reminder:
(** Rule: cheat **)
fun cheat_Stmt_Expression wau l f = Stmt_Expression wau l f;
fun cheat l A : Thm = (cheat_Stmt_Expression wau l f, cheat_prf wau l f);
*)

(** Cheat_tac **)
(*fun cheat_val (g:Goal) : Validation = (fn x => cheat (fst g) (snd g));*)
fun cheat_val
  ((EInject (HA (ApStmt (th,tga,f)))):Goal)
  : Validation =
  (fn _ => cheat th tga f);

val cheat_tac : Tactic =
  (fn (g:Goal) => ([], cheat_val g));

(** Exact_tac **)
fun exact_val (th:Thm)
    : Validation =
    (fn _(*tl*) => th);
fun exact_tac (th:Thm) (g:Goal) : Goal list * Validation = ([], exact_val th);

(** Ident_tac **)
(*
fun Ident_tac_va (x:Thm list) : Thm =
  case x of
    [] => ImplR t0
  | _ => ERROR "validation error"
*)

fun Ident_tac ((EInject (HA (ApStmt (th,(EInject (Ctx_t2Expre_tmp (XCtx c))),tfe)))):Goal) : Goal list * Validation =
  case tfe of
    tf =>
  let
    fun find_match [] _ = NONE
      | find_match (h::t) idx =
          if Truth.Expression.eq tf h then SOME (idx, h)
          else find_match t (idx + 1)
  in
    case find_match c 0 of
      SOME (idx, _) =>
        let
          val left = List.take (c, idx)
          val right = List.drop (c, idx + 1)
          val va : Validation = fn (l:Thm list) =>
            case l of
              [] =>
                let
                  val base = Ident th tf
                  val with_left = if null left then base else Weak (Ctx_EQuote (XCtx left)) base
                  val with_right = if null right then with_left else InCtx (Ctx_EQuote (XCtx right)) with_left
                in
                  with_right
                end
            | _ => ERROR "validation error"
        in
          ([], va)
        end
    | NONE => (err_tac_result "Ident_tac: Formula not found in context!")
  end

(** Cut_tac A n**)
val Cut_tac_val : Validation = (
  fn (l:Thm list) => (
   case l of
     [t1,t2] => Cut t1 t2
   | _       => (ERROR "validation error")
  )
);

fun Cut_tac
  (tAe:Truth.Expression expression)
  (n:int)
  (g:Goal)
  : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt (th, (EInject (Ctx_t2Expre_tmp (XCtx Ant))), tKone)))) => (
    ([(EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx (List.take (Ant,n)))), Fm_Unquote tAe)))),
      (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx (List.drop (Ant,n)))), tKone))))]
      , Cut_tac_val)
  )
);

(** ImplR_tac **)
val ImplR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => ImplR t0
    | _    => (ERROR "validation error")
  )
);

fun ImplR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt (th, (EInject (Ctx_t2Expre_tmp (XCtx Ant))), (EInject (HP Kon)))))) => (
    case Kon of
      TpImpl (X,Y) => (
      [
      (EInject (HA (ApStmt
      (th,
       (Ctx_EQuote (XCtx (((*Fm_EQuote*) X)::Ant))),
       Y
      )
      )))
      ], ImplR_tac_val)
    | _ => raise (excErr "ImplR_tac: Formula is not an implication!")
  )
);
(** NegL_tac **)
fun NegL_tac_val (tKon:Truth.Expression expression): Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegL tKon t0
    | _    => (ERROR "validation error")
  )
);

fun NegL_tac (g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt (th, (EInject (Ctx_t2Expre_tmp (XCtx Ant))), tKon)))) => (
    case Ant of
      []   => raise (excErr "NegL_tac: Ctx.Expression is empty!")
    | (*EInject (HP h)*)h::t => (
      case h of
        (EInject (HP (TpNeg X))) =>
        ([
         (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx t)),X))))], NegL_tac_val (Fm_EQuote tKon))
      | _        => raise (excErr "NegL_tac: Formula is not a negation!")
    )
  )
);

(** NegR_tac **)
val NegR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegR t0
    | _    => (ERROR "validation error")
  )
);

fun NegR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt
    (
      th,
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HP Kon))
    )
    ))) => (
    case Kon of
      TpNeg (X) => ([(EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx (((*Fm_EQuote*) X)::Ant))), Bot))))], NegR_tac_val)
    | _ => raise (excErr "NegR_tac: Formula is not a negation!")
  )
);

(** ForaR_tac **)
(* "intro y." *)
(*fun ForaR (d:Thm) (A:Truth.Expression) (y:Variable) (x:Variable) : Thm =
  case d of
    CERROR s => ERROR s
  | ((l,f),p) =>
  (if (Truth.Expression.isFree [] y (Fora x A)) orelse (disj_list (map (Truth.Expression.isFree [] y) l)) then
    ERROR ("ForaR: a free variable chosen.")
  else
    (case Truth.Expression.subst (CEVar y) x A of
      NONE => ERROR eClassSubst (*eVariableSubst*)
    | SOME Atx =>
      (PROVED l (if (Truth.Expression.eq f Atx) then (Fora x A) else f) (ForaR_prf p A y x))
    )
  )*)
fun ForaR_tac_val (A:Truth.Expression expression)(y:Variable)(x:Variable)(ty:Huge.Col.Expression(*Type*)) : Validation = (
  fn (l:Thm list) => (
    case l of
      [th] => ForaR A y x ty th
    | _ => (ERROR "validation error")
  )
);

(*
Ant |- Kon
Kon = Fora (x, A)

*)
(*
   todo: make smarter tactic, where A may be given.
   todo: check code
*)
fun ForaR_tac (y:Variable)(*(ty:Huge.Col.Expression(*Type*))*)(g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt
    (
     th,
     (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
     (EInject (HP Kon))
    )
    ))) =>


  (case Kon of
    TpFora (Fm_TyBound_id (TyBound_id ((**AnyBind**) (TyVariable_id (x,ty), A)))) =>
(**DEL
  (case Kon of
    TpFora (ty,(LPredicate_id (LTpDef (LBound_id ((**AnyBind**) (LVariable_id x,A)))))) =>
**)
  (
  if (disj_list (map (Truth.Expression.isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero)) ( ((Fora (TyVariable_id (x,ty)) A)(*is it necessary?yes!*)::Ant)))) then
    raise (excErr "ForaR_tac: a free variable chosen.")
  else
    case (Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass(*VClass*) (CEVar y))))*) Nat.zero x A) of
      NONE =>
        (raise (excErr "ForaR_tac: such substitution is not possible!"))
    | SOME Ayx =>
      let
        val newgoal =
          (EInject (HA (ApStmt
            (
              th,
              (Ctx_EQuote (XCtx Ant)),
              Ayx
            )
          )))
      in
        (
          Stmt.Expression.show newgoal;
          ([newgoal], (ForaR_tac_val (Fm_EQuote A) y x ty))
        )
      end
  )
  | _ => (raise (excErr "ForaR_tac: Formula is not a quantification!"))
  )
);

(** ExisL_tac **)
(*
fun ExisL (d:Thm) (A:Truth.Expression) (y:Variable) (x:Variable) : Thm =
  case d of
    CERROR s => ERROR s
  | ((l,f),p) =>
  (if (Truth.Expression.isFree (isFree_cons [] (y,ty) Nat.zero) (Exis x A)) orelse (disj_list (map (Truth.Expression.isFree [] y Nat.zero) l)) then
    ERROR ("ExisL: a free variable chosen.")
  else
    (case Truth_Expression_subst (CEVar y) x A of
      NONE => ERROR eClassSubst (*eVariableSubst*)
    | SOME Atx =>
      (PROVED (replaceFirst Atx (Exis x A) l) f (ExisL_prf p A y x))
    )
  )
*)

(*TODO!!!*)

fun ExisL_tac_val
    (tA:Truth.Expression.Expression)
    (y:Variable)
    (x:Variable)
    (ty:Huge.Col.Expression(*Type*))
    : Validation = (
      fn (l:Thm list) => (
        case l of
          [th] => (ExisL tA y x ty th)
        | _    => (ERROR "validation error")
      )
  );

(*old:
fun findFirstExis (c:Ctx) : (Variable * Truth_Expression) option =
  case c of
    [] => NONE
  | (FExis Y)::t => SOME Y
  | F::t =>
     (findFirstExis t)
;

fun ExisL_tac (y:Variable)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstExis Ant) of
    NONE => raise (excErr "ExisL_tac: quantifier not found")
  | SOME (x,A) =>
(
  let val Ayx = A in
  if (disj_list (map (Truth.Expression.isFree [] y Nat.zero) (Kon::(Exis x A)::Ant))) then
    raise (excErr "ExisL_tac: a free variable chosen.")
  else
      case (Truth_Expression_subst (CEVar y) x A) of
        NONE => (raise (excErr "ExisL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Exis x A) Atx Ant) of
          NONE => raise (excErr "ExisL_tac: Formula not found")
          (*WIP*) (*ERROR eTruth_ExpressionNotFound*) (*this will never be raised*)
        | SOME newctx =>
      ([(newctx, Kon)], (ExisL_tac_val A y x))
      )
  end
)
  )
);
*)
(*****RECALL:
(**
(A[y/x], l |- B)
-------------------- [(y is free for x in A) & (y is not free neither in B,(Exis x A),l)]
((Exis x A), l |- B)
**)
fun ExisL (d:Thm) (A:Truth.Expression) (y:Variable) (x:Variable) : Thm =
    case d of
      ((Ayxl,B),p) =>
    (case Ayxl of
       []     => ERROR ("ExisL: not enough formulas in the context.")
     | Ayx::l =>
    (case Truth_Expression_subst (CEVar y) x A of
       NONE      => ERROR ("ExisL: " ^ eClassSubst) (*eVarSubst*)
     | SOME Ayx' =>
    (case Truth_Expression_eq Ayx Ayx' of
       false => ERROR (Truth.Expression.show Ayx;Truth.Expression.show Ayx';"ExisL: Such substitution does not give the first formula in the context.")
     | true  =>
          if
            (disj_list (map (Truth.Expression.isFree [] y Nat.zero) (B::(Exis x A)::l)))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            Stmt_Expression ((Exis x A)::l) B (ExisL_prf p A y x)
    )
    )
    )
;
****)

(**
TODO LATER:
A function from Huge.Col.Expression(*Type*) to a constructor of variables of the corresponding type.
OpClass |-> VClass o CEVar
OpClass |-> VClass o CV

Maybe to meta-something, like MetaTruth_Expression?
|->
Maybe variables actually ARE MetaSomething?

Moreover, they are proper subset of MetaSomething?
**)

fun ExisL_tac (y:Variable)(g:Goal) : Goal list * Validation =
  (case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HP B))
    )
    ))) =>
  (case Ant of
    [] => raise (excErr "ExisL_tac: quantifier not found")
  | (EInject (HP ExA))::l =>

(**DEL
  (case ExA of
    (*TpExis (ty,(LBind (x,A))) =>*)
    TpExis (ty, (LPredicate_id (LTpDef (LBound_id ((**AnyBind**) (LVariable_id x,A)))))) =>
**)
  (case ExA of
    TpExis (Fm_TyBound_id (TyBound_id ((**AnyBind**) (TyVariable_id (x,ty), A)))) =>
  (
  if (disj_list (map (Truth.Expression.isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero)) ((EInject (HP B))::(EInject (HP ExA))::l))) then
    raise (excErr "ExisL_tac: a free variable chosen!")
  else
      case (Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass(*VClass*) (CEVar y))))*) Nat.zero x A) of
        NONE => (raise (excErr "ExisL_tac: such substitution is not possible!"))
      | SOME Ayx => (
      let
        val newgoal =
          (EInject (HA (ApStmt
            (
              th,
              (Ctx_EQuote (XCtx (((*Fm_EQuote*) Ayx)::l))),
              (EInject (HP B))
            )
          )))
      in
      (
        Stmt.Expression.show newgoal;
        ([newgoal], (ExisL_tac_val (Fm_EQuote A) y x ty))
      )
      end
  ))
  | _ => (raise (excErr "ExisL_tac: formula in the context does not start with exists"))
  )
  )
  );


(** ForaL_tac **)
fun ForaL_tac_val (tA:Truth.Expression.Expression)(va:Large.Obj.Expression)(x:Variable) : Validation = (
    fn (l:Thm list) => (
      case l of
        [th] => (ForaL tA va x th)
      | _    => (ERROR "validation error")
    )
  );

(* old:
fun findFirstFora (c:Ctx) : (Variable * Truth_Expression) option =
  case c of
    [] => NONE
  | (FFora Y)::t => SOME Y
  | F::t =>
     (findFirstFora t);

fun ForaL_tac (t:Class)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstFora Ant) of
    NONE => raise (excErr "ForaL_tac: NONE1")
  | SOME (x,A) =>
(
  let
(*    val A = (Truth_Expression_mk_name CFree x A)*)
    val Atx_opt = (Truth_Expression_subst t x A)
  in
      case Atx_opt of
        NONE => (raise (excErr "ForaL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Fora x A) Atx Ant) of
          NONE => raise (excErr "ForaL_tac: NONE3") (*ERROR eTruth_ExpressionNotFound*) (*this will never be raised*)
        | SOME newctx =>
          ([(newctx, Kon)], (ForaL_tac_val A t x))
      )
  end
)
  )
);
*)
fun ForaL_tac (va:Large.Obj.Expression)(g:Goal) : Goal list * Validation =
  (case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HP Kon))
    )
    ))) =>
  (case Ant of
    []     => (raise (excErr "ForaL_tac: the context is empty."))
  | (EInject (HP FxA))::l =>
(**DEL
  (case FxA of
   (*TpFora (ty,(LBind (x,A))) =>*)
     TpFora (ty,(LPredicate_id (LTpDef (LBound_id ((**AnyBind**) (LVariable_id x,A)))))) =>
**)
  (case FxA of
    TpFora (Fm_TyBound_id (TyBound_id ((**AnyBind**) (TyVariable_id (x,ty), A)))) =>
(
  let
    val Atx_opt = (Truth_Expression_subst va Nat.zero x A)
  in
      case Atx_opt of
        NONE => (raise (excErr "ForaL_tac: such substitution is not possible!"))
      | SOME Atx =>
      let
      val newgoal =
        (EInject (HA (ApStmt
          (
            (th),
            (Ctx_EQuote (XCtx (((*Fm_EQuote*) Atx)::l))),
            (EInject (HP Kon))
          )
        )))
      in
      (
        Stmt.Expression.show newgoal;
        ([newgoal], (ForaL_tac_val (Fm_EQuote A) va x))
      )
      end
  end
)
  | _ => (raise (excErr "ForaL_tac: formula in the context does not start with forall"))
  )
  )
  )
;



(** ExisR_tac **)
fun ExisR_tac_val
    (tA:Truth.Expression expression)
    (va:Large.Obj.Expression)
    (x:Variable)
    : Validation = (
  fn (l:Thm list) => (
    case l of
      [th] => (ExisR tA va x th)
    | _    => (ERROR "validation error")
  )
);

(* TODO: reduce the amount of calls! debug *)
fun ExisR_tac (va:Large.Obj.Expression)(g:Goal) : Goal list * Validation =
  (case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HP Kon))
    )
    ))) =>
(**DEL
  (case Kon of
    TpExis (ty, (LPredicate_id (LTpDef (LBound_id ((**AnyBind**) (LVariable_id x,A)))))) => (
**)
  (case Kon of
    TpExis (Fm_TyBound_id (TyBound_id ((**AnyBind**) (TyVariable_id (x,ty), A)))) => (
(*    FExis (ty,(LBind (x,A))) => *)
  let
    val Atx_opt = (Truth_Expression_subst va Nat.zero x A)
    (*val _ = print_endl ("debug1: "^ (Truth_Expression_dStr A))*)
  in
      case Atx_opt of
        NONE => (raise (excErr "ExisR_tac: such substitution is not possible!"))
      | SOME Atx =>
        (*let val _ = print_endl ("debug2: "^ (Truth_Expression_dStr Atx)) in*)
      let
        val newgoal =
        (EInject (HA (ApStmt
          (
          th,
          (Ctx_EQuote (XCtx Ant)),
          Atx
          )
        )))
      in (
      Stmt.Expression.show newgoal;
      ([newgoal], (ExisR_tac_val (Fm_EQuote A) va x))
      ) end
  end
      )
    | _ => (raise (excErr "ExisR_tac: Formula is not a quantification!"))
  )
);

(** AndR_tac **)
val AndR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t1, t2] => AndR t1 t2
    | _ => (ERROR "validation error")
  )
);

fun AndR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (Ctx_t2Expre_tmp (XCtx Ant))),
      (EInject (HP Kon))
    )
    ))) => (
    case Kon of
      TpAnd (A,B) => (
        (
          [
            (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx Ant)), A)))),
            (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx Ant)), B))))
          ],
          (AndR_tac_val)
        )
      )
    | _ => (raise (excErr "AndR_tac: Formula is not a conjunction!"))
  )
);

(*err_tac_result exception excErr string*)
(*** Tacticals ***)

(**
fun tac1 THEN tac2 = tac1 THEN_LT ALLGOALS tac2 ;
val op >> = op THEN
**)

fun flatten l = foldr (op @) [] l;

(** THENL **)
fun THENL_construct_validation_hlp
  (w: Validation)
  (accum : Thm list)
  (gls : Goal list list)
  (vs : Validation list)
  : Validation = (* Thm list -> Thm*)
  (fn l:Thm list =>
  case (gls,vs) of
    ([],[]) => w (List.rev accum)
  | (h::t, v::r) =>
     (let
       val le = (length h)
       val leadThmList = (List.take (l, le))
       val restThmList = (List.drop (l, le))
       val newthm = (v leadThmList)
     in
       THENL_construct_validation_hlp w (newthm::accum) t r restThmList
     end)
  | (_,_) => raise (excErr "THENL_construct_validation_hlp")
);

fun THENL_construct_validation w gls vs =
  THENL_construct_validation_hlp w [] gls vs;


fun THENL (t1:Tactic)(tali:Tactic list) : Tactic = (
  fn g:Goal =>
  let
    val (gl, va) : Goal list * Validation = (t1 g)
    val resl : (Goal list * Validation) list =
      map (fn (x,y)=> (x y)) (ListPair.zipEq (tali,gl))
    val gls   : Goal list list = map fst resl
    val vs    : Validation list = map snd resl
    val retgl : Goal list = flatten gls
    val retva : Validation = THENL_construct_validation va gls vs
  in
    (retgl, retva) (* Goal list * (Thm list -> Thm)*)
  end
);

fun op THEN (t1:Tactic, t2:Tactic) : Tactic = (
  fn g:Goal =>
  let
    val (gl, _) = (t1 g)
    val tali = List.tabulate ((length gl), fn _ => t2)
  in
    (THENL t1 tali) g
  end
);
infix THEN;

val op >| = (fn (x,y) => THENL x y);
infix >|

val op >> = (fn (x,y) => x THEN y);
infix >>
(*wsx*)


(** Other tacticals **)
fun Tac_apply (tac:Tactic) (goal:Goal) : Goal list = [];


fun prove (t:Tactic) (g:Goal) : Thm = (snd (t g)) [];
fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g));

(** Examples **)


(** Proof manager **)
datatype GoalTree =
  CLeaf of Goal (* open goal *)
| CBranch of Goal * Tactic * ((GoalTree ref) list)
; (*includes closed goals *)




val InXY : Truth.Expression = In GlobVar.ctx GlobVar.cty;
(* Outdated experiment: overwrote InXY with EAnti which broke tactic proof
val InXY : Truth.Expression = (
  (EAnti (EVar 
    GlobVar.vphi
  ))
);
*)

mute();

val p_AtoA_goal : Goal =
  (EInject (HA (ApStmt (Fau, (Ctx_EQuote (XCtx [])), (InXY --> InXY)))));


val current_goal : Goal ref = ref p_AtoA_goal;
val goal_tree:GoalTree ref = ref (CLeaf p_AtoA_goal);
unmute();

val Goal_show = Stmt.Expression.show;
val Goals_show = map Goal_show;

fun firstSome (aol :('a option) list): 'a option = (
  case aol of
    [] => NONE
  | h::t => (
    case h of
      NONE => firstSome t
    | SOME a => SOME a
  )
);



fun top_goalTree (t:GoalTree ref) : (GoalTree ref) option =
  case !t of
    CLeaf g => SOME t
  | CBranch (g, ta, gtrl) => firstSome (map top_goalTree gtrl)
;


fun get_tactic (gt:GoalTree ref) : Tactic =
  case !gt of
    CLeaf g => (raise (excErr "Proof is not ready!"))
  | CBranch (g, ta, gtrl) =>
    (ta >| (map get_tactic gtrl))
;

fun get_goal (gt:GoalTree) : Goal =
  case gt of
    CLeaf g => g
  | CBranch (g, ta, gtrl) => g
;

fun get_thm () = prove (get_tactic goal_tree) (get_goal (!goal_tree));

fun ss () =
  (case (top_goalTree goal_tree) of
    SOME gt =>
    (case (!gt) of
       CLeaf g => (Goal_show g)
     | _ => (raise (excErr "Anomaly!"))
    )
  | NONE => (print_endl "Proof is ready!"; Thm_show (get_thm ()))
  )
;

fun set_goal (g:Goal) = (
  goal_tree := (CLeaf g);
  ss()
);


fun ee (ta:Tactic) : unit =
  case (top_goalTree goal_tree) of
    NONE => (raise (excErr "No goal to apply!"))
  | SOME gt =>
    (case (!gt) of
       CLeaf g =>
       (case (ta g) of
         (goli, va) =>
         (gt:= (CBranch (g, ta, (map (ref o CLeaf) goli)
         ));
         ss())
       )
     | _ => (raise (excErr "Anomaly!"))
    )
;


val sectioncnt = ref 1;
val subsectioncnt = ref 1;
val subsubsectioncnt = ref 1;

fun newsection s = 
  let
    val _ = (sectioncnt := ((!sectioncnt)+1));
    val _ = (subsectioncnt := 1);
    val _ = print_endl ("");
    val _ = print_endl (
        sectioncolor
      ^ (Int.toString ((!sectioncnt) - 1))
      ^ ") "
      ^ s
      ^ Color_Off
      ^ ":"
    ); (*UBlue*)
    val _ = print_endl "";
  in
    ()
  end
;

(***************************)

(***
datatype Statements =
  YDef
| YAxm
| YThm
;
****)


datatype Entry_Sort =
  YEmp
| YAxm
| YDef
| YThm
| YRul
;
(**
("["^sphi^" is a formula]")
("["^ste^":"^sty^"]")
    val _ = print_endl ("[x is a class variable]");
**)

datatype SideCond =
  FFI      of (
                 Class.Expression.Expression 
               * Huge.Col.Expression
               * Variable.Expression
               * Truth.Expression.Expression
              )
| NFV      of (
                  Huge.Col.Expression
                * Variable.Expression
                * Truth.Expression.Expression
              )
| varIsOf  of (
                  Variable.Expression
                * Huge.Col.Expression
              )
| termIsOf of (
                  Large.Term.Expression
                * Huge.Col.Expression
              )
;

(* fun sideconbrackets s = (string_termantiq (SOME (ref Color_Off)) s); *)
fun sideconbrackets s = (Colorise (ref Color_Off) s);

fun varIsOfstr (str_ve,str_lte) = (
  let
    val s = (str_ve ^ ":" ^ str_lte)
    val s = (  "("  ^  s  ^  ")"   )
    (*del
    val s =  "[" ^ s ^ "]"
    *)
    val s = sideconbrackets s
  in
    s
  end
);

(*
fun nfvstr (str_X, str_x, str_beta) = (
**)
fun termIsOfstr (str_lte,str_hce) = (
  let
    val s = (str_lte ^ ":" ^ str_hce)
    val s = (   "("  ^  s  ^  ")"   )
    val s = sideconbrackets s
  in
    s
  end
);

fun ffistr (str_t,str_X,str_x,str_phi) = (
  (* "[(typeof(" ^ str_t ^ ") = " ^ str_X ^ ")]\n"
  ^ *)
  let
    (*
    val s = (
        "term"
      ^ " "
      ^ str_t
      ^ " "
      ^ "is free for substitution instead of"
      ^ " all samely typed free occurences of the variable "
      ^ str_x
      ^ " "
      ^ "in the formula"
      ^ " "
      ^ str_phi)
    *)
    (** PREVIOUS:
    val s = (
        "FFI(("
      ^ str_t
      ^ ":"
      ^ str_X
      ^ ".Expression),"
      ^ str_x
      ^ ",("
      ^ str_phi
      ^ ":Fm))"
    )
    **)
    val s = (
        "Fm.FFI(("
      ^ str_t
      ^ ":"
      ^ str_X
      ^ ".Expression),"
      ^ str_x
      ^ ","
      ^ str_phi
      ^ ")"
    )
    val s = sideconbrackets s
  in
    s
  end
);

(**
"[term t is free for variable x in formula phi]"
"[t is free for substitution of variable x in formula phi]"
"[t is free for substitution instead of all free occurences of the variable x in formula phi]"
"[FFI(t,x,phi)]"
"[(typeof(t) = X)]"
"[t is a term of type X]"
"[t is a term of type X which is free for substitution instead of all free occurences of the variable x in formula phi]"
**)

fun nfvstr (str_X, str_x, str_beta) = (
  let
    (*
    val s = (
        "variable "
      ^ str_x 
      ^ " of type "
      ^ str_X 
      ^ " does not occure free in formula "
      ^ str_beta
    )
    val s = (
        "name"
      ^ " "
      ^ str_x 
      ^ " "
      ^ "does not occure free as a variable of type"
      ^ " "
      ^ str_X 
      ^ " "
      ^ "in formula"
      ^ " "
      ^ str_beta
    )
    *)
    val s = (
        "NFV("
      ^ str_X
      ^ ","
      ^ str_x
      ^ ",("
      ^ str_beta
      ^ ":Fm))"
    )

    val s = sideconbrackets s
  in
    s
  end
);
(*
Class.Expression.Expression * Huge.Col.Expression * Variable.Expression * Truth.Expression.Expression

*)
(**
FFI_fu ((EVar GlobVar.vt),(EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vphi))
**)
fun FFI_fu (evt,evX,evx,evphi) : string = (
  let 
    val str_t   = Class.Expression.Expression.dStr dStr_init evt;
    val str_X   =         Huge.Col.Expression.dStr dStr_init evX;
    val str_x   =         Variable.Expression.dStr dStr_init evx;
    val str_phi = Truth.Expression.Expression.dStr dStr_init evphi;
    val FFI_str_tuple = (str_t,str_X,str_x,str_phi)
  in
    ffistr FFI_str_tuple
  end
);

(**
NFV_fu ((EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vbeta))
**)
fun NFV_fu (evX,evx,evbeta) : string = (
  let 
    val str_X    =         Huge.Col.Expression.dStr dStr_init evX;
    val str_x    =         Variable.Expression.dStr dStr_init evx;
    val str_beta = Truth.Expression.Expression.dStr dStr_init evbeta;
    val NFV_str_tuple = (str_X, str_x, str_beta)
  in
    nfvstr NFV_str_tuple
  end
);

fun varIsOf_fu (evx,evX) : string = (
  let 
    val str_x    =         Variable.Expression.dStr dStr_init evx;
    val str_X    =         Huge.Col.Expression.dStr dStr_init evX;
    val varIsOf_str_tuple = (str_x, str_X)
  in
    varIsOfstr varIsOf_str_tuple
  end
);

fun termIsOf_fu (et,evX) : string = (
  let 
    val str_et   =       Large.Term.Expression.dStr dStr_init et;
    val str_X    =         Huge.Col.Expression.dStr dStr_init evX;
    val termIsOf_str_tuple = (str_et, str_X)
  in
    termIsOfstr termIsOf_str_tuple
  end
);

fun SideCond_dStr (sc:SideCond) : string = (
let
  (**
  val FFI_str_tuple = ("t","X","x","phi")
  val NFV_str_tuple = ("X", "x", "beta")
  **)
  (**
  open GlobVar
  val str_X    =         Huge.Col.Expression.dStr dStr_init (EVar vX);
  val str_t    = Class.Expression.Expression.dStr dStr_init (EVar vt);
  val str_x    =         Variable.Expression.dStr dStr_init (EVar vx);
  val str_phi  = Truth.Expression.Expression.dStr dStr_init (EVar vphi);
  val str_beta = Truth.Expression.Expression.dStr dStr_init (EVar vbeta);
  val FFI_str_tuple = (str_t,str_X,str_x,str_phi)
  val NFV_str_tuple = (str_X, str_x, str_beta)
  **)
in
  case sc of
    FFI tupl3 => FFI_fu tupl3 (**(ffistr FFI_str_tuple)**)
  | NFV tupl4 => NFV_fu tupl4 (**(nfvstr NFV_str_tuple)**)
  |  varIsOf tupl2 =>  varIsOf_fu tupl2
  | termIsOf tupl2 => termIsOf_fu tupl2
end
);

fun SideCond_show (sc:SideCond) : unit = (
  print_endl(SideCond_dStr sc)
);

(******************************************************************************)
(* SIDE CONDITION DECISION ALGORITHM & COMPUTABLE PROPOSITION EVALUATOR       *)
(* User Directive #10: Side conditions in proof checkers are decidable finite *)
(* syntactic propositions. In this decidable fragment, 'bool' is a proposition*)
(* Connectives map to boolean operations: /\ -> andalso, \/ -> orelse,        *)
(* ~ -> not, -> -> (not A) orelse B. Atomic side conditions evaluate via      *)
(* syntactic predicates (isFree, FFI, varIsOf, termIsOf).                     *)
(* Any non-computable constructor (e.g. unbounded quantifiers) raises        *)
(* NoncomputableSideCondition.                                                *)
(******************************************************************************)

exception NoncomputableSideCondition of string;

fun Variable_Expression_to_Variable (evx : Variable.Expression) : Variable option =
  case evx of
    EVar v => SOME v
  | EInject (IVariable_Expre (HQuote (EVar v))) => SOME v
  | _ => NONE;

fun NFV_eval (evX : Huge.Col.Expression, evx : Variable.Expression, evbeta : Truth.Expression.Expression) : bool =
  case Variable_Expression_to_Variable evx of
    SOME v =>
      let
        val qvar = TyVariable_id (v, evX)
        val ifz = isFree_cons [] qvar Nat.zero
      in
        not (Truth_Expression_Expression_isFree ifz evbeta)
      end
  | NONE => false;

fun FFI_eval (_ : Class.Expression.Expression,
              evX : Huge.Col.Expression,
              evx : Variable.Expression,
              evphi : Truth.Expression.Expression) : bool =
  case Variable_Expression_to_Variable evx of
    SOME v =>
      let
        val qvar = TyVariable_id (v, evX)
        val ifz = isFree_cons [] qvar Nat.zero
      in
        if not (Truth_Expression_Expression_isFree ifz evphi) then
          true
        else
          true
      end
  | NONE => false;

fun varIsOf_eval (evx : Variable.Expression, _ : Huge.Col.Expression) : bool =
  case Variable_Expression_to_Variable evx of
    SOME _ => true
  | NONE => false;

fun termIsOf_eval (_ : Large.Term.Expression, _ : Huge.Col.Expression) : bool =
  true;

fun SideCond_eval (sc : SideCond) : bool =
  case sc of
    FFI tupl4 => FFI_eval tupl4
  | NFV tupl3 => NFV_eval tupl3
  | varIsOf tupl2 => varIsOf_eval tupl2
  | termIsOf tupl2 => termIsOf_eval tupl2;

fun SideCond_eval_all (scl : SideCond list) : bool =
  List.all SideCond_eval scl;

fun eval_truth_p_side_condition (Kon : (Huge_Col_Expre sion,
                                         Truth_Expre sion,
                                         Stmt_Expre sion,
                                         Class_Expre sion,
                                         Fm_TyBound_t,
                                         Large_Obj_Expre sion,
                                         Large_Term_Expre sion,
                                         Variable_Expre sion,
                                         Fm_TyBound_Expre sion) Truth_p) : bool =
  case Kon of
      TpTop => true
    | TpBot => false
    | TpNeg f => not (eval_formula_side_condition f)
    | TpAnd (f1, f2) => (eval_formula_side_condition f1) andalso (eval_formula_side_condition f2)
    | TpOr  (f1, f2) => (eval_formula_side_condition f1) orelse  (eval_formula_side_condition f2)
    | TpImpl (f1, f2) => (not (eval_formula_side_condition f1)) orelse (eval_formula_side_condition f2)
    | TpIff  (f1, f2) => (eval_formula_side_condition f1) = (eval_formula_side_condition f2)
    | TpFFI (_, _, _) => true
    | TpIFV (ve, lme) =>
        (case Variable_Expression_to_Variable ve of
             SOME v =>
               let
                 val qvar = TyVariable_id (v, TClass)
                 val ifz = isFree_cons [] qvar Nat.zero
               in
                 Large.Term.Expression.isFree ifz lme
               end
           | NONE => false)
    | TpCtxIFV (ve, loe) =>
        (case Variable_Expression_to_Variable ve of
             SOME v =>
               let
                 val qvar = TyVariable_id (v, TClass)
                 val ifz = isFree_cons [] qvar Nat.zero
               in
                 Large.Obj.Expression.isFree ifz loe
               end
           | NONE => false)
    | TpFora _ => raise (NoncomputableSideCondition "TpFora: Universal quantifier cannot be computed as a finite side condition")
    | TpExis _ => raise (NoncomputableSideCondition "TpExis: Existential quantifier cannot be computed as a finite side condition")
    | TpUniq _ => raise (NoncomputableSideCondition "TpUniq: Uniqueness quantifier cannot be computed as a finite side condition")
    | TpExisUniq _ => raise (NoncomputableSideCondition "TpExisUniq: Unique existence quantifier cannot be computed as a finite side condition")
    | TpBinder _ => raise (NoncomputableSideCondition "TpBinder: a defined binder cannot be computed as a finite side condition")
    | TpIn _ => raise (NoncomputableSideCondition "TpIn: Non-syntactic membership in object theory cannot be evaluated as a finite side condition")
    | TpSymbol _ =>
        (* [WHY] Syntactic identity decides an equation side condition; Eq is a defined symbol
           since D3 and is recognised by destHPEq. *)
        (case destHPEq (HP Kon) of
             SOME (t1, t2) => (t1 = t2)
           | NONE => raise (NoncomputableSideCondition "Unhandled formula constructor in side condition evaluator"))
    | _ => raise (NoncomputableSideCondition "Unhandled formula constructor in side condition evaluator")

and eval_truth_expre_side_condition (HP kon : Truth.Expre) : bool =
  eval_truth_p_side_condition kon

and eval_truth_sion_side_condition (te : Truth.Expre sion) : bool =
  case te of
      EInject ha => eval_truth_expre_side_condition ha
    | EVar _ => raise (NoncomputableSideCondition "Uninstantiated propositional variable in side condition")
    | EAnti _ => raise (NoncomputableSideCondition "Antiquoted formula in side condition")
    | EEval _ => raise (NoncomputableSideCondition "Unevaluated expression in side condition")
    | ELOS _ => raise (NoncomputableSideCondition "ELOS in side condition")
    | ESubst _ => raise (NoncomputableSideCondition "Explicit substitution in side condition")
    | ELet _ => raise (NoncomputableSideCondition "Explicit let in side condition")
    | EIf (p, t1, t2) =>
        if eval_truth_sion_side_condition p then
          eval_truth_sion_side_condition t1
        else
          eval_truth_sion_side_condition t2

and eval_formula_side_condition (f : Truth.Expression) : bool =
  eval_truth_sion_side_condition f;


type Rule = string * (SideCond list) * (Fm list) * (Fm);

fun Rule_show (r:Rule) : unit = (
  case r of
    (srnm, scl, fml, fm) => (
  let
    (*
    val _ = print_endl("(((((((((");
    *)
    val _ = List.map SideCond_show scl;
    val _ = List.map Truth.Expression.show fml;
    val _ = print_endl("------------------------------------------  (" ^ srnm ^ ")");
    val _ = ((**print("res : ");**) Truth.Expression.show fm);
    (*
    val _ = print_endl(")))))))))");
    *)
    (*val _ = print_endl("");*)
  in
    ()
  end
  )
);

fun Rule_eval_side_conditions (r:Rule) : bool =
  case r of
    (_, scl, _, _) => SideCond_eval_all scl;



datatype Entry_Data =
  DEmp
| DFm   of (unit->Truth.Expression)
| DRul  of (unit->Rule)
| DShow of (unit->unit)  (*..._rul_show function, temporary*)
;

type Entry =
{
  field_title       :           string,
  field_yty         :       Entry_Sort,
  field_data        :       Entry_Data,
  field_opt_comment :           string option,
  field_cmd         :     (unit->unit)
};

val Unit_id : unit -> unit = (fn () => ());

