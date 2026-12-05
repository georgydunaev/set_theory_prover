(* archive/commented_blocks/hilbert_bernays_rules.ML
   Commented-out Hilbert-style rules (A1, A2, B1/B2 = Bernays' rules, A12, A13) of the early
   MKTD1 kernel. Taken from program/newchecker/05_rules.ML at 549775c^ (lines 930-980); removed
   from the kernel by the dead-code cleanup 549775c. Not loaded, not maintained (#8188 option a). *)

(****  used to work
fun A1 (Gamma:Ctx)(A:Truth.Expression)(B:Truth.Expression) : Thm =
  Stmt_Expression Gamma (A-->(B-->A)) (A1_prf l A B);

fun A2 (l:Ctx)(A:Truth.Expression)(B:Truth.Expression)(C:Truth.Expression) : Thm =
  Stmt_Expression l ((A-->(B-->C))-->((A-->B)-->(A-->C))) (A2_prf l A B C);

fun ANegE (l:Ctx)(A:Truth.Expression) : Thm =
  Stmt_Expression l ((Neg A)-->(A-->Bot)) cheat_prf;

fun ANegI (l:Ctx)(A:Truth.Expression) : Thm =
  Stmt_Expression l ((A-->Bot)-->(Neg A)) cheat_prf;

fun NegI (l:Ctx)(d:Thm) : Thm =
  case d of
(*    CERROR s => ERROR s |*)
  ((l,(FImpl (A, Bot))),p) =>
    Stmt_Expression l (Neg A) cheat_prf
  | _ => ERROR "Not an imp to bot."
;

fun Gen (l:Ctx)(x:Huge.Col.Expression(*Type*) Variable) (phi:Truth.Expression) : Thm
  = Stmt_Expression l (Fora x phi) cheat_prf
;

fun B1(l:Ctx)(x:Huge.Col.Expression(*Type*) Variable)(A:Truth.Expression)(B:Truth.Expression):Thm =
  if (Truth.Expression.isFree bovar x A) orelse (disj_list (map (Truth.Expression.isFree [] x) l)) then
    ERROR ("Bernay's rule 1: "^(Variable_toString x)^" is a free variable in A:="^(!Truth_Expression_pp A))
  else
    Stmt_Expression l ((A-->B)-->(A-->(Fora x B))) cheat_prf
;

fun B2(l:Ctx)(x:Variable)(A:Truth.Expression)(B:Truth.Expression):Thm =
  if (Truth.Expression.isFree bovar x B) orelse (disj_list (map (Truth.Expression.isFree [] x) l)) then
    ERROR ("Bernay's rule 2: "^(Variable_toString x)^" is a free variable in B:="^(!Truth_Expression_pp B))
  else
    Stmt_Expression l ((A-->B)-->((Exis x A)-->B)) cheat_prf
;

fun A12 (l:Ctx)(x:Variable)(t:Class.Expression)(A:Truth.Expression):Thm =
  case (Truth_Expression_subst t x A) of
    SOME A' => Stmt_Expression l ((Fora x A)-->A') cheat_prf
  | NONE => ERROR eClassSubst
;

fun A13 (l:Ctx)(x:Variable)(t:Class.Expression)(A:Truth.Expression):Thm =
  case (Truth_Expression_subst t x A) of
   SOME A' => Stmt_Expression l (A'-->(Exis x A)) cheat_prf
  | NONE => ERROR eClassSubst
;
*****)
