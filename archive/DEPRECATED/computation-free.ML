(** \208\190\208\186\208\176\208\183\208\176\208\187\208\190\209\129\209\140: \208\188\208\181\209\130\208\176\209\130\208\181\208\190\209\128\208\184\209\143 \208\189\208\181 \208\189\209\131\208\182\208\189\208\176!
\208\188\208\181\209\130\208\176\209\130\208\181\208\190\209\128\208\181\209\130\208\184\208\181\209\129\208\186\208\184\208\181 \209\131\209\130\208\178\208\181\209\128\208\182\208\180\208\181\208\189\208\184\209\143 \208\180\208\190\208\186\208\176\208\183\209\139\208\178\208\176\209\142\209\130\209\129\209\143 \208\187\208\184\208\177\208\190 \208\178 \208\188\208\190\208\180\208\181\208\187\208\181, \208\187\208\184\208\177\208\190 \208\180\208\187\209\143 \208\188\208\190\208\186\208\176
 **)
(**
Supernew goal:
1) no computations at all, only symbols.  WRONG GOAL!!
2) metatheoretic statements are part of object theory. WRONG GOAL!!!
**)
(**
\208\157\208\190\208\178\208\176\209\143 \209\134\208\181\208\187\209\140 -- \208\183\208\176\208\191\208\184\209\129\209\139\208\178\208\176\209\130\209\140 \209\132\208\190\209\128\208\188\209\131\208\187\208\184\209\128\208\190\208\178\208\186\208\184 \209\130\208\181\208\190\209\128\208\181\208\188.
**)
(***
This is an implementation of Morse-Kelley set theory.
Author: Georgy Dunaev
***)
fun print_endl s = print (s^"\n");

(* PolyML Installation:
# too old, do not 
sudo apt install polyml
sudo apt install libpolyml-dev

#
./configure --prefix=/usr
make
sudo make install
*)

(* Use first:
polyc computation-free.ML
polyc computation-free.ML ; ./a.out
sed -i 's/[[:blank:]]*$//' checker.ML

polyc computation-free.ML & ./a.out
rlwrap poly --use checker.ML
polyc computation-free.ML && (./a.out | xargs echo -e)

https://bugs.debian.org/cgi-bin/bugreport.cgi?bug=1007974
*)

open IO
open TextIO
(*open TextStreamIO*)

exception exc of string
(*
exception WIP
exception NoProof
exception excErr of string
*)
(** Error strings **)
val eTermSubst = "Variables in the term are bounded by a quantifier."
val eFmNotFound = "Formula not found in ctx."
val eBadSimSubst = "Bad simultaneous substitution."
(** Datatypes **)

(*** FORMATION ***)
datatype Variable =
  name of string

fun Variable_eq (v1:Variable) (v2:Variable) : bool = (v1=v2)

datatype FuncSymb =
  fsnmvl of string * int


datatype Term =
  CV of Variable
| Cc
  (*
    just arbitrary constant from the signature
    It may be a choice function.
  *)
| CFS of (Variable * (Restr list))
| CTFV of (Term * (Variable list)) (*term with free variables, non-essential*) 
| CTSS of (Term * (Restr list)) (*term with simultaneous substitution, non-essential*)

| CClass of (Variable * Fm)
(* It will be defined later via definitions mechanism.
No. It will be independent syntatic sugar. (because then will need to give up iota operator for proper classes, for example)
(*| CEps  of (Variable * Fm)*)
(*| CIota of (Variable * Fm  )*)
(*| CLam  of (Variable * Term)*)   (* legal term, since classes are considered *)
*)
(* Goedel numbers(#) of Variables, Terms, Formulas (they are not calculated)*)
| CGV of Variable
| CGT of Term
| CGF of Fm
and
Restr =
  CSubst of Variable * Term
and
Fm =
  CIn    of (Term * Term)
| CEq    of (Term * Term)
| CBot
| CTop
| CNeg   of (Fm)
| CImpl  of (Fm * Fm)
| CAnd   of (Fm * Fm)
| COr    of (Fm * Fm)
| CFora  of (Variable * Fm)
| CExis  of (Variable * Fm)
(* DON'T DO IT, MAKE A SIMPLE THEORY
| CFFV   of (Fm * (Variable list)) (* free variables of formula are indeed free *)
| CFSS   of (Fm * (Restr list)) (* simultaneous substitution is possible *)
*)
(*
| CPS    of (Variable * (Restr list)) (*Predicate Symbols for
 formulas with fixed finite amount of variables*)
| CRF of Variable * (Restr list) (* restricted by substitutions formulas *)
*)
(* Good:
| CExists of Term
| CUnique of Term
*)
(* DON'T DO IT, MAKE A SIMPLE THEORY
| CFFI  of (Term * Variable * Fm)
| CTSSOK  of (Term * (Restr list))
| CFSSOK  of (Fm * (Restr list))
*)
;

fun FS v li = CFS (v, li);
fun var (sna:string) : Term = FS (name sna) [];

(** fun PS v li = CPS (v, li); 
fun RF v l = CRF (v,l); **)
(* TEMPORARY DEFS BEGIN *)
(* fun Eps v f = CEps (v,f) *)
fun Class v f = CClass (v,f);
(* TEMPORARY DEFS END *)
fun Term_eq (t1:Term) (t2:Term) : bool = (t1=t2);
fun Fm_eq (F1:Fm) (F2:Fm) : bool = (F1 = F2);
fun Restr_toTerm r = case r of CSubst (v,t) => t;

(*val None = CNone;*)
(*val Any  = CAny ;*)

val Bot = CBot;
val Top = CTop;
fun Neg f = CNeg f;
fun In t1 t2 = CIn (t1, t2);
fun Eq t1 t2 = CEq (t1, t2);
fun Impl t1 t2 = CImpl (t1, t2);
fun And t1 t2 = CAnd (t1, t2);
fun Or t1 t2 = COr (t1, t2);

infix -->
val op --> = CImpl

infix /\
val op /\ = CAnd

infix \/
val op \/ = COr

fun Fora  v f = CFora  (v, f)
fun Exis  v f = CExis  (v, f)
fun Class v f = CClass (v, f)



type Ctx  = Fm list (* Context *)
type Stmt = Ctx * Fm (* Statement *)

(* it will be more Hilbert style *)
(* also proof-irrelevant *)

(* these are minimalistic instructions what to do with stack of statements *)
(* GIVEN |- OBTAINED *)
(* Obtained thinga are added to given *)
(* Forward proof with minimal given information *)
datatype Step =
  CCheat_stp of Fm(*P*) (*: P*)

| CAssume_stp of Fm(*P*) (*  [it creates a local context(not a "copy of"!), and stacks one more P to the new context] *) 
(*  CTAKE_stp of Fm(*P*) (*  (P in C) ==> (C |- P) *)  useless, since we fill context with P already *)
(**  CDEDUCT_stp of Fm(*P*) (*  [it takes one ??? Need to take all of consequences with it...] 
[it recalls state Cold before assumtion... and if the last proven fact is B, then Cold |- (P -> B) ]
*)**)
(**
| CCLOSE_stp of Fm list(*l*) (* It closes the last assumption, retrieving to the previous layer only those which are listed in l (with prefix (P->...), where P is the last assumption). 
Note: assumptions may have the same formula!
Maybe contexts should be closed LILO? 
(*It looks right, but may not be necessary: lets consider new variant:
  Then there is no way to avoid storing whole context.
  And it provokes bad proving technics, non-canonical.
  And it forces to distinguish different assumtion, make a label.
*) So LILO. It will save space, by the link [asm1(facts), asm2(facts), asm3(facts)]
OKKKKK
It can retrieve P from the list of assumptions. (list of assumptions and lists of facts; antecedents and consequents)
It can add (P->...) to every consequent. But usually we need only one, the last one.
*)
**)
| CDed_stp
(*START FROM HERE*)
| CTop_stp (* T *)
| CA0_stp of Variable (*: \exists x: T *)
(*
| CA1_stp of Fm(*A*) * Fm(*B*) (*: (A \to (B\to A)) *)
| CA2_stp of Fm(*A*) * Fm(*B*) * Fm(*C*) (*: (A \to (B \to C)) \to ((A \to B) \to (A \to C)) *)
*)
| CMP_stp of Fm(*A*) * Fm(*B*)  (* { A -> B ,  A } |- B *)
(*
| CIdent_stp of Fm
| CCut_stp of Prf * Prf
*)
| CAndE1_stp of Fm(*A*) * Fm(*B*)  (* A /\ B |- A *)
| CAndE2_stp of Fm(*A*) * Fm(*B*)  (* A /\ B |- B *)
| CAndI_stp of Fm(*A*) * Fm(*B*)  (*A, B |- A /\ B*)

| COrI1_stp of Fm(*A*) * Fm(*B*)  (*A |- A \/ B*)
| COrIR_stp of Fm(*A*) * Fm(*B*)  (*B |- A \/ B*)
| COrE_stp of Fm(*A*) * Fm(*B*) * Fm(*C*) 
 (*(A -> C), (B -> C), (A\/B) |- C *)
(*
| CImplE_stp of Prf * Prf (*MP*)
| CImplI_stp of Fm(*A*) * Fm(*B*)  (* may cause error, like "no A in ctx" *)
*)
| CExfalso_stp  of Fm(*A*) (* Bot |- A *)
| CNegE_stp of Fm(*A*) (* (\neg A), A |- Bot *)
| CNegI_stp of Fm(*A*) (* (A -> Bot) |- \neg A*)
(*old: A |- Bot ==> |- \neg A*)

| CForaI_stp of Variable * Fm
(*??? (no x free in C),  A ==> \forall x : A 
\208\189\208\176\209\129\209\130\208\190\209\143\209\137\208\176\209\143 \208\191\209\128\208\190\208\177\208\187\208\181\208\188\208\176 \208\178 \209\130\208\190\208\188, \209\135\209\130\208\190 \208\178\209\129\208\181 \209\132\208\190\209\128\208\188\209\131\208\187\209\139 \208\186\208\190\208\189\209\130\208\181\208\186\209\129\209\130\208\176 \208\190\208\186\208\176\208\182\209\131\209\130\209\129\209\143 \208\190\209\130\208\191\209\128\208\176\208\178\208\187\208\181\208\189\209\139 \208\189\208\176 \208\191\209\128\208\190\208\191\208\190\208\183\208\184\209\134\208\184\208\190\208\189\208\176\208\187\209\140\208\189\209\131\209\142 \208\191\209\128\208\190\208\178\208\181\209\128\208\186\209\131
\208\144 \209\135\209\130\208\190 \208\181\209\129\208\187\208\184 \208\191\209\139\209\130\208\176\209\130\209\140\209\129\209\143 \209\135\208\181\208\186\208\176\209\130\209\140 \208\178\209\129\208\181, \208\176 \208\190\209\130\208\191\209\128\208\176\208\178\208\187\209\143\209\130\209\140 \209\130\208\190\208\187\209\140\208\186\208\190 \209\130\208\181, \208\186\208\190\209\130\208\190\209\128\209\139\208\181 \208\189\208\181 \209\135\208\181\208\186\208\176\209\142\209\130\209\129\209\143?
\208\162\208\190\208\179\208\180\208\176 \209\128\208\181\208\183\209\131\208\187\209\140\209\130\208\176\209\130 \208\183\208\176\208\178\208\184\209\129\208\184\209\130 \208\190\209\130 \208\178\208\181\209\128\209\129\208\184\208\184 \208\191\209\128\209\131\209\132\208\176\209\129\209\129\208\184\209\129\209\130\208\176\208\189\209\130\208\176.
\208\184/\208\184\208\187\208\184 \208\190\209\130 \208\191\208\190\208\180\208\186\208\187\209\142\209\135\209\145\208\189\208\189\209\139\209\133 \208\190\209\128\208\176\208\186\209\131\208\187\208\190\208\178.
\208\156.\208\177. \208\189\208\181 \208\189\208\176\208\180\208\190 \208\178\209\129\208\181 \209\132\208\176\208\186\209\130\209\139 \209\135\208\181\208\186\208\176\209\130\209\140, \208\176 \209\130\208\190\208\187\209\140\208\186\208\190 \208\176\209\129\209\129\208\176\208\188\208\191\209\136\208\181\208\189\209\139?
\208\157\208\181, \208\178 \209\129\208\187\209\131\209\135\208\176\208\181 \209\132\208\190\209\128\208\188\209\131\208\187\209\139 \209\129\209\131\209\137\208\181\209\129\209\130\208\178\208\190\208\178\208\176\208\189\208\184\209\143 \209\135\208\181\208\179\208\190-\209\130\208\190 \209\129\208\187\208\181\208\178\208\176, \209\130\208\190\208\179\208\180\208\176 \208\177\209\131\208\180\209\131\209\130 \208\189\208\176\209\129\208\187\208\176\208\184\208\178\208\176\209\130\209\140\209\129\209\143 \208\189\208\190\208\178\209\139\208\181 \209\129\208\178\208\190\208\185\209\129\209\130\208\178\208\176 \208\189\208\176 \209\130\209\131 \208\182\208\181 \208\191\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\131\209\142.
\208\145\209\131\208\180\209\131 \209\130\208\190\208\179\208\180\208\176 \208\184\209\129\209\133\208\190\208\180\208\184\209\130\209\140 \208\184\208\183 \208\191\209\128\208\181\208\180\208\191\208\190\208\187\208\190\208\182\208\181\208\189\208\184\209\143, \209\135\209\130\208\190 \208\188\208\181\209\130\208\176\209\130\208\181\208\190\209\128\208\181\209\130\208\184\209\135\208\181\209\129\208\186\208\184\208\181 \209\132\208\190\209\128\208\188\209\131\208\187\209\139 \209\128\208\181\208\180\208\186\208\184.

\208\149\209\129\208\187\208\184 \208\191\209\128\208\181\208\180\208\184\208\186\208\176\209\130(\208\189\208\176\208\191\209\128\208\184\208\188\208\181\209\128, "\209\129\208\178\208\190\208\177\208\190\208\180\208\189\208\176 \208\180\208\187\209\143 \208\191\208\190\208\180\209\129\209\130\208\176\208\189\208\190\208\178\208\186\208\184", "\209\129\208\178\208\190\208\177\208\190\208\180\208\189\208\176 \208\178" ) \208\189\208\181 \208\188\208\190\208\182\208\181\209\130 \208\177\209\139\209\130\209\140 \208\191\208\190\209\129\209\135\208\184\209\130\208\176\208\189 \208\189\208\176 \209\132\208\190\209\128\208\188\209\131\208\187\208\181, \209\130\208\190 \209\129\208\190\209\133\209\128\208\176\208\189\209\143\209\142\209\130\209\129\209\143 \208\189\208\181 \208\191\208\190\208\180\208\183\208\176\208\180\208\176\209\135\208\184, \208\176 \208\178\209\129\209\143 \208\184\209\129\209\133\208\190\208\180\208\189\208\176\209\143 \209\132\208\190\209\128\208\188\209\131\208\187\208\176.

\208\159\208\190\209\141\209\130\208\190\208\188\209\131 \209\132\208\190\209\128\208\188\209\131\208\187\209\140\208\189\209\139\208\181 \208\191\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\139\208\181 -- \208\186\209\128\208\176\208\185\208\189\208\181 \209\128\208\181\208\180\208\186\208\190 \208\184\209\129\208\191\208\190\208\187\209\140\208\183\209\131\208\185(\209\130\208\190\208\187\209\140\208\186\208\190 \208\180\208\187\209\143 \208\188\208\181\209\130\208\176\209\130\208\181\208\190\209\128\208\181\208\188 \209\130\208\184\208\191\208\176 \208\147\209\145\208\180\208\181\208\187\209\143), \208\176 \208\184\209\129\208\191\208\190\208\187\209\140\208\183\209\131\208\185 \208\178 \208\190\209\129\208\189\208\190\208\178\208\189\208\190\208\188 \208\188\208\189\208\190\208\182\208\181\209\129\209\130\208\178\208\181\208\189\208\189\209\139\208\181.
\208\145\208\181\208\183 \208\189\209\131\208\182\208\180\209\139 \208\189\208\181 \208\178\208\178\208\190\208\180\208\184 \208\184 \208\189\208\181 \208\184\209\129\208\191\208\190\208\187\209\140\208\183\209\131\208\185 \208\191\209\128\208\181\208\180\208\184\208\186\208\176\209\130\208\189\209\139\208\181 \208\184 \209\132\208\190\209\128\208\188\209\131\208\187\209\140\208\189\209\139\208\181 \208\191\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\139\208\181.
\208\156\208\190\208\182\208\189\208\190 \208\187\208\184 \208\177\208\181\208\183 \208\189\208\184\209\133 \209\129\208\190\208\178\209\129\208\181\208\188?
\208\162\208\190 \208\181\209\129\209\130\209\140, \208\180\208\190\208\191\209\131\209\129\209\130\208\184\208\188, \208\181\209\129\208\187\208\184 \208\180\208\190\208\186\208\176\208\183\209\139\208\178\208\176\208\181\209\130\209\129\209\143 \209\130\208\181\208\190\209\128\208\181\208\188\208\176 \208\147\209\145\208\180\208\181\208\187\209\143, \209\130\208\190 \208\191\209\131\209\129\209\130\209\140 \208\178 \208\189\208\181\208\185 \208\190\208\191\209\128\208\181\208\180\208\181\208\187\209\143\209\142\209\130, \209\135\209\130\208\190 \209\130\208\176\208\186\208\190\208\181 \209\132\208\190\209\128\208\188\209\131\208\187\208\176 \208\184 \209\130.\208\180.
\208\162\208\190\208\179\208\180\208\176 \208\177\208\190\208\186\208\190\208\178\209\139\208\181 \209\131\209\129\208\187\208\190\208\178\208\184\209\143 -- \208\178\209\139\209\135\208\184\209\129\208\187\208\184\208\188\209\139.

!!!!

\208\158\209\130\209\129\209\131\209\130\209\129\208\178\208\184\208\181 \208\191\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\139\209\133 \208\191\208\190 \209\132\208\190\209\128\208\188\209\131\208\187\208\176\208\188, \209\132\209\131\208\189\208\186\209\134\208\184\208\190\208\189\208\176\208\187\209\140\208\189\209\139\208\188 \209\129\208\184\208\188\208\178\208\190\208\187\208\176\208\188 \209\131\208\177\208\184\208\178\208\176\208\181\209\130 \208\187\208\184 \208\178\208\190\208\183\208\188\208\190\208\182\208\189\208\190\209\129\209\130\209\140 \208\180\208\190\208\186\208\176\208\183\209\139\208\178\208\176\209\130\209\140 \209\135\209\130\208\190-\209\130\208\190 \208\191\209\128\208\190 \208\176\208\186\209\129\208\184\208\190\208\188\209\139?
\208\146\209\128\208\190\208\180\208\181 \208\189\208\181\209\130, \209\130\208\176\208\186 \208\186\208\176\208\186 \208\190\209\129\208\189\208\190\208\178\208\189\209\139\208\181 \208\190\208\177\209\138\208\181\208\186\209\130\209\139 -- \209\141\209\130\208\190 \208\186\208\187\208\176\209\129\209\129\209\139!!!
(\209\129\208\188 \208\188\208\190\208\185 pdf)

*)
(*problem: assume A:=Bot. Then it is easy to show (no x free in C) by exfalso.
Then "\forall x : Bot" is proven, but it is okey, since Bot was already there. 
*)
(* (no x free in C), (C |- A) ==> C |- \forall x : A *)
| CForaE_stp of Fm * Term * Variable
(*(T#t free for V#x in #A), (\forall x : A) |- A[t/x]  *)

(*old: (t free for x in A), (C |- (\forall x : A) ) ==> C |- A[t/x]  *)
(*"(#(\forall x : [A]) in C) )" is a case of "C |-(\forall x : [A])"*)

| CExisI_stp of Fm * Term * Variable
(*(t free for x in [A]), A[t/x] |- (\exists x : [A]) *)
(*old:() |- (t free for x in [A]), C |- A[t/x] ==> (C |- (\exists x : [A]) )  *)
(*old: (t free for x in [A]), C |- A[t/x] ==> (C |- (\exists x : [A]) )  *)
| CExisE_stp of Variable * Fm 
(* (no x' free in C), (x' free for x in A), (\exists x : A)  |-  A[x'/x] *)

(*old: (no x free in C), (C |- \exists x : A), (C, A |- B)  ==> (C |- B) *)

(*
| CForaL_stp of Prf * Fm * Term * Variable
| CExisR_stp of Prf * Fm * Term * Variable
| CForaR_stp of Prf * Fm * Variable * Variable
| CExisL_stp of Prf * Fm * Variable * Variable
*)
;

datatype MarkedFm = 
  Premise of Fm
| Assumed of Fm
| Derived of Fm
| Cheated of Fm

(** Now, let's implement functions which correspond to constructors of the Step type **)
(*functions for new formula production: *)
fun Cheat_exe (f:Fm) = Cheated f;
fun Assume_exe (f:Fm) = Assumed f;
val Ded_exe = Derived Top; (* here we just need to produce any formula *)
(* For the rest it should be "Derived ..." *)
val CTop_exe = Derived Top;
fun A0_exe (v:Variable) = Derived (Exis v Top);
fun MP_exe (A:Fm) (B:Fm) = Derived B;

fun CAndE1_exe (A:Fm) (B:Fm) = Derived A;  (* A /\ B |- A *)
fun CAndE2_exe (A:Fm) (B:Fm) = Derived B;  (* A /\ B |- B *)
fun CAndI_exe (A:Fm) (B:Fm) = Derived (And A B);  (*A, B |- A /\ B*)

fun COrI1_exe (A:Fm) (B:Fm) = Derived (Or A B); (*A |- A \/ B*)
fun COrIR_exe (A:Fm) (B:Fm) = Derived (Or A B);  (*B |- A \/ B*)
fun COrE_exe (A:Fm) (B:Fm) (C:Fm) = Derived C; 
 (*(A -> C), (B -> C), (A\/B) |- C *)
fun CExfalso_exe (A:Fm) = Derived A; (* Bot |- A *)
fun CNegE_exe (A:Fm) = Derived Bot; (* (\neg A), A |- Bot *)
fun CNegI_exe (A:Fm) = Derived (Neg A); (* (A -> Bot) |- \neg A*)
fun CForaI_exe (v:Variable) (A:Fm) = Derived (Fora v A);
(* (no x free in C), (C |- A) ==> C |- \forall x : A *)
fun CForaE_exe (A:Fm) (t:Term) (v:Variable) = Derived (CFSS (A,[CSubst (v,t)])); 
(*(t free for x in A), (\forall x : A) |- A[t/x]  *)
fun CExisI_exe (A:Fm) (t:Term) (v:Variable) = Derived (Exis v A);
(*(t free for x in [A]), A[t/x] |- (\exists x : [A]) *)
fun CExisE_exe (v:Variable) (A:Fm) = Derived A; (*TODO*)
(* (no x free in C), (\exists x : A)  |-  A *)

(*... *)

(*
For each new assumption, the amount of derived formulas is extended.
So we need to be able previous formulas.
But as soon as assumption is closed, it is substituted with just one formula, that was obtained.
*)

(* So either somehow like this:

datatype ProofState = 
| Step of ProofStep * ProofState

or just deleting previous steps until meet the assumtion step! (good!)
*)



fun unmark (mf:MarkedFm) : Fm =
case mf of
  Premise f => f
| Assumed f => f
| Derived f => f
| Cheated f => f

type Story = MarkedFm list

fun execute (s:Step) : MarkedFm =
  case s of
    CCheat_stp  f => Cheat_exe f
  | CAssume_stp f => Assume_exe f
  | CDed_stp      => Ded_exe
  | _             => Derived Top

(* delete until you meet assumption *)
fun delete_until_assumption (c:Story) : Fm * Story =
case c of
  [] => raise(exc "bad proof1")
| he::ta =>
(case he of
  Assumed f => (f,ta)
| _ => (delete_until_assumption ta)
)

fun rem_n_del (s:Story) : Fm*(Fm*Story) =
case s of
  []     => (raise(exc "bad proof2"))
| he::ta => ((unmark he),delete_until_assumption s)

 
fun check(s:Story)(sl:Step list):Story =
 case sl of
   [] => s
 | st::ta =>
   let 
     val s'  = ((execute st)::s);
     val s'' = (case st of
       CDed_stp =>
       (case (rem_n_del s) of
         (res,(asm,newc)) => (Derived (Impl asm res))::newc (*TODO: "cheated" variant *)
       )       
       | _ => s')
   in
     check s'' ta
   end
;


fun show x = print_endl (PolyML.makestring x);

fun apply_story_to_thm (premises:Fm list) (steps:Step list) : Story = (check (map (fn x => (Premise x)) premises) steps);

(* TODO:
show(apply_story_to_thm [] []);
show(34:int);
*)

fun check_thm (premises:Fm list) (conclusion:Fm) (steps:Step list) : bool =
  conclusion = (unmark (hd (apply_story_to_thm premises steps)))
;

print_endl (PolyML.makestring (check_thm [] Top [CTop_stp]));


(* older variant for "LCF-style"
datatype Thm =
  CPROVED of Stmt * Prf (*Ctx * Fm*)
and Prf =
  Ccheat_prf of Fm(*P*) (*: P*)
  CASSUME_prf of Fm(*P*) (*: P   [stack P to the context]*) 
| CA0_prf of (*: \exists x: T *)
| CA1_prf of Fm(*A*) * Fm(*B*) (*: (A \to (B\to A)) *)
| CA2_prf of Fm(*A*) * Fm(*B*) * Fm(*C*) (*: (A \to (B \to C)) \to ((A \to B) \to (A \to C)) *)

| CMP_prf of Prf(*: A -> B *) * Prf(*: A *)  (*: B*)
(*
| CIdent_prf of Fm
| CCut_prf of Prf * Prf
*)
| CAndE1_prf of Prf(*: A /\ B*) (*: A *)
| CAndE2_prf of Prf(*: A /\ B*) (*: B *)
| CAndI_prf of Prf(*:A*) * Prf(*:B*) (*: A /\ B*)

| COrI1_prf of Prf(*: A*) * Fm(*B*)    (*: A \/ B*)
| COrIR_prf of Fm(*A*)    * Prf(*: B*) (*: A \/ B*)
| COrE_prf of Prf(*:(A \to C)*) * Prf(*:(B \to C)*)  (*:( A\/B \to C )*)

| CImplL_prf of Prf * Prf
| CImplR_prf of Prf

| CNegL_prf of Prf * Fm
| CNegR_prf of Prf

| CForaL_prf of Prf * Fm * Term * Variable
| CExisR_prf of Prf * Fm * Term * Variable
| CForaR_prf of Prf * Fm * Variable * Variable
| CExisL_prf of Prf * Fm * Variable * Variable
;
*)
(* theorem is the type of the proof *)
(*
fun infere : Prf -> Thm := .
*)


(**** PRETTY PRINTERS START ****)
(*
https://stackoverflow.com/questions/5947742/how-to-change-the-output-color-of-echo-in-linux
https://askubuntu.com/questions/1190003/convert-string-to-utf-8-with-terminal-only
Example:
echo "\\\\033[31m RED \\\\033[0m NORMAL \\\\n" | xargs echo -e
print "\027[33;1m\u@\h: \027[31m\W\e[0m\$ ";
print "\n"
print "\027[38;5;004m";
print "\n"
print "\027[0;33;42mI am a Banana.\027[0m\n";
print '\\u2200';
*)
(** common functions **)
val fst = (fn (x,_)=>x)
val snd = (fn (_,y)=>y)

(* coloring constants *)
val USUAL_COLOR = ref ""
val BOUND_OBJ_VAR_COLOR = ref ""
val FREE_OBJ_VAR_COLOR = ref ""
val FM_VAR_COLOR = ref ""
val ENDL=ref "\n"

fun print_endl s = print (s^(!ENDL))

fun paren s = "("^s^")"
fun parenf s flag = if flag then paren s else s

fun Variable_toString (v:Variable) : string =
  case v of
    name s => s

(*fun Variable_toOccurence (v:Variable) : Occurence =
  case v of
  var (s,oc) => occ  BAD*)

(** Default names **)
val a = name "a"
val b = name "b"
val c = name "c"
val d = name "d"
val e = name "e"
val f = name "f"

val x = name "x"
val y = name "y"
val z = name "z"
val v = name "v"
val w = name "w"
val m = name "m"
val A = name "A"
val B = name "B"
val C = name "C"
val D = name "D"
val P = name "P"
val R = name "R"

val tP : Term = CV P

(** terminal codes **)
(* https://github.com/torch/sys/blob/master/colors.lua *)

val NORMAL="\027[0m"
val RED="\027[31m"
val GREEN="\027[0;32m"
val LGREEN="\027[1;32m"
val BLUE="\027[0;34m"
val LBLUE="\027[1;34m" (*! something wrong with coloring! *)
val YELLOW="\027[0;33m"
(*val GRAY=? *)

val BACKwhite = "\027[47m"


val s48="\027(0\106\027(B"
val s24="\027(0\107\027(B"
val s68="\027(0\108\027(B"
val s26="\027(0\109\027(B"
val s2468="\027(0\110\027(B"
val s46="\027(0\113\027(B"
val s268="\027(0\116\027(B"
val s248="\027(0\117\027(B"
val s468="\027(0\118\027(B"
val s246="\027(0\119\027(B"
val s28="\027(0\120\027(B"

(* (* https://en.wikipedia.org/wiki/Box-drawing_character#Unix,_CP/M,_BBS *)
    print_endl s48;
    print_endl s24;
    print_endl s68;
    print_endl s26;
    print_endl s2468;
    print_endl s46;
    print_endl s268;
    print_endl s248;
    print_endl s468;
    print_endl s246;
    print_endl s28;
*)

fun Variable_toColoredString (v:Variable) (COLOR:string ref): string =
  case v of
    name s => (!COLOR)^s^(!USUAL_COLOR)

fun FmVariable_toString (v:Variable) : string = Variable_toColoredString v FM_VAR_COLOR

(** unicode pretty printer (UTF-8) **)
(* https://unicode-table.com/en/2200/ *)

(*the space bars below are intentional*)
val sIn = "\226\136\136 "
val sBot = "\226\138\165 "
val sTop = "\226\138\164 "
val sNeg = "\194\172"
val sFora = "\226\136\128"
val sExis = "\226\136\131"
val sImpl = "\226\134\146 "
val sAnd = "\226\136\167 "
val sOr = "\226\136\168 "
val sSub1 = "\226\130\129"
val sDefEqv = "\226\137\161 "
val sDefEq = "\226\137\148 "
val sEmptySet = "\226\136\133"
val sDerives = "\226\138\162 "

val sEps = "\201\155" (*small epsilon: https://symbl.cc/en/025B/ *)
(* For non-standar syntax & semantics
val sExists = " exists"
val sUnique = " unique"
*)
val sDefined = "\226\134\147" (*downward arrow: https://symbl.cc/en/2193/ *)

fun Term_to_Variable (t:Term) : Variable option =
  case t of
    CV v => SOME v
  | _    => NONE

(*
(* todo: get rid of option *)
fun Term_to_Variable (t:Term) : Variable option =
  case t of
    CFS (v,li) => SOME v
    | _ => NONE (*todo:check*)
*)

fun Option_map2 (f:'a->'b->'c) (a:'a option) (b:'b option) : 'c option =
  case (a,b) of
    (SOME a, SOME b) => SOME (f a b)
  | _ => NONE
;

fun opt_lift (f:'a->'b->bool) (a:'a option) (b:'b option) : bool =
  let
    val q = (Option_map2 f a b)
  in
    (isSome q) andalso (valOf q)
  end
;

fun curry f x y = f (x, y);
(*
val www = opt_lift (curry (<)) (SOME 0) (SOME 0);
val _ = print_endl (Bool.toString www)
*)
(*
fun opt_lift (f:'a->'b->bool) (a:'a option) (b:'b option) : bool =
  case (a,b) of
    (SOME a, SOME b) => f a b
  | _ => false
*)

fun List_in (x:Variable) (l : Variable list) : bool =
  case l of
    [] => false
  | he::ta => if (Variable_eq he x) then true else (List_in x ta)
;


(* todo: rename to VarOc_toString *)
fun SetVarOc_toString (bound:Variable list)=
  fn v =>
  (
    Variable_toColoredString v
    (if List_in v bound then BOUND_OBJ_VAR_COLOR else FREE_OBJ_VAR_COLOR)
    (*(case oc of CFree => FREE_OBJ_VAR_COLOR | CBound => BOUND_OBJ_VAR_COLOR) *)
    (*^(case oc of CFree => "" | CBound => "$")*)
  )

fun Term_upp (bound:Variable list) (x:Term) : string =
  case x of
    CV v => SetVarOc_toString bound v
  | Cc   => ("c") (* letter of default color(white) means constant *)
  | CFS (v, l) =>
    (Variable_toString v)^(*(FmVar_toString v)^*)
    (
      case l of
        [] => ""
      | _  => paren (
        String.concatWith "," (map (Restr_upp bound) l)
      )
    )
(*
  | CEps (v,f) => paren(sEps^(Term_upp (CVO (v,CBound)))^":"^(Fm_upp f))
  | CNone => "None"
  | CAny  => "Any"
*)
  | CClass (v,f) => "{"^(Term_upp [v] (CV v))^"|"^(Fm_upp (v::bound) f)^"}"
and (*  | CTRef (n,r) => (AU_GetVariable() n)*)
 Restr_upp (bound:Variable list) (x:Restr) : string =
  case x of
    (*CNotIn v => "#"^(SetVar_toString v)
  |*) CSubst (v,t) =>
  let val ts = (Term_upp bound t) in
  let val vs = (Term_upp bound (CV v)) in
  if opt_lift Variable_eq (Term_to_Variable t) (SOME v) then ts else ts^"/"^vs
  end
  end
and (*; (Term_to_Variable t)=(SOME v)*)
(*todo: \209\128\208\176\209\129\208\191\208\181\209\135\208\176\209\130\208\186\208\176 \208\180\208\190\208\186\208\176\208\183\208\176\209\130\208\181\208\187\209\140\209\129\209\130\208\178\208\176 *)
(*fun*)
 Fm_upp_hlp (bound:Variable list) (x:Fm) (flag:bool) : string =
  let 
    val Term_uppb = Term_upp bound;
    val Restr_uppb = Restr_upp bound;
    val Fm_uppb_hlp = Fm_upp_hlp bound;
  in
  case x of
    CIn (t1,t2) => (Term_uppb t1)^sIn^(Term_uppb t2)
  | CEq (t1,t2) => (Term_uppb t1)^"="^(Term_uppb t2)
  | CBot => sBot
  | CTop => sTop  
  | CNeg f => ""^sNeg^""^(Fm_uppb_hlp f true)^""
  | CImpl (f1, f2) => parenf ((Fm_uppb_hlp f1 true)^sImpl^(Fm_uppb_hlp f2 true)) flag
  | CAnd (f1, f2) => parenf ((Fm_uppb_hlp f1 true)^sAnd^(Fm_uppb_hlp f2 true)) flag
  | COr (f1, f2) => parenf ((Fm_uppb_hlp f1 true)^sOr^(Fm_uppb_hlp f2 true)) flag
  | CFora (v, f) => sFora^""^(Term_upp [v] (CV v))^":"^(Fm_upp_hlp (v::bound) f true)
  | CExis (v, f) => sExis^""^(Term_upp [v] (CV v))^":"^(Fm_upp_hlp (v::bound) f true)
(*  | CPS (v, l) => (FmVariable_toString v)^
  (case l of [] => "" | _ => paren (String.concatWith "," (map Restr_uppb l)))
*)
  (*| CAF v => (FmVariable_toString v)*)
(*  | CRF (v, l) =>(FmVariable_toString v)^(String.concat (map Restr_uppb l))
*)
(*
  | CExists t => paren(Term_uppb t)^sExists
  | CUnique t => paren(Term_uppb t)^sUnique
*)
  end
and
 Fm_upp (bound:Variable list) (x:Fm) = Fm_upp_hlp bound (x:Fm) false
;

val ctx_map = List.map (*Vector.map*)

fun Stmt_upp (A:Stmt) : string =
  case A of
    (C,F) => (String.concatWith ";" (ctx_map (Fm_upp []) C) ) ^ sDerives ^ (Fm_upp [] F)

(*
fun Thm_upp (A:Thm) : string =
  case A of
    CPROVED (S,_) => Stmt_upp S
*)

(** standard pretty printer **)

val Term_pp = ref (Term_upp []);
val   Fm_pp = ref (Fm_upp []);
(*val  Thm_pp = ref  Thm_upp;*)
val Stmt_pp = ref Stmt_upp;

fun use_color () =
  USUAL_COLOR:=NORMAL;
  BOUND_OBJ_VAR_COLOR:=YELLOW;
  FREE_OBJ_VAR_COLOR:=RED;
  FM_VAR_COLOR:=LBLUE;
  ();

use_color ();
(*
fun PROVED C F p = CPROVED ((C, F),p)
*)
(* show term *)
fun Term_show (f:Term) = print_endl (!Term_pp f)
(* show formula *)
fun Fm_show (f:Fm) = print_endl (!Fm_pp f)
(* show statement *)
fun Stmt_show (st:Stmt) = print_endl (!Stmt_pp st);
val Goal_show = Stmt_show;
(* show theorem *)
(*
fun Thm_show (te:Thm) = print_endl (!Thm_pp te)
*)

(** Definitions with tags for common functions **)
val tag_Variable : Variable Universal.tag = Universal.tag ();
val tag_Term : Term Universal.tag = Universal.tag ();
val tag_Fm : Fm Universal.tag = Universal.tag ();

val tvar = Universal.tagInject tag_Variable;
val term = Universal.tagInject tag_Term;
val fm = Universal.tagInject tag_Fm;

fun locf (ta:'a Universal.tag) (Ta_f:'a->'b) (u:Universal.universal) (els: 'b option): 'b option =
  if (Universal.tagIs ta u) then (SOME (Ta_f (Universal.tagProject ta u))) else els
;

fun proce
  (
    (Variable_f:Variable->'b),
    (Term_f:Term->'b),
    (Fm_f:Fm->'b)
  )
(f:'a->Universal.universal) (t:'a) : 'b option =
  let
    val u:Universal.universal = f t
  in
    (
      (locf tag_Variable Variable_f u) o
      (locf tag_Term Term_f u) o
      (locf tag_Fm Fm_f u) o
      (* (locf tag_Stmt Stmt_f u) o *)
      (* (locf tag_Thm Thm_f u) o *)
      (* (locf tag_Prf Prf_f u) o *)
      (* (locf tag_Theory Theory_f u) o *)
      (fn x => x)
    )
    NONE
  end
;

fun show (f:'a->Universal.universal) (t:'a) : unit option =
  proce (Term_show o CV,Term_show,Fm_show) f t
;

(**** PRETTY PRINTERS END ****)


Fm_show CBot;

fun main () = 
  ();
  
(*********************************************************************

(** Substitution of symbols **)
(* Non-logical symbol are of two kinds:
1) substitutable ("free from signature"): f, g, h, ... , P1, P2, P3, ...
2) non-substitutable ("bound by signature"): +, *, =, \in,\mathbb{P}, \bigcup, ...
(all with fixed precise meaning)

List of non-substitutable symbols is stored in memory.
*)

(** DEFINITIONS BEGIN **)
(*
Type Thm already has all derivable statements, but it requires the checking functions to receive Thm and to return Thm.
This is strange, and potentially duplicates something.

Also it contains options which is just nasty to deal with.

The other point of different variants of definitions is to have a storage.

As usual, one theorem can have several proofs.

It is strange, that here also different theorems can have identical proofs. (Polymorphism is good, but not everywhere.)

*)

(** DEFINITIONS END **)

type Name = string
type Premises = Fm list
type Conclusion = Fm
type Statement = Premises * Conclusion

type Facts = Fm list
(* substitution of variable with term *)
type Subst = (string * Term) list
(**
\208\159\209\128\208\184 \208\184\209\129\208\191\208\190\208\187\209\140\208\183\208\190\208\178\208\176\208\189\208\184\208\184 \209\130\208\181\208\190\209\128\208\181\208\188\209\139, \208\191\208\190\208\180\209\129\209\130\208\176\208\178\208\187\209\143\209\142\209\130\209\129\209\143
1) \209\129\208\178\208\190\208\177\208\190\208\180\208\189\209\139\208\181 \208\191\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\139\208\181
2) ????\209\132\209\131\208\189\208\186\209\134\208\184\208\190\208\189\208\176\208\187\209\140\208\189\209\139\208\181 \209\129\208\184\208\188\208\178\208\190\208\187\209\139, \208\181\209\129\208\187\208\184 \208\190\208\189\208\184 \208\189\208\181 \209\132\208\184\208\186\209\129\208\184\209\128\208\190\208\178\208\176\208\189\209\139 \209\130\208\181\208\190\209\128\208\184\208\181\208\185
3) 
**)

type FactSubst = Fm * Subst

datatype Step =
  ByAssumption of Fm
| ByTheorem of Name * (FactSubst list)
;

datatype Theorem =
  theorem of Name * Premises * Conclusion * (Step list)  
;
type Theory = Theorem list;

type Theory = {theorems:Theorem list}


type state = {facts:Fm list, goal:Fm};


val theory : Theory ref = ref {theorems = []};


(** current: **)

val facts : Fm list ref = ref [];

val theorems : Theorem list ref = ref [];


(* Concentrate: *)
(*1) on theorem. Flushes current facts.*)
fun concentrate_on (statement:Statement) = (facts := [])

(*2) on theory. Flushes current theorems and current facts.*)


fun main() = (
  print "hi"
);


(*type Theorem = {name:string, premises:Fm list, conclusion: Fm, steps: Step list}
;*)

(*
val :

datatype Proof = WW
and Theorem = EE
;
*)


(* state of the theorem (proving) *)

(*
type Ctx  = Fm list (* Context *)
type Stmt = Ctx * Fm (* Statement *)
*)
(*structure State = struct end;*)
(* state of the theory (filling)*)


fun Fm_in (x:Fm) (l:Fm list) : bool =
  case l of
    [] => false
  | he::ta => if (Fm_eq he x) then true else (Fm_in x ta)
;

(*datatype Proof =*)


(*
type WW = <|
a:string;
|>;
*)
(*datatype Theorem =*)
(*print "qwertyuiop";*)


(**
(*** DERIVATION ***)

type Goal = Stmt

datatype Thm =
(*  AXIOM of Fm *)
(*  CCHEATED
|*) CPROVED of Stmt * Prf (*Ctx * Fm*)
and Prf =
  Ccheat_prf
| CA0_prf of Ctx
| CA1_prf of Ctx * Fm * Fm
| CA2_prf of Ctx * Fm * Fm * Fm

| CMP_prf of Prf * Prf
| CIdent_prf of Fm
| CCut_prf of Prf * Prf

| CAnd1L_prf of Prf * Fm
| CAnd2L_prf of Prf * Fm
| CAndR_prf of Prf * Prf

| COr1R_prf of Prf * Fm
| COr2R_prf of Prf * Fm
| COrL_prf of Prf * Prf

| CImplL_prf of Prf * Prf
| CImplR_prf of Prf

| CNegL_prf of Prf * Fm
| CNegR_prf of Prf

| CForaL_prf of Prf * Fm * Term * Variable
| CExisR_prf of Prf * Fm * Term * Variable
| CForaR_prf of Prf * Fm * Variable * Variable
| CExisL_prf of Prf * Fm * Variable * Variable
(*
| CWSelect_prf of Prf * Fm
| CDouble_prf of Prf
| CReduct_prf of Prf
*)
;
val cheat_prf = Ccheat_prf;

fun ERROR s = (raise (excErr s));

(* getter *)
fun proof (t:Thm): Prf =
  case t of
    CPROVED (S, P) => P
(*  | _ => raise (excErr "proof: No Proof!") *)

fun A0_prf l = CA0_prf l;
fun A1_prf l a b = CA1_prf (l,a,b);
fun A2_prf l a b c = CA2_prf (l,a,b,c);
fun MP_prf a b = CMP_prf (a,b);
fun Ident_prf f = CIdent_prf f;
fun Cut_prf p1 p2 = CCut_prf (p1, p2);
fun ImplL_prf p1 p2 = CImplL_prf (p1, p2);
fun ImplR_prf p = CImplR_prf p;

fun And1L_prf p f = CAnd1L_prf (p,f);
fun And2L_prf p f = CAnd2L_prf (p,f);
fun AndR_prf p1 p2 = CAndR_prf (p1,p2);

fun Or1R_prf p f = COr1R_prf (p,f);
fun Or2R_prf p f = COr2R_prf (p,f);
fun OrL_prf p1 p2 = COrL_prf (p1,p2);

fun NegR_prf p = CNegR_prf p; (*Delta = Bot*)
fun NegL_prf p f = CNegL_prf (p,f); (*Delta = (Any Fm)*)

fun ForaL_prf p A t x = CForaL_prf (p,A,t,x);
fun ExisR_prf p A t x = CExisR_prf (p,A,t,x);
fun ForaR_prf p A y x = CForaR_prf (p,A,y,x);
fun ExisL_prf p A y x = CExisL_prf (p,A,y,x);

(*
fun WSelect_prf p f = CWSelect_prf (p,f);
fun Double_prf p = CDouble_prf p;
fun Reduct_prf p = CReduct_prf p;
*)

(*
Write a proof
*)
(** Tactics **)
(* https://github.com/HOL-Theorem-Prover/HOL/blob/develop/src/1/Abbrev.sml *)
type Goal         = Stmt (*Fm list * Fm*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation

(**** EXTENSION BY DEFINITIONS ****)
(** definitions of terms **)
(*
fun define_term (t:NewTerm) (u:Term) =
PROVED (Fora x (In x t <--> In x u))
*)
(** definitions of formulas **)

(**** Parafernalia ****)
val conj_list : bool list -> bool =
 foldr (fn (x,y) => x andalso y) true
;

val disj_list : bool list -> bool =
 foldr (fn (x,y) => x orelse y) false
;

fun Term_isFree (x:Variable)(t:Term):bool =
  case t of
    CV v => (Variable_eq x v)
  | Cc => false
  | CFS (v, l) =>
(disj_list (map ((Term_isFree x) o Restr_toTerm) l))
(*  | CEps (v, f) => if Variable_eq x v then false else (Fm_isFree x f) *)
  | CClass (v, f) => if Variable_eq x v then false else (Fm_isFree x f)
(*
  | CNone => false
  | CAny  => false
*)
and RL_isFree (x:Variable)(rl:Restr list):bool =
  case rl of
    [] => true
  (*| (CNotIn v)::ta => *)
  | (CSubst (v,t))::ta => (
    let
      val A = not (Variable_eq x v)
      val B = Term_isFree x t
    in
        (if (A andalso B) then (RL_isFree v ta) else false)
      orelse
        (if (A orelse  B) then (RL_isFree x ta) else false)
    end
  )
and Fm_isFree (x:Variable)(A:Fm): bool =
  case A of
    CIn (t1,t2) => (Term_isFree x t1) orelse (Term_isFree x t2)
  | CEq (t1,t2) => (Term_isFree x t1) orelse (Term_isFree x t2)
  | CBot => false
  | CNeg f => Fm_isFree x f
  | CImpl (f1, f2) => ((Fm_isFree x f1) orelse (Fm_isFree x f2))
  | CAnd (f1, f2) => ((Fm_isFree x f1) orelse (Fm_isFree x f2))
  | COr (f1, f2) => ((Fm_isFree x f1) orelse (Fm_isFree x f2))
  | CFora (v, f) => (not (Variable_eq x v)) andalso (Fm_isFree x f)
  | CExis (v, f) => (not (Variable_eq x v)) andalso (Fm_isFree x f)
  | CPS (v, l) => disj_list (map ((Term_isFree x) o Restr_toTerm) l)
  | CRF (v,l) => RL_isFree x l
(*
  | CExists t => (Term_isFree x t)
  | CUnique t => (Term_isFree x t)
*)
;

fun merge_contexts (l1:Ctx) (l2:Ctx) : Ctx * bool =
  if (l1 = l2) then (l1, true) else ([], false)

(** simultaneous substitution **)


fun Restr_isFree (v:Variable) (r:Restr) : bool =
  case r of
    CSubst (w,t) => Term_isFree v t
;

fun RestrList_isFree (v:Variable) (rl:Restr list) : bool =
  case rl of
    [] => true
  | he::ta => (if (Restr_isFree v he) then (RestrList_isFree v ta) else false)
;

fun Term_acc_check (acc : Variable list) (t : Term) : bool =
  case t of
    CV v => (List_in v acc)
  | Cc => false
  | CFS (v, l) =>
    (disj_list (map ((Term_acc_check acc) o Restr_toTerm) l))
  | CClass (v, f) => false (* todo *)
(*
  | CEps (v, f) => false (* todo: "Fm_acc_check filter acc"*)
  | CNone => false
  | CAny  => false
*)
(*
\209\131 \209\130\208\181\209\128\208\188\208\176 \208\188\208\189\208\190\208\179\208\190 \208\191\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\139\209\133, \209\131 \208\176\208\186\208\186\209\131\208\188\209\131\208\187\209\143\209\130\208\190\209\128\208\176 \209\130\208\190\208\182\208\181.
\208\181\209\129\208\187\208\184 \208\191\208\181\209\128\208\181\209\129\208\181\208\186\208\176\209\142\209\130\209\129\209\143 \208\187\208\184\209\129\209\130\209\139, \209\130\208\190 \208\191\208\190\208\180\209\129\209\130\208\176\208\189\208\190\208\178\208\186\208\176 \208\189\208\181\208\178\208\190\208\183\208\188\208\190\208\182\208\189\208\176.
*)
(**

**)
and Variable_simsubst (acc : Variable list) (rl:Restr list) (x:Variable)(lr:Restr list) : Term =
  case rl of
    [] => FS x lr (*CVO (x, oc)*)(*var x*)(*(x, CFree)*)
    (*CVO (x, CFree) (* \208\181\209\129\208\187\208\184 \208\177\209\139 \208\189\208\181 \208\177\209\139\208\187 CFree, \209\130\208\190\208\179\208\180\208\176 \208\177\209\139 \208\189\208\181 \208\183\208\176\208\188\208\181\208\189\209\143\208\187\208\184 *)*)
  | he::ta =>
    (
      case he of
        CSubst (v,t) =>
        (
          if (Variable_eq v x) then
            if (Term_acc_check acc t) then
              (raise (excErr eBadSimSubst))
            else
              t
          else
            (Variable_simsubst acc ta x lr)
        )
    )
and
  Term_simsubst (acc : Variable list) (rl:Restr list) (u:Term) : Term (*Todo: option*) =
  case u of
    CV v =>
        (Variable_simsubst acc rl v [])
  | Cc => Cc
  | CFS (v', l') =>
      (FS v' (map (Restr_simsubst acc rl) l'))
  | CClass (vv,ff) =>
        (Class vv (valOf (Fm_simsubst_hlp acc rl ff)))
(*  | CEps (vv,ff) =>
        (Eps vv (valOf (Fm_simsubst_hlp acc rl ff))) (*todo: option instead of raise/valOf*)
    | CNone => None
    | CAny  => Any
*)
and Restr_simsubst (acc : Variable list) (rl:Restr list) (r:Restr) : Restr =
  case r of
    CSubst (v, u) => CSubst (v, Term_simsubst acc rl u)
and
  va1 unary_f acc rl f =
    Option.map unary_f (Fm_simsubst_hlp acc rl f)
and
  va2 binary_f acc rl f1 f2 =
    Option_map2 binary_f (Fm_simsubst_hlp acc rl f1) (Fm_simsubst_hlp acc rl f2)
and
  Fm_simsubst_hlp (acc : Variable list) (rl:Restr list) (A:Fm) : Fm option =
  case A of
    CIn (t1,t2) => SOME (In (Term_simsubst acc rl t1) (Term_simsubst acc rl t2))
  | CEq (t1,t2) => SOME (Eq (Term_simsubst acc rl t1) (Term_simsubst acc rl t2))
  | CBot => SOME Bot
  | CNeg f => va1 Neg acc rl f
  | CImpl (f1, f2) => va2 Impl acc rl f1 f2
  | CAnd (f1, f2) => va2 And acc rl f1 f2
  | COr (f1, f2) => va2 Or acc rl f1 f2
  | CFora (v, f) => va1 (Fora v) (v::acc) rl f
  | CExis (v, f) => va1 (Exis v) (v::acc) rl f
  | CPS (v, l) => (* TODO! *)
      SOME (PS v (map (Restr_simsubst acc rl) l))
  | CRF (v, l) => SOME (CRF (v, l))
(*
  | CExists t => SOME (CExists (Term_simsubst acc rl t))
  | CUnique t => SOME (CUnique (Term_simsubst acc rl t))
*)
and
 Fm_simsubst (rl:Restr list) (A:Fm) : Fm option =
  Fm_simsubst_hlp [] rl A
and
 Fm_subst (t:Term) (x:Variable) (A:Fm) : Fm option =
  Fm_simsubst [CSubst (x,t)] A

(**** AXIOMS & BASIC DEFINITIONS ****)

(**
Here Sequent calculus system LK restricted to
the consequents of length 1 is used.
https://en.wikipedia.org/wiki/Sequent_calculus
**)

fun replaceOne (A:Fm)(B:Fm)(c:Ctx) : Ctx option =
  case c of
    [] => NONE
  | F::t =>
    (
      if (Fm_eq A F) then
        SOME (B::t)
      else
        (Option.map (fn l => F::l) (replaceOne A B t))
    )
(*** Direct rules: ***)

(** Identity A|-A **)
fun Ident (A:Fm):Thm =
  PROVED [A] A (Ident_prf A)

(** Cut Rule T1:(C1|-A) & T2:(A,C2|-B) ==> (Cut T1 T2):(C1,C2|-B) **)
fun Cut (T1:Thm) (T2:Thm) : Thm =
  (case T1 of
     CPROVED ((C1, A), p1) =>
  (case T2 of
     CPROVED ((l2, B), p2) =>
  (case l2 of
    [] => ERROR "There are no assumptions in the Ctx of T2."
  | A' :: C2 =>
  (if not(Fm_eq A A') then
    ERROR "Formulas A and A' are different."
  else
    PROVED (C1 @ C2) B (Cut_prf p1 p2)
  ))))
;

(** Implication Left T1:(C1|-A) & T2:(B,C2|-C) ==> (ImplL T1 T2):(A-->B,C1,C2|-C) **)
fun ImplL (T1:Thm) (T2:Thm) : Thm =
  (case T1 of
    CPROVED ((C1, A), p1) =>
  (case T2 of
    CPROVED ((l2, C), p2) =>
  (case l2 of
    [] => ERROR "ImplL: There are no assumptions in the Ctx of T2."
  | B :: C2 =>
    PROVED ((Impl A B)::(C1 @ C2)) C (ImplL_prf p1 p2)
  )))
;

(** Implication Right:
Input: proved statement of form A|-B
Output: proved statement of form |-(A->B) **)
fun ImplR (T:Thm): Thm =
  case T of
    CPROVED ((l, FT), p) =>
  case l of
    [] => ERROR "ImplR: There are no assumptions in the Ctx."
  | h :: t => PROVED t (Impl h FT) (ImplR_prf p)
;

val Ded = ImplR;

(** Or Right **)
fun Or1R (T:Thm)(B:Fm): Thm =
  case T of
    CPROVED ((Ant, Kon), p) =>
    PROVED Ant (Or Kon B) (Or1R_prf p B)
;

fun Or2R (T:Thm)(A:Fm): Thm =
  case T of
    CPROVED ((Ant, Kon), p) =>
    PROVED Ant (Or A Kon) (Or2R_prf p A)
;

(** Or Left **)
fun OrL (T1:Thm)(T2:Thm): Thm =
  (case T1 of
    CPROVED ((Ant1, Kon1), p1) =>
  (case T2 of
    CPROVED ((Ant2, Kon2), p2) =>
  (case Ant1 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | h1 :: t1 =>
  (case Ant2 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | h2 :: t2 =>
  (if not(Fm_eq Kon1 Kon2) then
    ERROR "OrL: Different consequents!"
  else
    PROVED ((Or h1 h2)::(Ant1 @ Ant2)) Kon1 (OrL_prf p1 p2)
  )))))
;

(** And Left **)
fun And1L (T:Thm)(B:Fm): Thm =
  (case T of
    CPROVED ((Ant, Kon), p) =>
  (case Ant of
    [] => ERROR "And1L: There are no assumptions in the Ctx."
  | h :: t =>
    PROVED ((And h B)::Ant) Kon (And1L_prf p B)
  ))
;

fun And2L (T:Thm)(A:Fm): Thm =
  (case T of
    CPROVED ((Ant, Kon), p) =>
  (case Ant of
    [] => ERROR "And2L: There are no assumptions in the Ctx."
  | h :: t =>
    PROVED ((And A h)::Ant) Kon (And2L_prf p A)
  ))
;

(** And Right **)
fun AndR (T1:Thm)(T2:Thm): Thm =
  (case T1 of
    CPROVED ((Ant1, Kon1), p1) =>
  (case T2 of
    CPROVED ((Ant2, Kon2), p2) =>
  (if not(conj_list (map (fn (x,y) => Fm_eq x y) (ListPair.zip (Ant1, Ant2)))) then
    ERROR "AndR: contexts are different."
  else
    PROVED Ant1 (And Kon1 Kon2) (AndR_prf p1 p2)
  )))
;
(*    PROVED (Ant1 @ Ant2) (And Kon1 Kon2) (AndR_prf p1 p2) *)

(** Neg Left **)

fun NegL (T:Thm)(f:Fm): Thm = (
  case T of
    CPROVED ((Ant, A), p) =>
      PROVED ((Neg A)::Ant) f (NegL_prf p f)
);

(** Neg Right **)
fun NegR (T:Thm): Thm =
  (case T of
    CPROVED ((Ant, Kon), p) =>
  (case Ant of
    [] => ERROR "NegR: empty context!"
  | A::t =>
  (case Kon of
    CBot => PROVED t (Neg A) (NegR_prf p)
  | _ => ERROR "NegR: not a contradiction!"
  )));

(* todo: make these 4 rules process the boundness *)
(* also error: ForaL using replaceFirst doesn't give an error if there is no
such quantified formula in the context. replaceFirst needs an option monad. *)
(** Forall Left **)
fun ForaL (*i:int*) (d:Thm) (A:Fm) (t:Term) (x:Variable) : Thm =
  case d of
    CPROVED ((l,f),p) =>
    (case Fm_subst t x A of
      NONE => ERROR eTermSubst
    | SOME Atx =>
      (
        case (replaceOne Atx (Fora x A) l) of
          NONE => ERROR ("ForaL: " ^ eFmNotFound)
        | SOME res =>
          (PROVED res f (ForaL_prf p A t x))
      )
    )
;

(** Exists Right **)
(*
todo: fix "if-then"
*)
fun ExisR (d:Thm) (A:Fm) (t:Term) (x:Variable) : Thm =
    case d of
      CPROVED ((l,f),p) => (
      case Fm_subst t x A of
        NONE => ERROR ("ExisR: " ^ eTermSubst)
      | SOME Atx =>
        (PROVED l (if (Fm_eq f Atx) then (Exis x A) else f) (ExisR_prf p A t x))
    )
;

(** Forall Right **)
fun ForaR (d:Thm) (A:Fm) (y:Variable) (x:Variable) : Thm =
  case d of
    CPROVED ((l,f),p) =>
  let val rhs = (Fora x A) in
  (if (Fm_isFree y rhs) orelse (disj_list (map (Fm_isFree y) l)) then
    ERROR ("ForaR: " ^ "a free variable chosen.")
  else
    (case Fm_subst (CV y) x A of  (* \208\191\208\190 \209\129\209\131\209\130\208\184 \208\191\209\128\208\190\208\178\208\181\209\128\208\186\208\176, \209\135\209\130\208\190 \208\178\209\129\208\181 \208\178\209\133\208\190\208\182\208\180\208\181\208\189\208\184\209\143 \209\133 \209\129\208\178\208\190\208\177\208\190\208\180\208\189\209\139 \208\190\209\130 y *)
      NONE => ERROR ("ForaR: " ^ eTermSubst) (*eVarSubst*)
    | SOME Atx =>
      (PROVED l (if (Fm_eq f Atx) then rhs else f) (ForaR_prf p A y x))
      (*(PROVED l (if (Fm_eq f Atx) then rhs else f) (ForaR_prf p A y x))*)
    ) (* if .. then .. else is dangerous! *)
  )
  end
;

(** Exists Left **)
fun ExisL (d:Thm) (A:Fm) (y:Variable) (x:Variable) : Thm =
    case d of
      CPROVED ((l,f),p) => (
      case Fm_subst (CV y) x A of
        NONE => ERROR ("ExisL: " ^ eTermSubst) (*eVarSubst*)
      | SOME Atx => (
        (*let val newctx = (replaceFirst Atx (Exis x A) l) in*)
        case (replaceOne Atx (Exis x A) l) of
          NONE => ERROR ("ExisL: " ^ eFmNotFound)
        | SOME newctx => (
          if
            (Fm_isFree y (Exis x A))
              orelse
            (disj_list (map (Fm_isFree y) newctx))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            PROVED newctx f (ExisL_prf p A y x)
        )
        (*end*)
      )
    )
;

(**** TACTICS TEMPORALLY NOT SUPPORTED:
(**********
(** WSelect **)
(* works both as a selector & weakening if a formula A is not found in antecedent *)

fun removeFirstOcc (A:Fm) (c:Ctx) : Ctx =
  case c of
    [] => []
  | h::t =>
  (if Fm_eq h A then
    t
  else
    h::(removeFirstOcc A t))
;

fun CTX_WSelect (A:Fm) (c:Ctx) : Ctx =
  A::(removeFirstOcc A c)
;

fun WSelect (A:Fm) (th:Thm) : Thm =
  case th of
    CPROVED ((Ant, Kon), p) =>
    PROVED (CTX_WSelect A Ant) Kon (WSelect_prf p A)
;

(** Double **)
(* doubles the first position *)
fun doubleFirstPos (c:Ctx) : Ctx =
  case c of
    [] => raise (excErr "There is nothing to double!")
  | h::t => h::h::t
;

(*fun Goal_Double (g:Goal) : Goal =
((doubleFirstPos Ant), Kon)*)

fun Double (c:Thm) : Thm =
  case c of
    CPROVED ((Ant, Kon), p) =>
    PROVED (doubleFirstPos Ant) Kon (Double_prf p)
;

fun Double_val (l : Thm list) : Thm = (
  case l of
    [t0] => (Double t0)
  | _ => (ERROR "Reduct_tac: validation error")
);

(* double rule is useful for direct proofs
double tac is not very useful*)
fun Double_tac (g:Goal) : (Goal list) * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      h1::h2::l => (
      if Fm_eq h1 h2 then
        ([(h2::l, Kon)], Double_val)
      else
        raise (excErr "Double_tac: First two formulas are not equal!")
    )
  | _ => raise (excErr "Double_tac: Ctx must contain two formulas!")
  )
);

(* reduct rule is not very useful
reduct tac is useful for backwards proofs *)

fun Reduct (th:Thm) : Thm = (
  case th of
    CPROVED ((Ant, Kon), p) => (
    case Ant of
      h1::h2::l => (
      if (Fm_eq h1 h2) then
        PROVED (h2::l) Kon (Reduct_prf p)
      else
        ERROR "Reduct: First two formulas are not equal!"
      )
    | _ => ERROR "Reduct: Ctx must have two formulas!"
  )
);

fun Reduct_tac_val (l:Thm list):Thm = (
  case l of
    [t0] => (Reduct t0)
  | _ => (ERROR "Reduct_tac: validation error")
);

fun Reduct_tac (g:Goal) : (Goal list) * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      h::l => ([(h::h::l, Kon)], Reduct_tac_val)
    | [] => raise (excErr "Reduct_tac: Context is empty!")
  )
);

*********)

(*
fun B1(l:Ctx)(x:Variable)(A:Fm)(B:Fm):Thm =
  if (Fm_isFree x A) orelse (disj_list (map (Fm_isFree x) l)) then
    ERROR ("Bernay's rule 1: "^(Variable_toString x)^" is a free variable in A:="^(!Fm_pp A))
  else
    PROVED l ((A-->B)-->(A-->(Fora x B))) cheat_prf
*)

(*** Backward rules (aka Tactics) ***)
(** Basic tactics **)
(*
type Goal         = Stmt (*Fm list * Fm*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation
*)
(* e : Tactic -> Proof *)

fun err_tac_result (s:string) : Goal list * Validation =
  ([], fn x => ERROR s)

(** Cheat_tac **)
val cheat : Tactic = (fn (g:Goal) => ([], fn x => PROVED (fst g) (snd g) cheat_prf))

(** Exact_tac **)
fun exact (th:Thm)(g:Goal) : Goal list * Validation = (
  case th of
    CPROVED (stmt,prf) => ([], (fn tl => th) )
(*  | CERROR s => (raise (excErr "Exact_tac: Erroneous theorem cannot be applied.")) *)
);

(*  case g of
    (Ant, Kon) => (
    case Kon of
      CImpl (X,Y) => ([(X::Ant,Y)], ImplR_tac_val)
    | _ => (err_tac_result "ImplR_tac: Formula is not an implication!")
  )*)

(** Ident_tac **)
(*
fun Ident_tac_va (x:Thm list) : Thm =
  case x of
    [] => ImplR t0
  | _ => ERROR "validation error"
*)

fun Ident_tac (g:Goal) : Goal list * Validation =
  if Fm_eq (snd g) (hd (fst g)) then
    ([],
      (
        fn (l:Thm list) =>
          case l of
            [] => (Ident (snd g))
          | _  => (ERROR "validation error")
      )
    )
  else
    (err_tac_result "Ident_tac: Goal !")

(** Cut_tac A n**)
val Cut_tac_val : Validation = (
  fn (l:Thm list) => (
   case l of
     [t1,t2] => Cut t1 t2
   | _       => (ERROR "validation error")
  )
);

fun Cut_tac (A:Fm) (n:int) (g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    ([(List.take (Ant,n),A),(List.drop (Ant,n), Kon)], Cut_tac_val)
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
    (Ant, Kon) => (
    case Kon of
      CImpl (X,Y) => ([(X::Ant,Y)], ImplR_tac_val)
    | _ => raise (excErr "ImplR_tac: Formula is not an implication!")
  )
);
(** NegL_tac **)
fun NegL_tac_val (Kon:Fm): Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegL t0 Kon
    | _    => (ERROR "validation error")
  )
);

fun NegL_tac (g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      []   => raise (excErr "NegL_tac: Ctx is empty!")
    | h::t => (
      case h of
        CNeg (X) => ([(t,X)], NegL_tac_val Kon)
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
    (Ant, Kon) => (
    case Kon of
      CNeg (X) => ([(X::Ant,Bot)], NegR_tac_val)
    | _ => raise (excErr "NegR_tac: Formula is not a negation!")
  )
);

(** ForaR_tac **)
(* "intro y." *)
(*fun ForaR (d:Thm) (A:Fm) (y:Variable) (x:Variable) : Thm =
  case d of
    CERROR s => ERROR s
  | CPROVED ((l,f),p) =>
  (if (Fm_isFree y (Fora x A)) orelse (disj_list (map (Fm_isFree y) l)) then
    ERROR ("ForaR: a free variable chosen.")
  else
    (case Fm_subst (CV y) x A of
      NONE => ERROR eTermSubst (*eVariableSubst*)
    | SOME Atx =>
      (PROVED l (if (Fm_eq f Atx) then (Fora x A) else f) (ForaR_prf p A y x))
    )
  )*)
fun ForaR_tac_val (A:Fm)(y:Variable)(x:Variable) : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => ForaR t0 A y x
    | _ => (ERROR "validation error")
  )
);

(*
Ant |- Kon
Kon = Fora (x, A)

*)

fun ForaR_tac (y:Variable)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    case Kon of
      CFora (x,A) => (
  let
    val A = (Fm_mk_name CFree x A) in
  if (disj_list (map (Fm_isFree y) ((Fora x A)(*is it necessary?yes*)::Ant))) then
    raise (excErr "ForaR_tac: a free variable chosen.")
  else
    case (Fm_subst (CV y) x A) of
      NONE => (raise (excErr "ForaR_tac: such substitution is not possible!"))
    | SOME Atx => ([(Ant, Atx)], (ForaR_tac_val A y x))
  end
      )
    | _ => (raise (excErr "ForaR_tac: Formula is not a quantification!"))
  )
);

(** ExisL_tac **)
(*
fun ExisL (d:Thm) (A:Fm) (y:Variable) (x:Variable) : Thm =
  case d of
    CERROR s => ERROR s
  | CPROVED ((l,f),p) =>
  (if (Fm_isFree y (Exis x A)) orelse (disj_list (map (Fm_isFree y) l)) then
    ERROR ("ExisL: a free variable chosen.")
  else
    (case Fm_subst (CV y) x A of
      NONE => ERROR eTermSubst (*eVariableSubst*)
    | SOME Atx =>
      (PROVED (replaceFirst Atx (Exis x A) l) f (ExisL_prf p A y x))
    )
  )
*)

fun findFirstExis (c:Ctx) : (Variable * Fm) option =
  case c of
    [] => NONE
  | (CExis Y)::t => SOME Y
  | F::t =>
     (findFirstExis t)
;


fun ExisL_tac_val (A:Fm)(y:Variable)(x:Variable) : Validation = (
      fn (l:Thm list) =>
   (case l of
     [t0] => ExisL t0 A y x
   | _ => (ERROR "validation error"))
);

fun ExisL_tac (y:Variable)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstExis Ant) of
    NONE => raise (excErr "ExisL_tac: quantifier not found")
  | SOME (x,A) =>
(
  let val A = (Fm_mk_name CFree x A) in
  if (disj_list (map (Fm_isFree y) ((Exis x A)::Ant))) then
    raise (excErr "ExisL_tac: a free variable chosen.")
  else
      case (Fm_subst (CV y) x A) of
        NONE => (raise (excErr "ExisL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Exis x A) Atx Ant) of
          NONE => raise (excErr "ExisL_tac: Formula not found")
          (*WIP*) (*ERROR eFmNotFound*) (*this will never be raised*)
        | SOME newctx =>
      ([(newctx, Kon)], (ExisL_tac_val A y x))
      )
  end
)
  )
);

(** ForaL_tac **)
fun findFirstFora (c:Ctx) : (Variable * Fm) option =
  case c of
    [] => NONE
  | (CFora Y)::t => SOME Y
  | F::t =>
     (findFirstFora t);

fun ForaL_tac_val (A:Fm)(t:Term)(x:Variable) : Validation = (
  fn (l:Thm list) =>
   (case l of
     [t0] => ForaL t0 A t x
   | _ => (ERROR "validation error"))
  );

fun ForaL_tac (t:Term)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
  case (findFirstFora Ant) of
    NONE => raise (excErr "ForaL_tac: NONE1")
  | SOME (x,A) =>
(
  let
    val A = (Fm_mk_name CFree x A)
    val Atx_opt = (Fm_subst t x A)
  in
      case Atx_opt of
        NONE => (raise (excErr "ForaL_tac: such substitution is not possible!"))
      | SOME Atx =>
      (
        case (replaceOne (Fora x A) Atx Ant) of
          NONE => raise (excErr "ForaL_tac: NONE3") (*ERROR eFmNotFound*) (*this will never be raised*)
        | SOME newctx =>
          ([(newctx, Kon)], (ForaL_tac_val A t x))
      )
  end
)
  )
);


(** ExisR_tac **)
fun ExisR_tac_val (A:Fm)(t:Term)(x:Variable) : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => ExisR t0 A t x
    | _ => (ERROR "validation error")
  )
);

(* TODO: reduce the amount of calls! debug *)
fun ExisR_tac (t:Term)(g:Goal) : Goal list * Validation = (
  case g of
    (Ant, Kon) => (
    case Kon of
      CExis (x,A) => (
  let
    val A = (Fm_mk_name CFree x A)
    val Atx_opt =  (Fm_subst t x A)
    (*val _ = print_endl ("debug1: "^ (Fm_upp A))*)
  in
      case Atx_opt of
        NONE => (raise (excErr "ForaR_tac: such substitution is not possible!"))
      | SOME Atx =>
        (*let val _ = print_endl ("debug2: "^ (Fm_upp Atx)) in*)
        ([(Ant, Atx)], (ExisR_tac_val A t x))
        (*end*)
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
    (Ant, Kon) => (
    case Kon of
      CAnd (A,B) => (
        ([(Ant, A),(Ant, B)], (AndR_tac_val))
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
    val gls : Goal list list = map fst resl
    val vs : Validation list = map snd resl
    val retgl : Goal list = flatten gls
    val retva : Validation = THENL_construct_validation va gls vs
  in
    (retgl, retva) (* Goal list * (Thm list -> Thm)*)
  end
);

fun THEN (t1:Tactic)(t2:Tactic) : Tactic = (
  fn g:Goal =>
  let
    val (gl, va) : Goal list * Validation = (t1 g)
    val tali = List.tabulate ((length gl), fn _ => t2)
  in
    (THENL t1 tali) g
  end
);

val op >| = (fn (x,y) => THENL x y);
infix >|

val op >> = (fn (x,y) => THEN x y);
infix >>



(** Other tacticals **)
fun Tac_apply (tac:Tactic) (goal:Goal) : Goal list = [];


fun prove (t:Tactic) (g:Goal) : Thm = (snd (t g)) [];
fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g));

(** Examples **)


val g1:Goal = ([AA], AA);
val fin1 = (Ident_tac g1);
val q1:Thm = (snd fin1) [];
Thm_show q1;

print_endl "(((---------";

val B_g1:Goal = ([], AA --> AA);

print "Step1:"; Goal_show B_g1;

val B_tac1_res = (ImplR_tac B_g1);

val B_g2 = (hd (fst B_tac1_res));

print "Step2:"; Goal_show B_g2;

val B_tac2_res = (Ident_tac B_g2);

val q2:Thm = (snd B_tac2_res) [];
Thm_show q2;
print_endl "---------)))";



(**)
(*
val fin2 = (Ident_tac (hd step2_1));
val q2:Thm = (snd fin2) [];
Thm_show q2;
*)

fun ImplR_tac_va (x:Thm list) : Thm =
  case x of
    [t0] => ImplR t0
  | _ => ERROR "validation error"
;

val aim : Thm = ImplR (Ident (AA));

Thm_show aim;


(**
(A |- B) : Goal
[|- A->B] : Goal list

(|- A->B) : Goal
[ A |- B] : Goal list

(fun va (x:Thm list) : Thm =
case x of
  [t0] => Ded t0
| _ => ERROR "validation error"
) : Validation === (Thm list -> Thm)
**)

(*  let
    val nl = map (fun f => if Fm_eq f  ) l (*no!*)
  in
*)
(*  let
    val f =  (List.nth l i)
    val v = Vector.from_list l
    val nv = Vector.mapi (fn (n,y) => if (n=i) then y else y);
  in

    PROVED
  end *)
(**
Other rules
**)
val Top = FRef (AU "Top" sTop) (ref (Bot-->Bot))

fun A0 (l:Ctx)(x:Variable) : Thm =
  PROVED l (Exis x Top) (A0_prf l);

fun A1 (l:Ctx)(A:Fm)(B:Fm) : Thm =
  PROVED l (A-->(B-->A)) (A1_prf l A B);

fun A2 (l:Ctx)(A:Fm)(B:Fm)(C:Fm) : Thm =
  PROVED l ((A-->(B-->C))-->((A-->B)-->(A-->C))) (A2_prf l A B C);

fun ANegE (l:Ctx)(A:Fm) : Thm =
  PROVED l ((Neg A)-->(A-->Bot)) cheat_prf;

fun ANegI (l:Ctx)(A:Fm) : Thm =
  PROVED l ((A-->Bot)-->(Neg A)) cheat_prf;

fun NegI (l:Ctx)(d:Thm) : Thm =
  case d of
    CERROR s => ERROR s
  | CPROVED ((l,(CImpl (A, Bot))),p) =>
    PROVED l (Neg A) cheat_prf
  | _ => ERROR "Not an imp to bot."
;

fun Gen (l:Ctx)(x:Variable) (phi:Fm) : Thm
  = PROVED l (Fora x phi) cheat_prf
;

fun B1(l:Ctx)(x:Variable)(A:Fm)(B:Fm):Thm =
  if (Fm_isFree x A) orelse (disj_list (map (Fm_isFree x) l)) then
    ERROR ("Bernay's rule 1: "^(Variable_toString x)^" is a free variable in A:="^(!Fm_pp A))
  else
    PROVED l ((A-->B)-->(A-->(Fora x B))) cheat_prf
;

fun B2(l:Ctx)(x:Variable)(A:Fm)(B:Fm):Thm =
  if (Fm_isFree x B) orelse (disj_list (map (Fm_isFree x) l)) then
    ERROR ("Bernay's rule 2: "^(Variable_toString x)^" is a free variable in B:="^(!Fm_pp B))
  else
    PROVED l ((A-->B)-->((Exis x A)-->B)) cheat_prf
;

fun A12 (l:Ctx)(x:Variable)(t:Term)(A:Fm):Thm =
  case (Fm_subst t x A) of
    SOME A' => PROVED l ((Fora x A)-->A') cheat_prf
  | NONE => ERROR eTermSubst
;

fun A13 (l:Ctx)(x:Variable)(t:Term)(A:Fm):Thm =
  case (Fm_subst t x A) of
   SOME A' => PROVED l (A'-->(Exis x A)) cheat_prf
  | NONE => ERROR eTermSubst
;

(*
fun A1 (A:Fm)(B:Fm) : Thm =
  PROVED (Impl A (Impl B A));

fun A2 (A:Fm)(B:Fm)(C:Fm) : Thm =
  PROVED (Impl (Impl A (Impl B C)) );
*)
(* thm to fm *)
(*
fun t2f (A : Thm) (f:Fm -> Thm) : Thm =
  case A of
    ERROR s => ERROR s
  | PROVED l FA => (f FA)


fun MP (l:Ctx)(A:Thm)(AtoB:Thm) : Thm =
  t2f A    (fn FA1 =>
  t2f AtoB (fn FAtoB =>
  case FAtoB of
    CImpl (FA2,B) =>
  if (FA1 = FA2) then PROVED l B else ERROR "MP2"
  | _ => ERROR "MP1"
  ))
*)

(* ToDo:  NOOO! it is already available by just "f1=f2"*)
(* almost useless
fun Term_eq (t1:Term)(t2:Term) =
  case (t1, t2) of
    (_, _) => false
comment
fun Fm_eq (f1:Fm)(f2:Fm) =
  case (f1, f2) of
    (CIn (t1,t2),CIn (t1',t2')) => (Term_eq t1 t1') andalso (Term_eq t1 t1')
  | (CBot,CBot) => true
  | (CNeg f,CNeg f') => (Fm_eq f f')
  | (CImpl (f1, f2), CImpl (f1', f2')) => (Fm_eq f1 f1') andalso (Fm_eq f2 f2')
  | CAnd (f1, f2) => (Fm_eq f1 f1') andalso (Fm_eq f2 f2')
  | COr (f1, f2) => (Fm_eq f1 f1') andalso (Fm_eq f2 f2')
  | CFora (v, f) => (not(x=v) orelse (Fm_isFree x f))
  | CExis (v, f) => (not(x=v) orelse (Fm_isFree x f))
  | (CCF f,CCF f') => f=f'
  | CFRef (n,r) => (Fm_isFree x (!r))
  |  (_, _) => false
*)

(* instead of*)
fun MP (A:Thm)(AtoB:Thm) : Thm =
  case A of
    CERROR s => ERROR (*"MP:"*)s
  | CPROVED ((l1, FA1), p1) =>
  case AtoB of
    CERROR s => ERROR s
  | CPROVED ((l2, FAtoB), p2) =>
  case FAtoB of
    CImpl (FA2,B) =>
    let
      val (l, flag) = merge_contexts l1 l2
    in
      if (Fm_eq FA1 FA2) andalso flag then
        PROVED l B (MP_prf (proof A) (proof AtoB))
      else
        ERROR "MP2"
    end
  | _ => ERROR "MP1"
;

fun check (p:Prf) : Thm =
  case p of
    Ccheat_prf => raise (excErr "Ccheat_prf")
  | CA0_prf l => raise (excErr "CA0_prf")
  | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctx * Fm * Fm*)
  | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctx * Fm * Fm * Fm*)
  | CMP_prf (t1,t2) => MP (check t1) (check t2)(*Thm * Thm*)
  | CIdent_prf a => Ident a
  | CCut_prf (p1, p2) => Cut (check p1) (check p2)
  | CImplL_prf (p1, p2) => ImplL (check p1) (check p2)
  | CImplR_prf p => ImplR (check p)

  | CAnd1L_prf (p,f) => raise (excErr "CAnd1L_prf")
  | CAnd2L_prf (p,f) => raise (excErr "CAnd2L_prf")
  | CAndR_prf (p1,p2) => raise (excErr "CAndR_prf")

  | COr1R_prf (p,f) => raise (excErr "COr1R_prf")
  | COr2R_prf (p,f) => raise (excErr "COr2R_prf")
  | COrL_prf (p1,p2) => raise (excErr "COrL_prf")

  | CNegR_prf p => raise (excErr "CNegR_prf")
  | CNegL_prf (p,f) => raise (excErr "CNegL_prf")

  | CForaL_prf (p,A,t,x) => ForaL (check p) A t x
  | CExisR_prf (p,A,t,x) => ExisR (check p) A t x
  | CForaR_prf (p,A,y,x) => ForaR (check p) A y x
  | CExisL_prf (p,A,y,x) => ExisL (check p) A y x
;


(** Everything connected with various printings of Theorems & Proofs **)

fun calcPlusT (acc:int) (p:Prf) (ln:int)
  (ForaL_f:Thm -> Fm -> Term -> Variable -> Thm) A (t:Term) x =
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = (ForaL_f oldthm A t x)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
and calcPlusV (acc:int) (p:Prf) (ln:int)
  (ForaL_f:Thm -> Fm -> Variable -> Variable -> Thm) A (t:Variable) x =
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = (ForaL_f oldthm A t x)
    in (newthm, (acc,oldthm,oldln+ln+1)::h) end
and checkPlus (acc:int) (p:Prf) (ln:int): Thm * ((int * Thm * int) list) =
  case p of
    Ccheat_prf => raise (excErr "checkPlus: ")
(*  | CA0_prf l => raise (excErr "checkPlus: ")
  | CA1_prf (c,f1,f2) => A1 c f1 f2 (* Ctx * Fm * Fm*)
  | CA2_prf (c,f1,f2,f3) => A2 c f1 f2 f3 (* Ctx * Fm * Fm * Fm*)
  | CMP_prf (t1,t2) => MP (checkPlus (acc+1) t1) (checkPlus (acc+1) t2)(*Thm * Thm*)
*)
  | CIdent_prf a => (Ident a, [])
(*
  | CCut_prf (p1, p2) => Cut (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
  | CImplL_prf (p1, p2) => ImplL (checkPlus (acc+1) p1) (checkPlus (acc+1) p2)
*)
  | CImplR_prf p =>
    let
      val (oldthm, h) = (checkPlus acc p ln)
      val (_,_, oldln) = List.hd (List.concat [h, [(0,oldthm,0)]])
      val newthm = ImplR oldthm
    in (newthm, (acc,oldthm, oldln+ln+1)::h) end
  | CAnd1L_prf (p,f) => raise (excErr "checkPlus: ")
  | CAnd2L_prf (p,f) => raise (excErr "checkPlus: ")
  | CAndR_prf (p1,p2) => raise (excErr "checkPlus: ")

  | COr1R_prf (p,f) => raise (excErr "checkPlus: ")
  | COr2R_prf (p,f) => raise (excErr "checkPlus: ")
  | COrL_prf (p1,p2) => raise (excErr "checkPlus: ")

  | CNegR_prf p => raise (excErr "checkPlus: ")
  | CNegL_prf (p,f) => raise (excErr "checkPlus: ")

  | CForaL_prf (p,A,t,x) => (calcPlusT acc p ln ForaL A t x)
  | CExisR_prf (p,A,t,x) => (calcPlusT acc p ln ExisR A t x)
  | CForaR_prf (p,A,y,x) => (calcPlusV acc p ln ForaR A y x)
  | CExisL_prf (p,A,y,x) => (calcPlusV acc p ln ExisL A y x)
  | _ => raise (excErr "checkPlus _")
;

(*List.last ((0,oldthm,0)::h)*)
      (*List.hd (List.concat [h, [(0,oldthm,0)]])*)
(* CPROVED of Stmt * Prf *)
(* for printing purposes *)
datatype PrePrint =
  CStage of int * Stmt (* \209\131\209\128\208\190\208\178\208\181\208\189\209\140 \209\129\208\187\208\190\208\182\208\181\208\189\208\189\208\190\209\129\209\130\208\184 \208\184 \208\178\209\139\209\128\208\176\208\182\208\181\208\189\208\184\208\181*)
;

fun repeat f n x =
  case n of
    0 => x
  | n => repeat f (n-1) (f x)
;

fun Thm_toPrf (thm:Thm) : Prf =
  case thm of
    CERROR s => raise (excErr ("Thm_toPrf: "^s))
  | CPROVED (st,pr) => pr
;


fun show_proof shen_test_thm : unit =
  let
    val shen_prf:Prf = (Thm_toPrf shen_test_thm);
    val (tmp_th, li) = (checkPlus 0 shen_prf 0);
    val li = (0,tmp_th, (length li)+1)::li; (* List.concat [li , [(0,tmp_th)]];*)
    val li = List.rev li;
    val m = (map (fn (i,t,ln) =>
      let
        val _ = print ((Int.toString ln)^(repeat (fn y => y^"|") (i+1) "\t"))
      in
        Thm_show t
      end
    ) li) in
  ()
  end
;
(*\208\188\208\184\208\179\208\176\208\181\209\130 "\027[33;6m" *)

(*old:
fun show_proof () : unit = ps shen_tac shen_goal;
*)
(* fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g)); *)


(*
fun Prf_toString_hlp (p:Prf) : string =

;

fun Prf_toString (p:Prf) : string =
  Prf_toString_hlp [] p
;
*)

(** Proof manager **)
datatype GoalTree =
  CLeaf of Goal (* open goal *)
| CBranch of Goal * Tactic * ((GoalTree ref) list)
; (*includes closed goals *)

val p_AtoA_goal : Goal = ([], AA --> AA);
val current_goal : Goal ref = ref p_AtoA_goal;
val goal_tree:GoalTree ref = ref (CLeaf p_AtoA_goal);

val Goal_show = Stmt_show;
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

(*
fun prove (t:Tactic) (g:Goal) : Thm = (snd (t g)) [];
fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g));
*)

(* Proof manager *)
(*   case gtl of
     [] =>  NONE
   | h::t => top_goalTree(h)*)

(*val stack : Goal list = ref [];*)
(*fun e()*)


(** different examples **)

fun CHEAT1 (w:Variable)(x:Variable)(y:Variable)(P:Term)(m:Variable) =
  PROVED [Exis w (In (CV w) P)]
    (Exis x (And (In (CV x) P) ((In (CV x) P) --> (Fora y (In (CV y) P))))) cheat_prf
;

fun AtoA (l:Ctx)(A:Fm): Thm
  = MP (A1 l A A) (MP (A1 l A (A-->A)) (A2 l A (A-->A) A))
;

fun AtoA_prf (l:Ctx)(A:Fm):Prf
  = MP_prf (A1_prf l A A) (MP_prf (A1_prf l A (A-->A)) (A2_prf l A (A-->A) A))
;


fun nan2e (l:Ctx)(x:Variable)(P:Fm): Thm
  = PROVED l ((Neg (Fora x (Neg P))) --> Exis x P) cheat_prf
;

(** Drinker paradox **)
(* Exis x (In x D --> Fora y (In y D)) *)

fun DP_fm (x:Variable) (y:Variable) (P:Term) =
  Exis x ((In (CV x) P) --> (Fora y (In (CV y) P)))
;

fun a001 (x:Variable) (y:Variable) (P:Term) =
  Neg (Fora x(Neg ((In (CV x) P) --> (Fora y (In (CV y) P)))))
;

fun a002 (x:Variable) (y:Variable) (D:Term) =
  Fora x(Neg ((In (CV x) D) --> (Fora y (In (CV y) D))))
;

fun a003 (x:Variable) (y:Variable) (D:Term) =
  (Neg ((In (CV x) D) --> (Fora y (In (CV y) D))))
;

fun a004 (x:Variable) (y:Variable) (D:Term) =
  ((In (CV x) D) /\ Neg (Fora y (In (CV y) D)))
;

(*
case AtoB of
 PROVED (Impl A (Impl B A))
*)
(* https://github.com/polyml/polyml/blob/master/basis/TextIO.sml *)


(*
fun B2i (TAtoB:Thm) : Thm =
case TAtoB of
  CERROR s => CERROR s
| CPROVED SAtoB =>
case SAtoB of
  (l, FAtoB) =>
case FAtoB of
| CImpl (A, B) =>
  MP
*)

val longprop = (And (In (CV x) tP) ((In (CV x) tP) --> (Fora y (In (CV y) tP))));
val drinker_goal : Goal = ([], Impl (Exis w (In (CV w) tP)) (Exis x longprop));

val step1 = hd (fst (ImplR_tac drinker_goal)); val _ = Goal_show step1;
val step2 = hd (fst (ExisL_tac y step1)); val _ = Goal_show step2;

val InXY = In (CV x) (CV y);
(*
val new_shen_goal:Goal = ([], (Exis y (Fora x (AA)))-->(Fora x (Exis y (AA))) );
fun new_show_proof () : unit = ps (
 ImplR_tac >>
 ForaR_tac x >>
 ExisL_tac y >>
 ExisR_tac (CV y) >>
 ForaL_tac (CV x) >>
 Ident_tac
) new_shen_goal;
*)
print "??? start\n";
val shen_goal:Goal = ([], (Exis y (Fora x (InXY)))-->(Fora x (Exis y (InXY))) );
val shen_tac_variant1:Tactic = (
  ImplR_tac >>
  ForaR_tac x >>
  ExisL_tac y >>
  ExisR_tac (CV y) >>
  ForaL_tac (CV x) >>
  Ident_tac
);

val shen_tac_variant2:Tactic = (
  ImplR_tac >>
  ExisL_tac y >>
  ForaR_tac x >>
  ExisR_tac (CV y) >>
  ForaL_tac (CV x) >>
  Ident_tac
);

val shen_tac_variant3:Tactic = (
  ImplR_tac >>
  ExisL_tac y >>
  ForaR_tac x >>
  ForaL_tac (CV x) >>
  ExisR_tac (CV y) >>
  Ident_tac
);

val shen_tac_variant4:Tactic = (
  ImplR_tac >>
  ForaR_tac x >>
  ExisL_tac y >>
  ForaL_tac (CV x) >>
  ExisR_tac (CV y) >>
  Ident_tac
);

val shen_tac = shen_tac_variant4;

val shen_test_thm = (prove shen_tac shen_goal);

val _ = show_proof shen_test_thm;
print "??? end\n";


fun smf1 t1 = FS f CFree [(CSubst (a,t1))];

fun smf t1 t2 = FS f CFree [(CSubst (a,t1)), (CSubst (b,t2))];

val somef = FS f CFree [(CSubst (a,CV a)), (CSubst (b,CV b))];
val somef1 = FS f CFree [(CSubst (a,CV w)), (CSubst (b,CV w))];

val assosF = (Fora x (Fora y (Fora z (
  Eq
    (smf (smf (CV x) (CV y)) (CV z))
    (smf (CV x)(smf (CV y) (CV z))
)))));

val H1 = (Fora x (Exis y (Eq (smf (smf (CV x) (CV y)) (CV x)) (CV x))))

val gelly_goal:Goal = ([assosF, H1], (Exis w ( Eq (somef1) (CV w))) );
val _ = Goal_show gelly_goal;

val gelly_goal2:Goal = (
 [(Fora y (Fora x( Eq (smf1 (CV x)) (smf1 (CV y)))) )  ],
 (Exis y (Fora x( Eq (smf1 (CV x)) (CV y))) )
);

print "??? start\n";
val gelly_tac2 =
  ForaL_tac (CV c) >>
  ExisR_tac (smf1 (CV c)) >>
  ForaR_tac d >>
  ForaL_tac (CV d) >>
  Ident_tac
;
(**!!!**)
val step1 = hd (fst (
  (
  ForaL_tac (CV c) >>
  ExisR_tac (smf1 (CV c)) (*>>
  ForaR_tac d >>
  ForaL_tac (CV d) >>
  Ident_tac
  *)
  ) gelly_goal2
));

val _ = Goal_show step1; (*Good!*)

val gelly_thm2 = (prove gelly_tac2 gelly_goal2);
val _ = show_proof gelly_thm2;
(**)
print "??? end\n";

(*
val _ = Goal_show gelly_goal2;

val step1 = hd (fst (
((*ImplR_tac >>*)
 ForaL_tac (CV c) >>
 ExisR_tac (smf1 (CV c)) >>
 ForaR_tac d >>
 ForaL_tac (CV d) (*>>
 Ident_tac*)
) gelly_goal2
));

val _ = Goal_show step1; (*Good!*)
*)


print "??? start\n";
val someR = PS R CFree [(CSubst (x,CV x)), (CSubst (y,CV y))] (*CV x) (CV y*);
val shen_goal2:Goal = ([], (Exis y (Fora x (someR)))-->(Fora x (Exis y (someR))) );
fun shen_test2 () : unit = ps (
  ImplR_tac >>
  ForaR_tac x >>
  ExisL_tac y >>
  ExisR_tac (CV y) >>
  ForaL_tac (CV x) >>
  Ident_tac
) shen_goal2;
val _ = shen_test2 ();
print "??? end\n";

val step1 = hd (fst (
  (
    ImplR_tac >>
    ForaR_tac a >>
    ExisL_tac b >>
    ExisR_tac (CV b) (*>>
    ForaL_tac (CV a) >>
    Ident_tac*)
  ) shen_goal2
));

val _ = Goal_show step1; (*Good!*)

val step1 = hd (fst (
  (
    ImplR_tac >>
    ForaR_tac x >>
    ExisL_tac y >>
    ExisR_tac (CV y) >>
    ForaL_tac (CV x)
  ) shen_goal2
));
val _ = Goal_show step1; (* Also good! *)

val and_goal:Goal = ([], AA --> (AA /\ AA));
fun and_test () : unit = ps (
 ImplR_tac >>
 AndR_tac >|
 [
   Ident_tac,
   Ident_tac
 ]
) and_goal;
val _ = and_test ();

val nf2en_goal :Goal = ([], Neg (Fora x AA)--> Exis x (Neg AA));
val ne2fn_goal :Goal = ([], Neg (Exis x AA)--> Fora x (Neg AA));
val en2nf_goal :Goal = ([], Exis x (Neg AA)--> Neg (Fora x AA));
val fn2ne_goal :Goal = ([], Fora x (Neg AA)--> Neg (Exis x AA));

val nfn2e_goal :Goal = ([], Neg (Fora x(Neg AA)) --> Exis x AA);
val nen2f_goal :Goal = ([], Neg (Exis x(Neg AA)) --> Fora x AA);
val e2nfn_goal :Goal = ([], (Exis x AA) --> (Neg (Fora x(Neg AA))));
val f2nen_goal :Goal = ([], (Fora x AA) --> (Neg (Exis x(Neg AA))));

(* just showing syntax: *)
val epsilon_goal :Goal = ([], PS A CFree [(CSubst (x,Eps x AA))] --> Exis x AA);
val defined_goal :Goal = ([], CDefined (Eps x (Fora y (Neg (In (CV y) (CV x))))) );
Stmt_show epsilon_goal;
Stmt_show defined_goal;

fun drinker() = (
  let
    val ctx1 = [Exis w (In (CV w) tP)]


    val s03 = PROVED [Exis w (In (CV w) tP)]
    (Impl (Fora x (Neg longprop)) Bot) cheat_prf
    (*val s02' = PROVED [Exis w (In (CV w) tP)]
    (Neg (Fora x (Neg longprop)))*)
    val s02 = NegI ctx1 s03
    (* val s01' = (CHEAT1 w x y tP m) *)
    val imp = nan2e ctx1 x longprop
    val s01 = MP s02 imp
    val s00 = Ded s01
    val goal00 = ([], Impl (Exis w (In (CV w) tP)) (Exis x longprop))
  in
    (* Forward reasoning *)
    Thm_show s00;
    Thm_show s01;
    Thm_show imp;
    Thm_show s02;
    Thm_show s03; (*cheat*)
    (* Backward reasoning *)
    print "Goal00: "; Stmt_show goal00;
    ()
  end
)

(** Examples **)
(* to put them in one structure is better *)

(* We use closed formula AA just for being able to print
the statement of AtoA . Also (check te_prf) = te . *)

val p_AtoA_thm_old : Thm = (AtoA [] AA);
val p_AtoA_prf : Prf = (AtoA_prf [] AA);
val p_AtoA_thm : Thm = (check p_AtoA_prf);

fun p_exact_test () : unit = ps (exact p_AtoA_thm) p_AtoA_goal;

(*fun p_THEN_test () : unit = ps (THEN ImplR_tac Ident_tac) p_AtoA_goal;*)
fun p_THEN_test () : unit = ps (ImplR_tac >> Ident_tac) p_AtoA_goal;

val p_qqq1_goal : Goal = ([], Fora x (AA --> AA));
fun p_qqq1_test () : unit = ps ((ForaR_tac x) >> (ImplR_tac >> Ident_tac)) p_qqq1_goal;
val _ = p_qqq1_test ();




(*case  of
NONE => NONE
| SOME q =>

fun fu (ar:((GoalTree ref) option)*((GoalTree ref) option)) : (GoalTree ref) option =
(case ar of
(prev, cur) =>
(

)
)
;

foldr fu NONE gtrl*)



fun main() = (
  use_color();
  use_utf();
  let
    val u = ()
  in
    Fm_showDef Top;
    print "Axiom A0 (for any variable x): ";
    Thm_show (A0 [] x);
    print "Axiom scheme A1 (for any formulas A, B): ";
    Thm_show (A1 [] AA BB);
    print "Axiom scheme A2 (for any formulas A, B, C): ";
    Thm_show (A2 [] AA BB CC);
    (*let
      val s = input stdIn
    in
      (print (s^"\n"))
    end*)
    print "Theorem 1 (for any formula A): ";
    Thm_show p_AtoA_thm; (* AtoA *)
(*    show (nan2e [] x (CF A));
    Fm_show (DP_fm x y (CV m));
    Fm_show (a001 x y (CV m));
    Fm_show (a002 x y (CV m));
    Fm_show (a003 x y (CV m));
    Fm_show (a004 x y (CV m));*)
    (*Thm_show (CHEAT1 w x y (CV P) m);*)
    print "Drinker paradox: "; drinker();
    (*
    print_endl "\124 \120  "; (*\x1b(0\x$i\x1b(B*)
    print_endl "\124 \120";
    print_endl "\226\143\144";
    print_endl "\226\143\144";*)
    ()
  end
);

(* TACTICS TEMPORALLY NOT SUPPORTED *)
*)
(* --- main --- *)


fun main() = (
  use_color(); (**)
  show term (Class a (In (CV a) (CV b)));
  show fm (Neg (Exis b (In (CV b) (Class a (In (CV a) (CV b))))));
  (* REPL, but I think it would be better and handy just to use this file as a library for PolyML.
  In absence of "theorems as types" approach, this opens ability to write a code that proves false statements. Therefore writing the run-time part is inevitable for safety.
  
  Technically, for debug purposes, I can just write code outside the main, instead of compiling and running.(Not with REPL.)
  
  let
    val a = TextIO.inputLine TextIO.stdIn;
    val s = case a of SOME s => s | NONE => "!"
  in
    print s
  end;
  *)
  (*
  val _ = show tvar x;
  val _ = show term (CV x);
  val _ = show fm (In (CV a) (CV b));
  *)
  ()
);

**)

*********************************************************************)

