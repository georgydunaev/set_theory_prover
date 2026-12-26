(**
  set_theory_prover/program/mktd3/pedestal/dependent_syntax.ML
  Abstract Syntax Tree for the Obelisk Dependent Functional Language.

  A functional programming language with Standard ML concrete syntax,
  where types can depend on other types and on values:
    - Pi types:   Pi (x : A) -> B(x)    (Dependent function type)
    - Sigma types: Sigma (x : A) * B(x)   (Dependent pair type)
    - Equality:   Id A x y              (Type depending on values x and y)
    - Sorts:      LargeType i, SmallType i, SetSort, Class, Prop (FACTBOOK, "Four meanings of Type")
**)

(* [WHY] Selected checking (tools/check_selected.sh, shared/libs/check_selection.ML): the driver sets
   this hook to CheckSelection.wants before loading verified_theorems.ML, which then checks only
   the selected records and what they use. Every other loader leaves it NONE: full check. *)
val mktd3CheckSelection : (string -> bool) option ref = ref NONE;

structure DependentSyntax =
struct

  (* [WHY] The words for the type hierarchies and for the sort of sets are written once, here: the lexer reads them, the
     printer writes them and shared/libs/notation.ML names them (principle 7). "Type" alone is the sort of
     all types (FACTBOOK, "Four meanings of Type"); it is not a sort of the calculus.
     The sort TSet is not written Set: that is the predicate Const "isSet" ("is a set"), and printed
     text must say which of the two is meant (#8431). *)
  val largeTypeWord = "LargeType"
  val smallTypeWord = "SmallType"
  val setSortWord = "SetSort"

  (* [WHY] Levels and literals are mathematical numbers, so IntInf.int, which has no largest value; an SML int may have
     63 bits (decision mktd3/number-types). Positions, arities and step limits are int. *)
  datatype Term =
      Universe of IntInf.int                 (* large types LargeType 0, LargeType 1, ...; checker rejects negative indices *)
    | SmallUniverse of IntInf.int            (* small types SmallType 0, 1, ...: model U_n, a set (#8228) *)
    | TProp                                  (* Universe of propositions *)
    | TSet                                   (* Sort of sets *)
    | TClass                                 (* Sort of classes *)
    | TSum of Term * Term
    | InL of Term * Term * Term
    | InR of Term * Term * Term
    | SumRec of Term * Term * Term * Term * Term * Term
    | TTree of Term
    | Leaf of Term * Term
    | Branch of Term * Term * Term
    | TreeRec of Term * Term * Term * Term * Term
      (* tree_rec A P leafCase branchCase tree; branch case receives l,r,IHl,IHr *)
    (* W-types (#8226; foundations, rules of W-types): W A B with the
       family B : A -> Type given as a term; sup A B a s; wrec A B P e t *)
    | TW of Term * Term
    | Sup of Term * Term * Term * Term
    | WRec of Term * Term * Term * Term * Term
    | TList of Term
    | Nil of Term
    | Cons of Term * Term * Term
    | ListRec of Term * Term * Term * Term * Term
      (* list_rec A P base step xs; step : Pi h:A. Pi t:List A. P t -> P(cons A h t) *)
    | TNat                                   (* Primitive natural numbers type *)
    | Var of string                          (* Variable reference: x, y, z *)
    | Const of string                        (* Constant / Axiom witness *)
    | NatLit of IntInf.int                   (* 0, 1, 2, ...; checker rejects negative integers *)
    | Succ of Term                           (* Successor value: succ n *)
    | Pi of string * Term * Term             (* Pi (x : A) -> B(x) *)
    | Sigma of string * Term * Term          (* Sigma (x : A) * B(x) *)
    | Id of Term * Term * Term               (* Id A x y (Type depending on values x and y!) *)
    | Lam of string * Term * Term            (* fn (x : A) => e *)
    | App of Term * Term                     (* e1 e2 *)
    | Pair of Term * Term                    (* pair e1 e2 or (e1, e2) *)
    | Fst of Term                            (* fst p *)
    | Snd of Term                            (* snd p *)
    | Transport of Term * Term * Term * Term * Term * Term
      (* transport A P x y e px : P y, restricted to P : A -> Prop *)
    | Refl of Term                           (* refl x : Id A x x *)
    | NatRec of Term * Term * Term * Term     (* nat_rec P base step target *)
    | Let of string * Term * Term * Term     (* let val x : ty = e1 in e2 end *)

  datatype Decl =
      ValDecl of string * Term * Term        (* val x : ty = e; *)
    | FunDecl of string * (string * Term) list * Term * Term (* fun f (x:A) (y:B) : ret = body; *)
    | TypeDecl of string * (string * Term) list * Term       (* type T (x:A) = body; *)

  (* [WHY] #8231: one generic traversal. f decides a node (SOME replacement) or lets the map go
     into its children (NONE); binders are not renamed, so f must respect them itself. *)
  fun mapTerm (f: Term -> Term option) (t: Term) : Term =
    case f t of
      SOME u => u
    | NONE =>
        let val m = mapTerm f in
        case t of
          TSum (a, b) => TSum (m a, m b)
        | InL (a, b, x) => InL (m a, m b, m x)
        | InR (a, b, x) => InR (m a, m b, m x)
        | SumRec (a, b, p, l, r, v) => SumRec (m a, m b, m p, m l, m r, m v)
        | TTree a => TTree (m a)
        | Leaf (a, x) => Leaf (m a, m x)
        | Branch (a, l, r) => Branch (m a, m l, m r)
        | TreeRec (a, p, l, b, x) => TreeRec (m a, m p, m l, m b, m x)
        | TW (a, b) => TW (m a, m b)
        | Sup (a, b, x, u) => Sup (m a, m b, m x, m u)
        | WRec (a, b, p, e, x) => WRec (m a, m b, m p, m e, m x)
        | TList a => TList (m a)
        | Nil a => Nil (m a)
        | Cons (a, h, tl) => Cons (m a, m h, m tl)
        | ListRec (a, p, b, st, x) => ListRec (m a, m p, m b, m st, m x)
        | Succ n => Succ (m n)
        | Pi (x, a, b) => Pi (x, m a, m b)
        | Sigma (x, a, b) => Sigma (x, m a, m b)
        | Id (a, u, w) => Id (m a, m u, m w)
        | Lam (x, a, b) => Lam (x, m a, m b)
        | App (u, w) => App (m u, m w)
        | Pair (u, w) => Pair (m u, m w)
        | Fst e => Fst (m e)
        | Snd e => Snd (m e)
        | Transport (a, p, x, y, e, px) => Transport (m a, m p, m x, m y, m e, m px)
        | Refl e => Refl (m e)
        | NatRec (p, b, st, x) => NatRec (m p, m b, m st, m x)
        | Let (x, ty, e1, e2) => Let (x, m ty, m e1, m e2)
        | _ => t
        end

  type Program = Decl list

  (* Pretty printer *)
  fun termToString (t: Term) : string =
    case t of
      Universe i => largeTypeWord ^ " " ^ IntInf.toString i
    | SmallUniverse i => smallTypeWord ^ " " ^ IntInf.toString i
    | TProp => "Prop"
    | TSet => setSortWord
    | TClass => "Class"
    | TNat => "Nat"
    | TSum (a, b) => "(Sum " ^ termToString a ^ " " ^ termToString b ^ ")"
    | InL (a, b, x) => "(inl " ^ String.concatWith " " (List.map termToString [a, b, x]) ^ ")"
    | InR (a, b, x) => "(inr " ^ String.concatWith " " (List.map termToString [a, b, x]) ^ ")"
    | SumRec (a, b, p, l, r, v) => "(sum_rec " ^ String.concatWith " " (List.map termToString [a, b, p, l, r, v]) ^ ")"
    | TTree a => "(Tree " ^ termToString a ^ ")"
    | Leaf (a, x) => "(leaf " ^ termToString a ^ " " ^ termToString x ^ ")"
    | Branch (a, l, r) => "(branch " ^ String.concatWith " " (List.map termToString [a, l, r]) ^ ")"
    | TW (a, b) => "(W " ^ termToString a ^ " " ^ termToString b ^ ")"
    | Sup (a, b, x, s) => "(sup " ^ String.concatWith " " (List.map termToString [a, b, x, s]) ^ ")"
    | WRec (a, b, p, e, t) => "(wrec " ^ String.concatWith " " (List.map termToString [a, b, p, e, t]) ^ ")"
    | TreeRec (a, p, l, b, t) => "(tree_rec " ^ String.concatWith " " (List.map termToString [a, p, l, b, t]) ^ ")"
    | TList a => "(List " ^ termToString a ^ ")"
    | Nil a => "(nil " ^ termToString a ^ ")"
    | Cons (a, h, t) => "(cons " ^ String.concatWith " " (List.map termToString [a, h, t]) ^ ")"
    | ListRec (a, p, b, s, t) => "(list_rec " ^ String.concatWith " " (List.map termToString [a, p, b, s, t]) ^ ")"
    | Var x => x
    | Const c => c
    | NatLit n => IntInf.toString n
    | Succ n => "(succ " ^ termToString n ^ ")"
    | Pi (x, a, b) =>
        "(Pi (" ^ x ^ " : " ^ termToString a ^ ") -> " ^ termToString b ^ ")"
    | Sigma (x, a, b) =>
        "(Sigma (" ^ x ^ " : " ^ termToString a ^ ") * " ^ termToString b ^ ")"
    | Id (a, x, y) =>
        "(Id " ^ termToString a ^ " " ^ termToString x ^ " " ^ termToString y ^ ")"
    | Lam (x, a, body) =>
        "(fn (" ^ x ^ " : " ^ termToString a ^ ") => " ^ termToString body ^ ")"
    | App (e1, e2) =>
        "(" ^ termToString e1 ^ " " ^ termToString e2 ^ ")"
    | Pair (e1, e2) =>
        "(" ^ termToString e1 ^ ", " ^ termToString e2 ^ ")"
    | Fst e => "(fst " ^ termToString e ^ ")"
    | Snd e => "(snd " ^ termToString e ^ ")"
    | Transport (a, p, x, y, e, px) =>
        "(transport " ^ String.concatWith " " (List.map termToString [a, p, x, y, e, px]) ^ ")"
    | Refl x => "(refl " ^ termToString x ^ ")"
    | NatRec (p, b, s, t) =>
        "(nat_rec " ^ termToString p ^ " " ^ termToString b ^ " " ^
        termToString s ^ " " ^ termToString t ^ ")"
    | Let (x, ty, e1, e2) =>
        "let val " ^ x ^ " : " ^ termToString ty ^ " = " ^ termToString e1 ^
        " in " ^ termToString e2 ^ " end"

end;
