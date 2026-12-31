(* program/mktds/mktds_recorder.ML: MKTDSPedestal with a record of the step that made each theorem. For the export of the proofs
   (mktds_proof_words.ML): load after mktds_pedestal.ML and before every other library, which needs no change.
   Untrusted: the pedestal inside makes each theorem, and the checker that reads the record makes it again. *)

structure MKTDSPedestal :>
sig
  include MKTDS_PEDESTAL
  (* what a rule was applied to, in the order of its arguments *)
  datatype argument =
      Theorem of thm | Expr of MKTDSLanguage.expr | Variable of MKTDSLanguage.var | Number of int | Name of string
    | Condition of MKTDSLanguage.cond | Assignment of MKTDSLanguage.assignment
  val step : thm -> string * argument list                                       (* the name of the rule in MKTDS_PEDESTAL *)
  val number : thm -> int                                                        (* 1 for the first application of a rule, 2 for the next one ... *)
  val steps : unit -> int
  (* What is done with each step when it is made. At first it is kept for `step`; mktds_proof_parts.ML puts a function here that keeps less. *)
  val record : (thm * (string * argument list) -> unit) ref
end =
struct
  open MKTDSLanguage
  structure K = MKTDSPedestal
  datatype thm = Thm of int * K.thm
  datatype argument =
      Theorem of thm | Expr of expr | Variable of var | Number of int | Name of string
    | Condition of cond | Assignment of assignment
  val count = ref 0
  fun steps () = !count
  fun number (Thm (i, _)) = i
  fun inner (Thm (_, th)) = th
  (* [WHY] The steps are not in the theorems: a library keeps its theorems, and with them every step would stay in memory. *)
  val kept : (string * argument list) array ref = ref (Array.array (1024, ("", [])))
  fun step th = Array.sub (!kept, number th)
  fun keep (th, s) =
    let
      val i = number th
      val () = if i < Array.length (!kept) then ()
               else let val more = Array.array (2 * i, ("", [])) in Array.copy {src = !kept, dst = more, di = 0}; kept := more end
    in Array.update (!kept, i, s) end
  val record = ref keep
  fun made rule arguments th =
    let val () = count := !count + 1; val new = Thm (!count, th) in !record (new, (rule, arguments)); new end
  val (definitions, definition_of, axioms) = (K.definitions, K.definition_of, K.axioms)
  val (sort_of, define, statement) = (K.sort_of, K.define, K.statement)
  val (conds, hyps, concl, is_theorem) = (K.conds o inner, K.hyps o inner, K.concl o inner, K.is_theorem o inner)

  fun axiom n a = made "axiom" [Name n, Assignment a] (K.axiom n a)
  fun definition n xs = made "definition" (Name n :: List.map Variable xs) (K.definition n xs)
  fun assume p = made "assume" [Expr p] (K.assume p)
  fun andI ths = made "andI" (List.map Theorem ths) (K.andI (List.map inner ths))
  fun orI i ps s = made "orI" (Number i :: List.map Expr ps @ [Theorem s]) (K.orI i ps (inner s))
  fun orE r s cases = made "orE" (Expr r :: Theorem s :: List.map Theorem cases) (K.orE r (inner s) (List.map inner cases))
  fun andE i s = made "andE" [Number i, Theorem s] (K.andE i (inner s))

  fun one name rule s = made name [Theorem s] (rule (inner s))
  fun two name rule s t = made name [Theorem s, Theorem t] (rule (inner s) (inner t))
  val (impE, notE, iffI, exE) = (two "impE" K.impE, two "notE" K.notE, two "iffI" K.iffI, two "exE" K.exE)
  val (allSetE, allInE, exInE) = (two "allSetE" K.allSetE, two "allInE" K.allInE, two "exInE" K.exInE)
  val (iffE1, iffE2, exUniqueE1) = (one "iffE1" K.iffE1, one "iffE2" K.iffE2, one "exUniqueE1" K.exUniqueE1)
  val discharge = two "discharge" K.discharge

  fun impI p s = made "impI" [Expr p, Theorem s] (K.impI p (inner s))
  fun notI p s = made "notI" [Expr p, Theorem s] (K.notI p (inner s))
  fun allE t s = made "allE" [Expr t, Theorem s] (K.allE t (inner s))
  fun allI x s = made "allI" [Variable x, Theorem s] (K.allI x (inner s))
  fun allSetI x s = made "allSetI" [Variable x, Theorem s] (K.allSetI x (inner s))
  fun allInI x a s = made "allInI" [Variable x, Expr a, Theorem s] (K.allInI x a (inner s))
  fun exI x p t s = made "exI" [Variable x, Expr p, Expr t, Theorem s] (K.exI x p t (inner s))
  fun exUniqueI x p t s u =
    made "exUniqueI" [Variable x, Expr p, Expr t, Theorem s, Theorem u] (K.exUniqueI x p t (inner s) (inner u))
  fun exUniqueE2 a b s t u =
    made "exUniqueE2" [Expr a, Expr b, Theorem s, Theorem t, Theorem u] (K.exUniqueE2 a b (inner s) (inner t) (inner u))
  fun exInI x p s t = made "exInI" [Variable x, Expr p, Theorem s, Theorem t] (K.exInI x p (inner s) (inner t))
  fun with_conditions cs s = made "with_conditions" (List.map Condition cs @ [Theorem s]) (K.with_conditions cs (inner s))
  fun instantiate a s = made "instantiate" [Assignment a, Theorem s] (K.instantiate a (inner s))
end;
