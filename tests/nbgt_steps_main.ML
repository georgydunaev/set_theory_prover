(* tests/nbgt_steps_main.ML: a program about nbgt/nbgt_pedestal.ML that runs in Standard ML and, after tools/sml_to_obt.py, as a
   theory file. tests/test_sml_to_obt.py gives both the same input and compares what they print. Each line is a list of words, the
   format of nbgt/nbgt_proof_words.ML; the answer is the theorem on top of the stack or the message of the exception. *)
structure NBGTStepsMain =
struct
  open NBGTLanguage
  structure K = NBGTPedestal
  datatype item = Number of int | Name of string | T of term | F of form | P of K.thm
  exception Stuck of string

  fun split c l =
    let
      fun word (acc, []) = [List.rev acc]
        | word (acc, d :: ds) = if d = c then List.rev acc :: word ([], ds) else word (d :: acc, ds)
    in word ([], l) end
  fun number cs = List.foldl (fn (c, n) => 10 * n + (Char.ord c - 48)) 0 cs
  fun show (Bound n) = Int.toString n
    | show (Free x) = "'" ^ x
    | show (App (f, ts)) = "(" ^ String.concatWith " " (f :: List.map show ts) ^ ")"
  fun line p =
    case p of
      Bot => "(bot)"
    | In (s, t) => "(in " ^ show s ^ " " ^ show t ^ ")"
    | Eq (s, t) => "(eq " ^ show s ^ " " ^ show t ^ ")"
    | Imp (a, b) => "(imp " ^ line a ^ " " ^ line b ^ ")"
    | All a => "(all " ^ line a ^ ")"

  (* n terms from the stack in front of ts *)
  fun terms 0 ts stack = (ts, stack)
    | terms n ts (T t :: stack) = terms (n - 1) (t :: ts) stack
    | terms _ _ _ = raise Stuck "a term is needed"
  fun step w stack =
    case (w, stack) of
      ("bound", Number n :: s) => T (Bound n) :: s
    | ("free", Name x :: s) => T (Free x) :: s
    | ("app", Name f :: Number n :: s) => let val (ts, rest) = terms n [] s in T (App (f, ts)) :: rest end
    | ("bot", s) => F Bot :: s
    | ("in", T b :: T a :: s) => F (In (a, b)) :: s
    | ("eq", T b :: T a :: s) => F (Eq (a, b)) :: s
    | ("imp", F b :: F a :: s) => F (Imp (a, b)) :: s
    | ("all", F a :: s) => F (All a) :: s
    | ("axiom", Name a :: s) => P (K.axiom a) :: s
    | ("weakening", F q :: F p :: s) => P (K.weakening p q) :: s
    | ("frege", F r :: F q :: F p :: s) => P (K.frege p q r) :: s
    | ("double_negation", F p :: s) => P (K.double_negation p) :: s
    | ("instantiation", Name x :: T t :: F p :: s) => P (K.instantiation x p t) :: s
    | ("quantified_implication", Name x :: F q :: F p :: s) => P (K.quantified_implication x p q) :: s
    | ("refl", T t :: s) => P (K.refl t) :: s
    | ("leibniz", Name x :: T b :: T a :: F p :: s) => P (K.leibniz x p a b) :: s
    | ("mp", P b :: P a :: s) => P (K.mp a b) :: s
    | ("gen", Name x :: P a :: s) => P (K.gen x a) :: s
    | _ => raise Stuck ("the word " ^ w)
  fun read w stack =
    case w of
      [] => stack
    | #"'" :: cs => Name (String.implode cs) :: stack
    | c :: _ => if Char.isDigit c then Number (number w) :: stack else step (String.implode w) stack
  fun answer l =
    (case List.foldl (fn (w, s) => read w s) [] (split #" " l) of
       [P a] => line (K.concl a)
     | [] => "nothing"
     | s => Int.toString (List.length s) ^ " items")
    handle NBGT m => "NBGT " ^ m | Stuck m => "Stuck " ^ m | _ => "another exception"
  (* what the values of the pedestal are *)
  fun abbreviation {name, params, body} shown = name ^ " " ^ String.concatWith " " params ^ " " ^ shown body ^ "\n"
  fun values () =
    String.concat (List.map (fn a => abbreviation a show) term_abbreviations @ List.map (fn a => abbreviation a line) abbreviations
      @ List.map (fn (n, p) => n ^ " " ^ line p ^ "\n") axioms)
  fun main "" = values ()
    | main input = String.concat (List.map (fn l => answer l ^ "\n") (split #"\n" (String.explode input)))
end;
