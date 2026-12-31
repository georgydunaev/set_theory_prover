(* program/mktds/mktds_proof_words.ML: recorded proofs of MKTDS as text for the proof checker that is written as a theory file
   (program/obt/checkers/mktds_checker.obt, format: mktds_checker.obt.dev.md). Load after mktds_recorder.ML, the libraries with the
   theorems, and obt/checkers/proof_words.ML. Untrusted: the checker checks the proofs, and tools/check_mktds_in_obt.py compares
   what it prints with the definitions, axioms and theorems of MKTDSPedestal. *)

structure MKTDSProofWords =
struct
  local
    open MKTDSLanguage
    structure K = MKTDSPedestal
    val (number, name) = (ProofWords.number, ProofWords.name)
    fun digits n = ProofWords.digits (IntInf.fromInt n)
    (* a metavariable for a variable begins with a question mark *)
    fun var_name (MV x) = "?" ^ x
      | var_name (V x) = if String.isPrefix "?" x then raise MKTDS ("the checker would read this name as a metavariable: " ^ x) else x
    val variable = name o var_name
    (* The nodes of expressions. [WHY] The steps of a proof share their formulas, so an expression that is the same object as before (pointerEq)
       is not gone through again. The place in the table is a hash of the symbols and sizes near the top. *)
    val places = 65536
    val seen : (expr * int) list array = Array.array (places, [])
    fun mix (a, h) = Word.fromInt a + h * 0w1000003
    fun text (s, h) = if s = "" then h else mix (size s, mix (Char.ord (String.sub (s, size s - 1)), mix (Char.ord (String.sub (s, size s div 2)), h)))
    fun hash depth (e, h) =
      case e of
        Var (V x) => text (x, h)
      | Var (MV x) => text (x, h + 0w1)
      | Meta (m, _) => text (m, h + 0w2)
      | Sub (e, _, _) => if depth = 0 then h else hash (depth - 1) (e, h + 0w3)
      | Node (s, _, es) => if depth = 0 then text (s, h) else List.foldl (hash (depth - 1)) (text (s, h)) es
    fun shorter (n, l) = if n = 0 then [] else case l of [] => [] | x :: l => x :: shorter (n - 1, l)
  in
    (* forget all nodes, for a text of its own *)
    fun reset () = (Array.modify (fn _ => []) seen; ProofWords.reset ())
    fun expr e =
      case e of
        Var _ => new_expr e
      | _ =>
          let
            val place = Word.toInt (Word.mod (hash 4 (e, 0w0), Word.fromInt places))
            val l = Array.sub (seen, place)
          in
            case List.find (fn (e', _) => PolyML.pointerEq (e, e')) l of
              SOME (_, n) => n
            | NONE => let val n = new_expr e in Array.update (seen, place, (e, n) :: shorter (7, Array.sub (seen, place))); n end
          end
    and new_expr e =
      case e of
        Var x => number "var" [variable x]
      | Node (s, xs, es) => number "node" (List.map expr es @ List.map variable xs @ [digits (length es), name s])
      | Meta (m, Term) => number "metaTerm" [name m]
      | Meta (m, Form) => number "metaForm" [name m]
      | Sub (e, t, x) => number "sub" [expr e, expr t, variable x]
    fun condition c =
      case c of
        Distinct (x, y) => number "distinct" [variable x, variable y]
      | NotFree (x, e) => number "notFree" [expr e, variable x]
      | FreeFor (t, x, e) => number "freeFor" [expr t, expr e, variable x]
    fun assignments ({vars, exprs} : assignment) =
      List.map (fn (m, y) => number "putVar" [name m, variable y]) vars @ List.map (fn (m, e) => number "put" [expr e, name m]) exprs

    (* What a rule was applied to, in the order in which the checker wants it: what is on the stack, then the names and numbers.
       proof: what gives the node of a premise *)
    fun step proof (rule, arguments) =
      let
        fun on_stack a =
          case a of
            K.Theorem th => [proof th] | K.Expr e => [expr e] | K.Condition c => [condition c] | K.Assignment a => assignments a
          | K.Variable _ => [] | K.Number _ => [] | K.Name _ => []
        val stack = List.concat (List.map on_stack arguments)
        val variables = List.mapPartial (fn K.Variable x => SOME (variable x) | _ => NONE) arguments
        val names = List.mapPartial (fn K.Name n => SOME (name n) | _ => NONE) arguments
        (* the pedestal counts the members of a list of formulas from 1, the checker from 0 *)
        val numbers = List.mapPartial (fn K.Number i => SOME (digits (i - 1)) | _ => NONE) arguments
        fun counted n = [digits (length stack - n)]
      in
        case rule of
          "axiom" => number "instance" (stack @ counted 0 @ names)
        | "andI" => number rule (stack @ counted 0)
        | "orI" => number rule (stack @ numbers @ counted 1)
        | "orE" => number rule (stack @ counted 2)
        | "with_conditions" => number rule (stack @ counted 1)
        | "instantiate" => number rule (stack @ counted 1)
        | _ => number rule (stack @ variables @ numbers @ names)
      end
    (* What a theorem says, taken from the axiom n of the text, which has the hypotheses of the theorem as premises (lasting) *)
    fun cited n th =
      List.foldl (fn (h, p) => number "impE" [p, number "assume" [expr h]]) (number "instance" [digits 0, name n]) (K.hyps th)
    (* the nodes of that axiom: its formula and its conditions *)
    fun stated th = List.foldr (fn (h, p) => number "node" [expr h, p, digits 2, name "Imp"]) (expr (K.concl th)) (K.hyps th) :: List.map condition (K.conds th)
    (* the proof p of th with the hypotheses as premises *)
    fun lasting (th, p) = List.foldr (fn (h, p) => number "impI" [expr h, p]) p (K.hyps th)
    (* [WHY] The numbers of the theorems go on when a test makes new ones, so the table grows. *)
    val done : int option array ref = ref (Array.array (1024, NONE))
    fun proof th =
      let
        val i = K.number th
        val size = Array.length (!done)
        val _ = if i < size then ()
                else let val more = Array.array (2 * i, NONE) in Array.copy {src = !done, dst = more, di = 0}; done := more end
      in
        case Array.sub (!done, i) of
          SOME n => n
        | NONE => let val n = step proof (K.step th) in Array.update (!done, i, SOME n); n end
      end

    (* ---- the lines that the checker has to print ---- *)
    fun shown_var x = (case x of V _ => " '" ^ var_name x | MV _ => " " ^ var_name x)
    fun shown e =
      case e of
        Var x => shown_var x
      | Node (s, xs, es) => " (" ^ s ^ String.concat (List.map shown_var xs @ List.map shown es) ^ ")"
      | Meta (m, Term) => " $" ^ m
      | Meta (m, Form) => " %" ^ m
      | Sub (e, t, x) => " [" ^ shown e ^ shown t ^ shown_var x ^ "]"
    fun shown_condition c =
      " if" ^ (case c of
        Distinct (x, y) => " distinct" ^ shown_var x ^ shown_var y
      | NotFree (x, e) => " notFree" ^ shown_var x ^ shown e
      | FreeFor (t, x, e) => " freeFor" ^ shown t ^ shown_var x ^ shown e)
    fun line (word, n, cs, p) = word ^ " " ^ n ^ " :" ^ shown p ^ String.concat (List.map shown_condition cs) ^ "\n"
    fun theorem_line (n, th) = line (if K.is_theorem th then "theorem" else "scheme", n, K.conds th, K.concl th)
    fun definition_line ({name, args, body, ...} : definition) =
      "define " ^ name ^ String.concat (List.map (fn a => " $" ^ a) args) ^ " :" ^ shown body ^ "\n"

    (* the definitions that the checker begins with (firstDefinitions) *)
    val first = ["isSet", "Subclass", "empty_class", "upair", "singleton", "pair", "bit0", "bit1", "code_var", "code_const", "code_app",
                 "code_bind", "NotFreeIn", "FreeForIn"]

    (* these definitions, the axioms, more axioms and theorems, given as the nodes that stand before their names, in proofs.txt; what the checker
       has to print for them in theorems.txt, where lines are the lines of the theorems, and those of the other axioms if there are any *)
    fun write folder definitions (more_axioms, theorems) lines =
      let
        fun file name f = let val out = TextIO.openOut (folder ^ "/" ^ name) in f out; TextIO.closeOut out end
        val (known, others) = List.partition (fn d : definition => member (#name d) first) definitions
        fun definition ({name, args, body, ...} : definition) =
          ([expr body], String.concat (List.map (fn a => "'" ^ a ^ " ") args) ^ "'" ^ name ^ " define")
        fun axiom (n, cs, p) = (expr p :: List.map condition cs, "'" ^ n ^ " axiom")
        fun ended word (n, nodes) = (nodes, "'" ^ n ^ " " ^ word)
      in
        file "proofs.txt" (fn out => ProofWords.write out (fn _ => ("keep", "ref"))
          (List.map definition others @ List.map axiom K.axioms
           @ List.map (ended "axiom") more_axioms @ List.map (ended "theorem") theorems));
        file "theorems.txt" (fn out => List.app (fn s => TextIO.output (out, s))
          (List.map definition_line (known @ others) @ List.map (fn (n, cs, p) => line ("axiom", n, cs, p)) K.axioms
           @ lines @ ["end\n"]))
      end
    fun export folder theorems = 
      write folder (K.definitions ()) ([], List.map (fn (n, th) => (n, [proof th])) theorems) (List.map theorem_line theorems)
  end
end;
