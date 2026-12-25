(**
  set_theory_prover/program/mktd3/compiler/compiler_printer.ML
  Prints programs of the intermediate language as Standard ML or as CakeML.

  Both targets get the same program: only functions, case distinctions, datatypes and integer
  arithmetic of the subset that the two languages share. The concrete syntax differs in the few
  places listed in `Target` (datatype declarations, constructors, the name of the integer type).
  Natural numbers are unbounded integers; a generated function expects arguments that are not
  negative and then produces only such numbers.
**)

structure CompilerPrinter =
struct

  open CompilerIR
  val size = String.size                     (* CompilerIR.size counts the nodes of a term *)

  datatype Target = StandardML | CakeML

  (* Constructor applied to printed arguments; also used for patterns. *)
  fun constructor _ c [] = c
    | constructor _ c [a] = c ^ " " ^ a
    | constructor StandardML c args = c ^ " (" ^ String.concatWith ", " args ^ ")"
    | constructor CakeML c args = c ^ " " ^ String.concatWith " " args

  fun atomTy target ty =
    case ty of
      TyFun _ => "(" ^ showTy target ty ^ ")"
    | TyPair _ => "(" ^ showTy target ty ^ ")"
    | _ => showTy target ty
  and showTy target ty =
    case ty of
      TyNat => "nat"
    | TyUnit => "unit"
    | TyVar a => "'" ^ a
    | TyFun (a, b) => (case a of TyFun _ => atomTy target a | _ => showTy target a)
                      ^ " -> " ^ showTy target b
    | TyPair (a, b) => atomTy target a ^ " * " ^ atomTy target b
    | TySum (a, b) => "(" ^ showTy target a ^ ", " ^ showTy target b ^ ") either"
    | TyList a => atomTy target a ^ " list"
    | TyTree a => atomTy target a ^ " tree"

  fun hasTyVar ty =
    case ty of
      TyVar _ => true
    | TyFun (a, b) => hasTyVar a orelse hasTyVar b
    | TyPair (a, b) => hasTyVar a orelse hasTyVar b
    | TySum (a, b) => hasTyVar a orelse hasTyVar b
    | TyList a => hasTyVar a
    | TyTree a => hasTyVar a
    | _ => false

  (* CakeML has no type variables in annotations, so such an annotation is left out there. *)
  fun annotated target (x, ty) =
    if target = CakeML andalso hasTyVar ty then NONE else SOME (x ^ " : " ^ showTy target ty)
  fun parameter target (x, ty) =
    case annotated target (x, ty) of SOME s => "(" ^ s ^ ")" | NONE => x

  (* ---- Layout: a document is printed on one line if it fits, otherwise broken ---- *)

  val width = 92
  fun spaces n = String.implode (List.tabulate (n, fn _ => #" "))

  (* A printed expression: its lines, without indentation. *)
  fun fits lines = case lines of [l] => true | _ => false
  fun indent n = List.map (fn l => spaces n ^ l)
  fun mapLast f [] = []
    | mapLast f [l] = [f l]
    | mapLast f (l :: ls) = l :: mapLast f ls
  fun mapFirst f [] = []
    | mapFirst f (l :: ls) = f l :: ls
  fun enclose a b lines = mapLast (fn l => l ^ b) (mapFirst (fn l => a ^ l)
                            (case lines of [] => [""] | l :: ls => l :: indent (size a) ls))
  (* Join blocks with one space if everything fits on one line; otherwise stack them. *)
  fun fill room hang blocks =
    let val one = String.concatWith " " (List.concat blocks)
    in if List.all fits blocks andalso size one <= room then [one]
       else case blocks of
              [] => []
            | b :: bs => b @ List.concat (List.map (indent hang) bs)
    end

  (* Precedence: 0 anything, 1 operand of a tuple or a test, 2 left of ::, 3 sum, 4 product,
     5 function position, 6 argument. fn, let and case are parenthesised above 0, except that
     let ... end is closed and needs none. *)
  fun expression target =
    let
      val con = constructor target
      fun paren level need room print =
        if level > need then enclose "(" ")" (print (room - 2)) else print room
      fun infixed level room own left right (a, opr, b) =
        paren level own room (fn room =>
          let val x = pr left (room - 2) a
              val y = pr right (room - 2) b
              val one = String.concatWith " " (x @ [opr] @ y)
          in if fits x andalso fits y andalso size one <= room then [one]
             else mapLast (fn l => l ^ " " ^ opr) x @ y end)
      and application level room f args =
        paren level 5 room (fn room =>
          fill room 2 (pr 5 room f :: List.map (pr 6 (room - 2)) args))
      and built level room c args =
        case (target, args) of
          (StandardML, [a, b]) =>
            paren level 5 room (fn room =>
              mapFirst (fn l => c ^ " " ^ l)
                (case tuple (room - size c - 1) (a, b) of
                   [] => [] | l :: ls => l :: indent (size c + 1) ls))
        | _ => application level room (Global (c, [])) args
      and tuple room (a, b) =
        let val x = pr 1 (room - 2) a
            val y = pr 1 (room - 2) b
            val one = String.concatWith ", " (x @ y)
        in if fits x andalso fits y andalso size one + 2 <= room then ["(" ^ one ^ ")"]
           else enclose "(" "," x @ indent 1 (mapLast (fn l => l ^ ")") y) end
      and cases room scrutinee branches =
        let
          fun arm lead (p, e) =
            let val head = lead ^ p ^ " =>"
                val body = pr 1 (room - 6) e
            in if fits body andalso size head + 1 + size (hd body) <= room
               then [head ^ " " ^ hd body] else head :: indent 6 body end
          val heads = pr 0 (room - 8) scrutinee
          val top = if fits heads then ["(case " ^ hd heads ^ " of"]
                    else enclose "(case " " of" heads
          fun arms _ [] = []
            | arms lead (b :: bs) = arm lead b @ arms " | " bs
        in mapLast (fn l => l ^ ")") (top @ arms "   " branches) end
      (* The elements of a list that ends in []. *)
      and listOf (Cons (a, b)) = Option.map (fn items => a :: items) (listOf b)
        | listOf (Nil _) = SOME []
        | listOf _ = NONE
      and separated room blocks =
        let
          fun commas [] = []
            | commas [b] = [b]
            | commas (b :: bs) = mapLast (fn l => l ^ ",") b :: commas bs
        in fill room 0 (commas blocks) end
      (* Collect nested lets into one. *)
      and lets (Let (x, a, b)) = let val (bs, e) = lets b in ((x, a) :: bs, e) end
        | lets e = ([], e)
      and pr level room e =
        case e of
          Var x => [x]
        | Global (g, _) => [g]
        | Unit => ["()"]
        | Lit n => [IntInf.toString n]
        | Plus (a, b) => infixed level room 3 3 4 (a, "+", b)
        | Times (a, b) => infixed level room 4 4 5 (a, "*", b)
        | Pred a => infixed level room 3 3 4 (a, "-", Lit 1)
        | Cons (a, b) =>
            (case listOf e of
               SOME items => enclose "[" "]" (separated (room - 2) (List.map (pr 1 (room - 2)) items))
             | NONE => infixed level room 2 3 2 (a, "::", b))
        | Nil _ => ["[]"]
        | Pair (a, b) => tuple room (a, b)
        | Fst a => application level room (Global ("fst", [])) [a]
        | Snd a => application level room (Global ("snd", [])) [a]
        | InL (_, a) => built level room "Left" [a]
        | InR (_, a) => built level room "Right" [a]
        | Leaf a => built level room "Leaf" [a]
        | Branch (a, b) => built level room "Branch" [a, b]
        | Lam (x, b) =>
            paren level 0 room (fn room =>
              let val head = "fn " ^ parameter target x ^ " =>"
                  val body = pr 0 (room - 2) b
              in if fits body andalso size head + 1 + size (hd body) <= room
                 then [head ^ " " ^ hd body] else head :: indent 2 body end)
        | App _ => let val (f, args) = spine e in application level room f args end
        | Let _ =>
            let
              val (bs, body) = lets e
              fun one ((x, t), a) =
                let val head = "val " ^ (case annotated target (x, t) of SOME s => s | NONE => x) ^ " ="
                    val value = pr 0 (room - 4) a
                in if fits value andalso size head + 1 + size (hd value) <= room - 2
                   then [head ^ " " ^ hd value] else head :: indent 2 value end
            in ["let"] @ indent 2 (List.concat (List.map one bs)) @ ["in"]
               @ indent 2 (pr 0 (room - 2) body) @ ["end"] end
        | IfZero (n, a, b) =>
            let
              val test = pr 3 (room - 10) n
              val x = pr 1 (room - 2) a
              val y = pr 1 (room - 2) b
              val inner =
                if fits test andalso fits x andalso fits y andalso
                   size (hd test) + size (hd x) + size (hd y) + 22 <= room
                then ["if " ^ hd test ^ " = 0 then " ^ hd x ^ " else " ^ hd y]
                else enclose "if " " = 0 then" test @ indent 2 x @ ["else"] @ indent 2 y
            in if level > 0 then enclose "(" ")" inner else inner end
        | CaseList (t, b, ((h, _), (l, _), s)) =>
            cases room t [("[]", b), (h ^ " :: " ^ l, s)]
        | CaseSum (t, ((x, _), a), ((y, _), b)) =>
            cases room t [(con "Left" [x], a), (con "Right" [y], b)]
        | CaseTree (t, ((x, _), a), ((l, _), (r, _), b)) =>
            cases room t [(con "Leaf" [x], a), (con "Branch" [l, r], b)]
        | CaseNat _ => raise Internal "the printer received a case distinction on numbers"
        | _ => raise Internal "the printer received a recursor"
    in pr end

  fun definition target ({name, params, result, body, ...} : Def) =
    let
      val ty = if target = CakeML andalso hasTyVar result then "" else " : " ^ showTy target result
      val start = (if null params then "val " else "fun ") ^ name
      val inputs = List.map (parameter target) params
      val one = String.concatWith " " (start :: inputs) ^ ty ^ " ="
      (* A head that is too wide gets one line for each parameter. *)
      val (above, head) =
        if size one <= width orelse null params then ([], one)
        else let val rows = List.map (fn p => "    " ^ p) inputs
             in (start :: List.take (rows, length rows - 1), List.last rows ^ ty ^ " =") end
      val lines = expression target 0 (width - 2) body
      val close = if target = CakeML then ";" else ""
    in above @
       (case lines of
        [l] => if size head + 1 + size l <= width then [head ^ " " ^ l ^ close]
               else [head, "  " ^ l ^ close]
      | _ => head :: indent 2 (mapLast (fn l => l ^ close) lines))
    end

  (* ---- The declarations that the program needs ---- *)

  fun mentions test (defs : Def list) =
    let
      fun inTy t = test t orelse
        (case t of TyFun (a, b) => inTy a orelse inTy b
                 | TyPair (a, b) => inTy a orelse inTy b
                 | TySum (a, b) => inTy a orelse inTy b
                 | TyList a => inTy a
                 | TyTree a => inTy a
                 | _ => false)
      val sign = signatureOf defs
      (* Every type of a program is the type of some subexpression or of a binder. *)
      fun inExp env e =
        inTy (typeOf sign env e) orelse
        (case e of
           Lam (x, b) => inExp (x :: env) b
         | Let (x, a, b) => inExp env a orelse inExp (x :: env) b
         | CaseList (t, b, (h, l, s)) => inExp env t orelse inExp env b orelse inExp (h :: l :: env) s
         | CaseSum (t, (x, a), (y, b)) =>
             inExp env t orelse inExp (x :: env) a orelse inExp (y :: env) b
         | CaseTree (t, (x, a), (l, r, b)) =>
             inExp env t orelse inExp (x :: env) a orelse inExp (l :: r :: env) b
         | _ => List.exists (inExp env o #2) (#1 (parts e)))
    in List.exists (fn {params, result, body, ...} =>
         List.exists (inTy o #2) params orelse inTy result orelse inExp params body) defs end

  fun uses test (defs : Def list) =
    let fun inExp e = test e orelse List.exists (inExp o #2) (#1 (parts e))
    in List.exists (inExp o #body) defs end

  fun prelude target defs =
    (case target of StandardML => "type nat = IntInf.int" | CakeML => "type nat = int;") ::
    (if mentions (fn TySum _ => true | _ => false) defs
     then [case target of
             StandardML => "datatype ('a, 'b) either = Left of 'a | Right of 'b"
           | CakeML => "datatype ('a, 'b) either = Left 'a | Right 'b;"] else []) @
    (if mentions (fn TyTree _ => true | _ => false) defs
     then [case target of
             StandardML => "datatype 'a tree = Leaf of 'a | Branch of 'a tree * 'a tree"
           | CakeML => "datatype 'a tree = Leaf 'a | Branch ('a tree) ('a tree);"] else []) @
    (if uses (fn Fst _ => true | _ => false) defs
     then ["fun fst p = (case p of (x, _) => x)" ^ (if target = CakeML then ";" else "")] else []) @
    (if uses (fn Snd _ => true | _ => false) defs
     then ["fun snd p = (case p of (_, y) => y)" ^ (if target = CakeML then ";" else "")] else [])

  fun program target (defs : Def list) : string =
    String.concatWith "\n" (prelude target defs @ [""] @
      List.concat (List.map (fn d => definition target d @ [""]) defs))

  (* ---- A main function for native programs (Standard ML only) ---- *)

  (* It reads the Nat parameters of the entry from the command line and prints the result. *)
  fun mainFunction (entry : Def) : string =
    let
      fun printer ty =
        case ty of
          TyNat => "showNat"
        | TyUnit => "showUnit"
        | TyPair (a, b) => "(showPair " ^ printer a ^ " " ^ printer b ^ ")"
        | TySum (a, b) => "(showEither " ^ printer a ^ " " ^ printer b ^ ")"
        | TyList a => "(showList " ^ printer a ^ ")"
        | TyTree a => "(showTree " ^ printer a ^ ")"
        | TyFun _ => raise Unsupported ("a program cannot print the function that " ^ #name entry ^
                                        " returns")
        | TyVar _ => raise Unsupported (#name entry ^ " is polymorphic, so it cannot be a program")
      fun uncurry (TyFun (a, r)) = let val (ps, t) = uncurry r in (a :: ps, t) end
        | uncurry t = ([], t)
      val (args, result) = uncurry (funTy (#params entry) (#result entry))
      val _ = List.app (fn TyNat => () | _ => raise Unsupported ("a program takes its parameters " ^
                "from the command line, so they must be natural numbers: " ^ #name entry)) args
      val names = List.tabulate (length args, fn i => "a" ^ Int.toString (i + 1))
      fun needs f t = f t orelse (case t of TyPair (a, b) => needs f a orelse needs f b
                                          | TySum (a, b) => needs f a orelse needs f b
                                          | TyList a => needs f a | TyTree a => needs f a | _ => false)
      val helpers =
        ["fun showNat (n : nat) = IntInf.toString n"] @
        (if needs (fn TyUnit => true | _ => false) result then ["fun showUnit () = \"()\""] else []) @
        (if needs (fn TyPair _ => true | _ => false) result then
           ["fun showPair f g (a, b) = \"(\" ^ f a ^ \", \" ^ g b ^ \")\""] else []) @
        (if needs (fn TySum _ => true | _ => false) result then
           ["fun showEither f g s = (case s of Left a => \"inl \" ^ f a | Right b => \"inr \" ^ g b)"]
         else []) @
        (if needs (fn TyList _ => true | _ => false) result then
           ["fun showList f xs = \"[\" ^ String.concatWith \", \" (List.map f xs) ^ \"]\""] else []) @
        (if needs (fn TyTree _ => true | _ => false) result then
           ["fun showTree f t =",
            "  (case t of Leaf a => \"leaf \" ^ f a",
            "   | Branch (l, r) => \"branch (\" ^ showTree f l ^ \") (\" ^ showTree f r ^ \")\")"]
         else [])
      val usage = "print (\"This program expects " ^ Int.toString (length args) ^
                  " natural numbers.\\n\")"
    in String.concatWith "\n" (helpers @
        (if null args then [] else
           ["fun readNat s =",
            "  if s <> \"\" andalso List.all Char.isDigit (String.explode s)",
            "  then Option.valOf (IntInf.fromString s) else raise Fail \"not a natural number\""]) @
        ["fun main () =",
         "  (case CommandLine.arguments () of",
         "     [" ^ String.concatWith ", " names ^ "] => print (" ^ printer result ^ " (" ^
            String.concatWith " " (#name entry :: List.map (fn a => "(readNat " ^ a ^ ")") names) ^
            ") ^ \"\\n\")",
         "   | _ => " ^ usage ^ ")", ""])
    end

end;
