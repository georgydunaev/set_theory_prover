(* tests/open_references.ML: every reference and array that the loaded files leave open to later programs (GitHub #334).
   Loaded by tests/test_open_references.py before the files (list 1) and after them (list 2).
   [WHY] It reads the names that Poly/ML knows, not the source text, so that a reference which a functor makes counts too. *)
structure OpenReferences =
struct
  structure N = PolyML.NameSpace

  fun typeOf (v, space) =
    let val text = ref ""
    in PolyML.prettyPrint (fn s => text := !text ^ s, 100000) (N.Values.printType (N.Values.typeof v, 100, SOME space)); !text end

  (* [WHY] A function that takes a reference (Colorise : string ref -> ...) opens none, so of a function only the result counts. *)
  fun result (#"-" :: #">" :: cs, 0, _) = result (cs, 0, [])
    | result (c :: cs, depth, seen) =
        result (cs, if Char.contains "({" c then depth + 1 else if Char.contains ")}" c then depth - 1 else depth, c :: seen)
    | result ([], _, seen) = String.implode (List.rev seen)
  fun mutable ty = List.exists (fn w => w = "ref" orelse w = "array")
    (String.tokens (fn c => not (Char.isAlphaNum c orelse c = #"_")) (result (String.explode ty, 0, [])))

  fun inSpace path (space : N.nameSpace) =
    List.mapPartial (fn (n, v) => let val ty = typeOf (v, space) in if mutable ty then SOME (path ^ n ^ " : " ^ ty) else NONE end)
      (#allVal space ()) @
    List.concat (List.map (fn (n, s) => if path = "" andalso n = "PolyML" then [] else inSpace (path ^ n ^ ".") (N.Structures.contents s))
      (#allStruct space ()))

  fun show label = List.app (fn l => print ("\n@@" ^ label ^ " " ^ String.translate (fn #"\n" => " " | c => str c) l ^ "\n"))
    (inSpace "" PolyML.globalNameSpace)
end;
