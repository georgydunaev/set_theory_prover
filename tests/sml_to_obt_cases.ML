(* tests/sml_to_obt_cases.ML: each part of Standard ML that tools/sml_to_obt.py translates, used once or twice. It runs in Standard
   ML and as a theory file, and tests/test_sml_to_obt.py compares the two texts that `main` gives. *)
structure Cases =
struct
  val number = Int.toString
  fun numbers l = "[" ^ String.concatWith "," (List.map number l) ^ "]"
  fun truth b = if b then "true" else "false"

  (* types with parameters, and types that use each other *)
  datatype 'a tree = Leaf | Node of 'a tree * 'a * 'a tree
  datatype even = Zero | Next of odd and odd = After of even
  datatype color = Red | Green | Blue of int
  type place = {row : int, column : int, name : string}
  exception Bad of string * int
  exception Other

  fun insert less x Leaf = Node (Leaf, x, Leaf)
    | insert less x (t as Node (l, y, r)) =
        if less (x, y) then Node (insert less x l, y, r) else if less (y, x) then Node (l, y, insert less x r) else t
  fun flat Leaf = [] | flat (Node (l, x, r)) = flat l @ [x] @ flat r
  fun evenNumber Zero = 0 | evenNumber (Next n) = oddNumber n + 1
  and oddNumber (After n) = evenNumber n + 1

  (* names used again, and the constants of the theory files as names *)
  fun again x = let val x = x + 1 val x = x * x in let val (x, cons) = (x + 1, x) in x + 100 * cons end end
  fun map f succ = List.map (fn x => f (x, succ)) [1, 2]
  fun letter A b' = let fun A' c = c ^ A ^ b' in A' "z" end

  (* local functions with variables of the places around them *)
  fun sums limit l =
    let
      fun add (total, []) = [total]
        | add (total, x :: xs) = if total + x > limit then total :: add (x, xs) else add (total + x, xs)
      fun even n = n = 0 orelse odd (n - 1)
      and odd n = n <> 0 andalso even (n - 1)
      val twice = List.map (fn x => if even x then x else 2 * x)
    in (add (0, l), twice l) end

  (* first cases before later ones, numbers and texts as cases *)
  fun kind 0 = "zero" | kind 1 = "one" | kind n = if n < 10 then "small" else "large"
  fun sign "-" = 1 | sign _ = 2
  fun both (Red, "red") = 1 | both (Blue 3, _) = 2 | both (Blue n, "blue") = n | both (_, "green") = 4 | both (c, s) = if c = Green then 5 else size s
  fun signs [#"a", #"b"] = 1 | signs (#"a" :: rest) = 2 + signs rest | signs (_ :: _) = 10 | signs [] = 0
  fun third (_ :: _ :: x :: _) = SOME x | third _ = NONE

  (* exceptions: which one comes first, a match that leaves cases out, functions as arguments that raise *)
  fun small n = if n > 5 then raise Bad ("large", n) else n
  fun half n = case n of 0 => 0 | 2 => 1 | 4 => 2
  fun said f = (f ()) handle Bad (s, n) => s ^ number n | Match => "match" | Empty => "empty" | Option => "option" | Subscript => "subscript" | _ => "other"
  fun first () = number (small 7 + (raise Other))
  fun second () = number ((small 3 + half 3) + small 8)
  fun nested () = (number (small 6) handle Other => "no") handle Bad (s, 6) => "six " ^ s
  fun kept () = (if small 9 = 9 then "a" else "b") handle Other => "c"
  fun every l = (numbers (List.map small l)) handle Bad (_, n) => "bad " ^ number n
  fun lazyOr n = (n = 0 orelse small n = n) andalso (n < 3 orelse raise Other)
  val seven = small 2 + 5
  val (low, high) = (small 1, half 4)
  val [one, two] = List.map small [1, 2]

  (* functions as values *)
  val plusTwo = fn n => n + 2
  fun composed f = f o (fn n => 3 * n) o f
  fun pick b = if b then List.map plusTwo else List.filter (fn n => n > 2)
  fun curried a b c = a + 10 * b + 100 * c
  fun changed ({row, column, name} : place) = {name = name ^ "!", row = column, column = row} : place
  fun shown (p : place) = #name p ^ number (#row p) ^ number (#column p)
  fun flipped (a, b) = (b, a)
  val joined = String.concat

  (* references: of the whole program, of one call, together, and what an exception leaves behind *)
  val count = ref 10
  fun next () = (count := !count + 1; !count)
  val eleven = next ()
  fun tick n = if n > 2 then raise Bad ("tick", n) else (count := !count + 100; n)
  fun numbered l = List.map (fn s => s ^ number (next ())) l
  fun distinct l =
    let
      val seen = ref ([] : int list)
      val twice = ref 0
      fun go [] = []
        | go (x :: xs) = if List.exists (fn y => y = x) (!seen) then (twice := !twice + 1; go xs) else (seen := x :: !seen; x :: go xs)
      val kept = go l
    in (kept, !twice, List.length (!seen)) end
  fun fibonacci n =
    let
      val memo : (int * int) list ref = ref []
      fun f 0 = 0 | f 1 = 1
        | f k = case List.find (fn (j, _) => j = k) (!memo) of
                  SOME (_, v) => v
                | NONE => let val a = f (k - 1) val b = f (k - 2) in memo := (k, a + b) :: !memo; a + b end
    in f n end
  fun depth n = let val here = ref n in (if n = 0 then 0 else depth (n - 1) + !here) end
  fun caught n = let val r = (number (tick n + tick (n + 1))) handle Bad (s, m) => (count := !count + 1; s ^ number m) | _ => "other" in r ^ ":" ^ number (!count) end
  fun swapped (a, b) = let val x = ref a val y = ref b val old = !y in y := !x; x := old; (!x, !y) end

  (* `=` at two types; parts of strings; vectors *)
  fun member x l = List.exists (fn y => x = y) l
  fun joinedLists (a, b) = a @ List.filter (fn y => not (member y a)) b
  fun parts s =
    let val (a, b) = Substring.splitl Char.isDigit (Substring.triml 1 (Substring.full s))
    in String.concatWith "," [Substring.string a, Substring.string b, String.substring (s, 1, 2), String.extract (s, 2, NONE), String.extract (s, 1, SOME 1)] end
  fun read s = case IntInf.fromString s of SOME n => IntInf.toString (n + 1) | NONE => "none"
  fun squares n = let val v = Vector.fromList (List.tabulate (n, fn i => i * i)) in List.tabulate (Vector.length v, fn i => Vector.sub (v, n - 1 - i)) end

  (* new operators; two names of an exception; a constructor with a reference, which no value here has; a declaration that only writes *)
  infix 6 PLUS  infixr 5 THEN
  fun a PLUS b = a + b
  val op THEN = fn (a, b) => a ^ "(" ^ b ^ ")"
  exception Wrong of string
  exception Again = Wrong
  datatype open_term = Unknown of open_term option ref | Known of int | Two of open_term * open_term
  fun total t = case t of Unknown r => (case !r of SOME u => total u | NONE => 0) | Known n => n | Two (a, b) => total a PLUS total b
  val entries = ref ["first"]
  fun enter x = entries := x :: !entries
  val _ = (enter "second"; enter "third")
  fun order (a, b) = if a < b then LESS else if b < a then GREATER else EQUAL
  fun sign_of p = case order p of LESS => "<" | EQUAL => "=" | GREATER => ">"

  (* a record whose type is known only below its pattern; a table; division *)
  fun names_of l = List.map (fn {name, ...} => name) (List.filter (fn {row, ...} : place => row > 0) l)
  val table : string list Array.array = Array.array (5, [])
  fun put n s = Array.update (table, n mod 5, s :: Array.sub (table, n mod 5))
  fun remainders n = [n div 7, n mod 7, Int.max (n, 9), Int.min (9, n)]

  fun lines () =
    [ numbers (flat (List.foldl (fn (x, t) => insert (op <) x t) Leaf [5, 2, 8, 2, 9, 1])),
      number (evenNumber (Next (After (Next (After Zero))))),
      number (again 3), numbers (map (fn (x, y) => x + y) 5), letter "a" "b",
      (case sums 10 [4, 5, 6, 7, 1] of (a, b) => numbers a ^ numbers b),
      joined (List.map kind [0, 1, 5, 50]),
      numbers (List.map both [(Red, "red"), (Blue 3, "blue"), (Blue 7, "blue"), (Blue 7, "green"), (Green, "x"), (Red, "four")]),
      numbers (List.map (signs o String.explode) ["ab", "aab", "", "ba", "a"]),
      (case third [1, 2, 3] of SOME n => number n | NONE => "none") ^ (case third [1, 2] of SOME n => number n | NONE => "none"),
      String.concatWith "|" [said first, said second, said nested, said kept, said (fn () => every [1, 2, 3]), said (fn () => every [1, 7, 9]),
        said (fn () => truth (lazyOr 0)), said (fn () => truth (lazyOr 4)), said (fn () => truth (lazyOr 6)),
        said (fn () => number (hd [])), said (fn () => number (valOf NONE)), said (fn () => number (List.nth ([1, 2], 2))),
        said (fn () => number (List.nth ([1, 2], 1))), said (fn () => number (half 5))],
      numbers [seven, low, high, one, two], numbers (composed plusTwo 1 :: pick true [1, 2, 3] @ pick false [1, 2, 3]),
      numbers (List.map (curried 1 2) [3, 4]), shown (changed {row = 1, column = 2, name = "p"}),
      (case flipped (flipped (1, "one")) of (n, s) => number n ^ s), truth ((1, ["a"], SOME Red) = (1, ["a"], SOME Red)),
      truth ({row = 1, name = "a"} = {row = 1, name = "b"}), truth (Blue 1 <> Blue 2), numbers [sign "-", sign "a"], numbers (List.rev (List.concat [[1], [], [2, 3]])),
      truth (ListPair.all (op =) ([1, 2], [1, 2])), number (List.length (ListPair.zip ([1, 2, 3], ["a", "b"]))),
      (case List.partition (fn n => n > 2) [1, 2, 3, 4] of (a, b) => numbers a ^ numbers b), "\"\\\n",
      number eleven, String.concat (numbered ["a", "b"]), caught 1, caught 2, caught 3, number (next ()), number (fibonacci 40), number (depth 4),
      (case distinct [1, 2, 1, 3, 2, 1] of (l, a, b) => numbers l ^ number a ^ number b), (case swapped (1, 2) of (a, b) => number a ^ number b),
      numbers (joinedLists ([1, 2], [2, 3])), String.concat (joinedLists (["a"], ["b", "a"])), said (fn () => parts "x12yz"), said (fn () => parts "x"),
      said (fn () => read " 041a"), said (fn () => read "a"), said (fn () => numbers (squares 7)), said (fn () => numbers (squares 0)), said (fn () => number (Vector.sub (Vector.fromList [1, 2, 3], 3))),
      truth (String.isSubstring "bc" "abcd"), truth (String.isSubstring "bd" "abcd"), said (fn () => numbers (List.take ([1, 2, 3], 2) @ List.drop ([1, 2, 3], 2))),
      number (1 PLUS 2 * 3), "a" THEN "b" THEN "c", ((raise Again "x") handle Wrong s => s ^ "y" | _ => "z"), number (total (Two (Known 3, Two (Known 4, Known 5)))),
      String.concatWith " " (!entries), String.concat (List.map sign_of [(1, 2), (2, 2), (3, 2)]), String.concatWith "," (String.tokens Char.isSpace "  a b  c"),
      truth (CharVector.all Char.isDigit "12"), truth (CharVector.exists Char.isDigit "ab"),
      String.concat (names_of [{row = 1, column = 2, name = "p"}, {row = 0, column = 2, name = "q"}]),
      said (fn () => (List.app (fn n => put n (number n)) [3, 8, 4, 13]; String.concat (Array.sub (table, 3)))), said (fn () => String.concat (Array.sub (table, 5))),
      said (fn () => numbers (List.concat (List.map remainders [0, 6, 7, 50, 1000]))), said (fn () => number (seven mod 0)), truth (ListPair.allEq (op =) ([1], [1, 2])),
      said (fn () => number (CharVector.foldl (fn (c, n) => (31 * n + Char.ord c) mod 1024) 0 "isSet")) ]
  fun main (_ : string) = String.concatWith "\n" (lines ())
end;
