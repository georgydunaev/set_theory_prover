(* tools/sml_basis.ML: the functions of the Basis that tools/sml_to_obt.py translates when a program uses them. Those that a theory
   file of program/obt/std/ has already are in PRIMITIVES of that tool. No program loads this file. *)
fun op o (f, g) = fn x => f (g x)
fun ignore _ = ()
(* (n div d, n mod d), by the double of d *)
fun divided (n, d) =
  if n < d then (0, n) else (case divided (n, 2 * d) of (q, r) => if r < d then (2 * q, r) else (2 * q + 1, r - d))
fun op div (n, d) = if d = 0 then raise Div else (case divided (n, d) of (q, _) => q)
fun op mod (n, d) = if d = 0 then raise Div else (case divided (n, d) of (_, r) => r)
structure List =
struct
  fun map f l = case l of [] => [] | x :: xs => f x :: map f xs
  fun exists p l = case l of [] => false | x :: xs => p x orelse exists p xs
  fun all p l = case l of [] => true | x :: xs => p x andalso all p xs
  fun find p l = case l of [] => NONE | x :: xs => if p x then SOME x else find p xs
  fun filter p l = case l of [] => [] | x :: xs => if p x then x :: filter p xs else filter p xs
  fun partition p l =
    case l of [] => ([], []) | x :: xs => if p x then (case partition p xs of (ys, ns) => (x :: ys, ns)) else (case partition p xs of (ys, ns) => (ys, x :: ns))
  fun mapPartial f l = case l of [] => [] | x :: xs => (case f x of NONE => mapPartial f xs | SOME y => y :: mapPartial f xs)
  fun foldl f a l = case l of [] => a | x :: xs => foldl f (f (x, a)) xs
  fun foldr f a l = case l of [] => a | x :: xs => f (x, foldr f a xs)
  fun revAppend (l, m) = case l of [] => m | x :: xs => revAppend (xs, x :: m)
  fun rev l = revAppend (l, [])
  fun concat l = case l of [] => [] | x :: xs => x @ concat xs
  fun null l = case l of [] => true | _ :: _ => false
  fun hd l = case l of [] => raise Empty | x :: _ => x
  fun tl l = case l of [] => raise Empty | _ :: xs => xs
  fun last l = case l of [] => raise Empty | [x] => x | _ :: xs => last xs
  fun app f l = case l of [] => () | x :: xs => (f x; app f xs)
  fun take (l, n) = if n = 0 then [] else case l of [] => raise Subscript | x :: xs => x :: take (xs, n - 1)
  fun drop (l, n) = if n = 0 then l else case l of [] => raise Subscript | _ :: xs => drop (xs, n - 1)
  fun tabulate (n, f) = let fun from i = if i < n then (case f i of x => x :: from (i + 1)) else [] in from 0 end
  fun nth (l, n) = case l of [] => raise Subscript | x :: xs => if n = 0 then x else nth (xs, n - 1)
end
structure ListPair =
struct
  fun zip (l, m) = case (l, m) of (x :: xs, y :: ys) => (x, y) :: zip (xs, ys) | _ => []
  fun map f (l, m) = case (l, m) of (x :: xs, y :: ys) => f (x, y) :: map f (xs, ys) | _ => []
  fun all p (l, m) = case (l, m) of (x :: xs, y :: ys) => p (x, y) andalso all p (xs, ys) | _ => true
  fun allEq p (l, m) = case (l, m) of (x :: xs, y :: ys) => p (x, y) andalso allEq p (xs, ys) | ([], []) => true | _ => false
  fun foldl f a (l, m) = case (l, m) of (x :: xs, y :: ys) => foldl f (f (x, y, a)) (xs, ys) | _ => a
  fun exists p (l, m) = case (l, m) of (x :: xs, y :: ys) => p (x, y) orelse exists p (xs, ys) | _ => false
end
structure Option =
struct
  fun isSome x = case x of NONE => false | SOME _ => true
  fun valOf x = case x of NONE => raise Option | SOME y => y
  fun getOpt (x, d) = case x of NONE => d | SOME y => y
  fun map f x = case x of NONE => NONE | SOME y => SOME (f y)
end
structure String =
struct
  fun sub (s, i) = List.nth (String.explode s, i)
  fun substring (s, i, n) = String.implode (List.take (List.drop (String.explode s, i), n))
  fun extract (s, i, n) = case n of NONE => String.implode (List.drop (String.explode s, i)) | SOME k => substring (s, i, k)
  fun prefix (l, m) = case (l, m) of ([], _) => true | (_ :: _, []) => false | (c :: cs, d :: ds) => c = d andalso prefix (cs, ds)
  fun isPrefix s t = prefix (String.explode s, String.explode t)
  fun within (l, m) = prefix (l, m) orelse (case m of [] => false | _ :: ds => within (l, ds))
  fun isSubstring s t = within (String.explode s, String.explode t)
  (* two neighbours are joined at a time, so that a text of many parts is not copied once for each part *)
  fun joined t (a :: b :: l) = (a ^ t ^ b) :: joined t l
    | joined _ l = l
  fun concatWith t l = case l of [] => "" | [s] => s | _ => concatWith t (joined t l)
  fun concat l = concatWith "" l
  (* the parts of s between the characters for which f holds; `part` and `parts` hold what is already read, in reverse *)
  fun fields f s =
    let
      fun go part parts [] = List.rev (String.implode (List.rev part) :: parts)
        | go part parts (c :: cs) = if f c then go [] (String.implode (List.rev part) :: parts) cs else go (c :: part) parts cs
    in go [] [] (String.explode s) end
  fun tokens f s = List.filter (fn t => t <> "") (fields f s)
end
structure Char =
struct
  fun chr n = if n < 256 then Char.ofCode n else raise Fail "Chr"
  fun contains s c = List.exists (fn d => d = c) (String.explode s)
  fun isDigit c = #"0" <= c andalso c <= #"9"
  fun isUpper c = #"A" <= c andalso c <= #"Z"
  fun isLower c = #"a" <= c andalso c <= #"z"
  fun isAlpha c = isUpper c orelse isLower c
  fun isAlphaNum c = isAlpha c orelse isDigit c
  fun isSpace c = c = #" " orelse (#"\t" <= c andalso c <= #"\r")
end
structure ThreadLib =
struct
  fun protect _ f x = f x
end
structure Int =
struct
  fun max (m, n) = if m < n then n else m
  fun min (m, n) = if m < n then m else n
end
structure CharVector =
struct
  fun foldl f a s = List.foldl f a (String.explode s)
  fun exists p s = List.exists p (String.explode s)
  fun all p s = List.all p (String.explode s)
end
(* a part of a string is the list of its characters *)
structure Substring =
struct
  fun full s = String.explode s
  fun string l = String.implode l
  fun size l = List.length l
  fun triml n l = case l of [] => [] | _ :: cs => if n = 0 then l else triml (n - 1) cs
  fun taken p l = case l of [] => [] | c :: cs => if p c then c :: taken p cs else []
  fun dropl p l = case l of [] => [] | c :: cs => if p c then dropl p cs else l
  fun splitl p l = (taken p l, dropl p l)
end
structure IntInf =
struct
  fun number (n, l) = case l of [] => n | c :: cs => if #"0" <= c andalso c <= #"9" then number (10 * n + (Char.ord c - 48), cs) else n
  fun start l = case l of [] => NONE | c :: cs =>
    if Char.isSpace c then start cs else if #"0" <= c andalso c <= #"9" then SOME (number (0, l)) else if c = #"~" orelse c = #"-" then raise Fail "a negative number" else NONE
  fun fromString s = start (String.explode s)
end
