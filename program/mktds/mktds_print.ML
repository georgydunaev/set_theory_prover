(* program/mktds/mktds_print.ML: terms, formulas, side conditions and theorems of MKTDS as text. Load after
   mktds_pedestal.ML and shared/libs/{unicodedefs,notation,display_name}.ML. Untrusted: display only. *)

structure MKTDSPrint =
struct
  local open MKTDSLanguage in
    (* a name written like LaTeX is shown with its Greek letter (decision systems/display-names) *)
    fun variable (V x) = DisplayName.plain x | variable (MV x) = DisplayName.plain x
    (* a sign of notation.ML, without the space that some of them carry, between two spaces *)
    fun between a sign b = a ^ " " ^ String.concat (String.tokens (fn c => c = #" ") sign) ^ " " ^ b
    fun commas ts = String.concatWith ", " ts
    (* ---- "Bot" and '0101'b (operator, 2026-12-29) ----
       A list of bits is made by bit0 and bit1 from the empty class. '0101'b is the list with these bits, the first one outside.
       A name in quotation marks is the list of the bits of its characters, eight for each, the highest first, as the pedestal
       writes it (MKTDSPedestal.statement; docs/reference/syntaxes/mktds_syntax.tex, section Codes).
       [WHY] A list is shown as a name if all its characters are visible ASCII characters or spaces, else by its bits. So two
       lists never look the same. The empty list stays the empty class, because most empty classes are no lists of bits. *)
    fun bit_list bits = List.foldr (fn (b, t) => Node (if b then "bit1" else "bit0", [], [t])) (Node ("empty_class", [], [])) bits
    fun name_code name =
      let fun bits (_, 0, bs) = bs | bits (c, n, bs) = bits (c div 2, n - 1, (c mod 2 = 1) :: bs)
      in bit_list (List.concat (List.map (fn c => bits (Char.ord c, 8, [])) (String.explode name))) end
    fun bits_of e =
      case e of
        Node ("bit0", _, [t]) => Option.map (fn bs => false :: bs) (bits_of t)
      | Node ("bit1", _, [t]) => Option.map (fn bs => true :: bs) (bits_of t)
      | Node ("empty_class", _, _) => SOME []
      | _ => NONE
    fun name_of bits =
      let
        fun visible c = c >= 32 andalso c < 127 andalso c <> Char.ord #"\""
        fun go ([], cs) = SOME (String.implode (List.rev cs))
          | go (bs, cs) =
              if length bs < 8 then NONE
              else let val c = List.foldl (fn (b, c) => 2 * c + (if b then 1 else 0)) 0 (List.take (bs, 8))
                   in if visible c then go (List.drop (bs, 8), Char.chr c :: cs) else NONE end
      in go (bits, []) end
    fun shown_bits bits =
      case name_of bits of
        SOME name => "\"" ^ name ^ "\""
      | NONE => "'" ^ String.concat (List.map (fn b => if b then "1" else "0") bits) ^ "'b"
    fun term e =
      case e of
        Var x => variable x
      | Meta (m, _) => DisplayName.plain m
      | Sub (e, t, x) => (case e of Meta _ => term e | _ => "(" ^ scope e ^ ")") ^ "[" ^ term t ^ "/" ^ variable x ^ "]"
      | Node (s, xs, es) =>
          (case (s, es) of
             ("Class", [p]) => "{" ^ variable (hd xs) ^ " | " ^ scope p ^ "}"
           | ("upair", [a, b]) => "{" ^ term a ^ ", " ^ term b ^ "}"
           | ("singleton", [a]) => "{" ^ term a ^ "}"
           | ("pair", [a, b]) => s_l_math_angle ^ term a ^ ", " ^ term b ^ s_r_math_angle
           | ("image", [f, a]) => atom f ^ "[" ^ term a ^ "]"
           | ("union", [a]) => s_union ^ atom a
           | ("power", [a]) => s_pow ^ "(" ^ term a ^ ")"
           | ("omega", []) => s_omega
           | ("choice", [a]) => s_eps_set ^ "(" ^ term a ^ ")"
           | ("empty_class", []) => s_empty_set
           | _ => (case bits_of e of SOME bits => shown_bits bits | NONE => prefix s xs es))
    and atom e = case e of Var _ => term e | Meta _ => term e | _ => "(" ^ term e ^ ")"
    and prefix s xs es =
      s ^ (if null xs andalso null es then ""
           else "(" ^ (if null xs then "" else commas (List.map variable xs) ^ ". ") ^ commas (List.map scope es) ^ ")")
    (* a formula where nothing around it can be misread, and one that is a part of another *)
    and scope e =
      case e of
        Node ("All", [x], [p]) => g_for_all ^ variable x ^ ". " ^ body p
      | Node ("Ex", [x], [p]) => s_exis ^ variable x ^ ". " ^ body p
      | Node ("ExUnique", [x], [p]) => s_exis ^ "!" ^ variable x ^ ". " ^ body p
      | Node ("AllSet", [x], [p]) => g_for_all ^ variable x ^ " set. " ^ body p
      | Node ("AllIn", [x], [a, p]) => between (g_for_all ^ variable x) s_in (term a) ^ ". " ^ body p
      | Node ("ExIn", [x], [a, p]) => between (s_exis ^ variable x) s_in (term a) ^ ". " ^ body p
      | Node ("Imp", _, [p, q]) => between (operand p) s_impl (operand q)
      | Node ("Iff", _, [p, q]) => between (operand p) s_iff (operand q)
      | Node ("And", _, ps) => listing s_conj s_and ps
      | Node ("Or", _, ps) => listing s_disj s_or ps
      | Node ("In", _, [s, t]) => between (term s) s_in (term t)
      | Node ("Subclass", _, [s, t]) => between (term s) s_sub (term t)
      | Node ("Eq", _, [s, t]) => term s ^ " = " ^ term t
      | Node ("Bot", _, _) => s_bot
      | Node ("Not", _, [Node ("Eq", _, [s, t])]) => between (term s) (" " ^ s_neq ^ " ") (term t)
      | Node ("Not", _, [Node ("In", _, [s, t])]) => between (term s) s_notin (term t)
      | Node ("Not", _, [p]) => s_neg ^ (case p of
            Node _ => if relation p then "(" ^ scope p ^ ")" else part p | _ => part p)
      | _ => term e
    (* a list of two members or more with the sign between them, a shorter one in brackets, as in MKTD1A *)
    and listing big sign ps =
      if length ps < 2 then big ^ "[" ^ commas (List.map scope ps) ^ "]"
      else List.foldl (fn (p, text) => between text sign (operand p)) (operand (hd ps)) (tl ps)
    (* has a connective outside that something around it can tear apart *)
    and open_outside e =
      case e of
        Node (s, _, ps) => member s ["Imp", "Iff"] orelse (member s ["And", "Or"] andalso length ps > 1) | _ => false
    (* a relation inside a connective stands in parentheses, as in the outlines of MKTD1A, MKTD2 and MKTD3 (operator, 2026-12-26) *)
    and relation e = case e of
        Node ("Not", _, [Node (s, _, _)]) => member s ["In", "Eq"]
      | Node (s, _, _) => member s ["In", "Eq", "Subclass"]
      | _ => false
    and operand e = if relation e then "(" ^ scope e ^ ")" else part e
    (* behind a quantifier *)
    and body e = if open_outside e then part e else scope e
    and part e =
      case e of
        Node (s, _, _) =>
          if open_outside e orelse member s ["All", "Ex", "ExUnique", "AllSet", "AllIn", "ExIn"]
          then "(" ^ scope e ^ ")" else scope e
      | _ => scope e

    fun condition c =
      case c of
        Distinct (x, y) => variable x ^ " and " ^ variable y ^ " are different variables"
      | NotFree (x, e) => variable x ^ " is not free in " ^ part e
      | FreeFor (t, x, e) => term t ^ " is free for " ^ variable x ^ " in " ^ part e
    fun listed xs =
      let val names = List.map variable xs
      in if length names < 2 then commas names
         else commas (List.take (names, length names - 1)) ^ " and " ^ List.last names end
    (* The conditions, shorter: variables that are all different from each other in one phrase, and the variables that
       are not free in the same expression in one phrase. *)
    fun phrases [] = []
      | phrases (cs as Distinct (x, y) :: _) =
          let fun apart (u, v) = member (Distinct (u, v)) cs orelse member (Distinct (v, u)) cs
              fun widen (u, us) = if List.all (fn v => apart (u, v)) us then us @ [u] else us
              fun ends (Distinct (u, v)) = [u, v] | ends _ = []
              val group = List.foldl widen [x, y] (List.concat (List.map ends cs))
              fun said (Distinct (u, v)) = member u group andalso member v group | said _ = false
          in (listed group ^ " are different variables") :: phrases (List.filter (not o said) cs) end
      | phrases (cs as NotFree (_, e) :: _) =
          let fun same (NotFree (_, e')) = e' = e | same _ = false
              val xs = List.mapPartial (fn NotFree (x, _) => SOME x | _ => NONE) (List.filter same cs)
          in (listed xs ^ (if length xs = 1 then " is" else " are") ^ " not free in " ^ part e)
             :: phrases (List.filter (not o same) cs) end
      | phrases (c :: cs) = condition c :: phrases cs
    fun under cs text = text ^ (if null cs then "" else ", if " ^ String.concatWith ", and " (phrases cs))
    fun theorem th =
      let val h = MKTDSPedestal.hyps th
      in under (MKTDSPedestal.conds th)
           (commas (List.map part h) ^ (if null h then "" else " ") ^ s_derives ^ " " ^ scope (MKTDSPedestal.concl th)) end
    (* the bound variables of the sentence that defines a symbol, as the definition names them *)
    fun bound_names (d as {args, ...} : definition) =
      List.map V args @ List.map (fn MV y => V y | y => y) (auxiliary d)
  end
end;
