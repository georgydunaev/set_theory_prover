(* tests/experiments/monad_laws.ML: is substitution a monad?  An experiment: it reports, no gate runs it.

     cd program && poly -q --maxheap 500 --use ../tests/experiments/monad_laws.ML < /dev/null

   Terms with free names form a monad if substitution (bind) and "a name is a term" (unit) satisfy
     left unit      x[s] = s(x)
     right unit     t[x := x] = t
     associativity  t[s][r] = t[s;r],  where (s;r)(x) = s(x)[r].
   Tested on random terms: a law that holds here is not proved. One "@@law" line for each law, with the
   smallest counterexample found, if there is one.
   BASE and NBGT: simultaneous substitution of terms for names, equality of SML values. BASE also:
   formulas for metavariables (inst_meta). MKTD3: subst puts one term for one name, so associativity is the
   substitution lemma; terms are compared after their bound names are replaced by numbers here, not by the
   pedestal's alphaEq, which identifies more terms. MKTD1A is not tested: its substitution may refuse (NONE). *)

val _ = List.app PolyML.use
  ["base/base_pedestal.ML", "nbgt/nbgt_pedestal.ML", "mktd3/pedestal/dependent_syntax.ML",
   "mktd3/pedestal/dependent_substitution.ML"];

structure Random =
struct
  val seed = ref 20261222
  (* Lehmer generator, so that every run tests the same terms *)
  fun below n = (seed := (!seed * 48271) mod 2147483647; (!seed div 7) mod n)
  fun pick xs = List.nth (xs, below (List.length xs))
end;

structure Laws =
struct
  val runs = 20000
  (* case_of size makes one test: NONE if the law holds, SOME text if not. Sizes grow, so the first
     counterexample is a small one. *)
  fun law name case_of =
    let
      fun go i = if i >= runs then NONE
                 else case case_of (1 + i * 6 div runs) of SOME text => SOME (i, text) | NONE => go (i + 1)
    in
      case go 0 of
        NONE => print ("@@law holds in " ^ Int.toString runs ^ " cases: " ^ name ^ "\n")
      | SOME (i, text) => print ("@@law FAILS in case " ^ Int.toString i ^ ": " ^ name ^ "\n  " ^ text ^ "\n")
    end
  fun differ show (a, b) context = if a = b then NONE else SOME (context () ^ "\n  left:  " ^ show a ^ "\n  right: " ^ show b)
end;

val names = ["a", "b", "c"];
fun lookup s x = case List.find (fn (y, _) => y = x) s of SOME (_, t) => SOME t | NONE => NONE;

(* The two class theories. term d n: a random term under d binders of size at most n. *)
functor ClassLaws (L : sig
  type term
  eqtype form
  val system : string
  val free : string -> term
  val term : int -> int -> term
  val form : int -> int -> form
  val eq : term * term -> form
  val subst : (string * term) list -> form -> form
  val subst_term : (string * term) list -> term -> term
  val show : form -> string
end) =
struct
  fun substitution n = List.map (fn x => (x, L.term 0 n)) (List.filter (fn _ => Random.below 3 > 0) names)
  fun compose s r = List.map (fn x => (x, L.subst_term r (case lookup s x of SOME t => t | NONE => L.free x))) names
  fun law name = Laws.law (L.system ^ ": " ^ name)
  val differ = Laws.differ L.show
  val _ = law "left unit" (fn n =>
    let val x = Random.pick names val t = L.term 0 n
    in differ (L.eq (L.subst_term [(x, t)] (L.free x), t), L.eq (t, t)) (fn () => x) end)
  val _ = law "right unit" (fn n =>
    let val p = L.form 0 n
    in differ (L.subst (List.map (fn x => (x, L.free x)) names) p, p) (fn () => "") end)
  val _ = law "associativity" (fn n =>
    let val p = L.form 0 n val s = substitution n val r = substitution n
    in differ (L.subst r (L.subst s p), L.subst (compose s r) p) (fn () => L.show p) end)
end;

structure BaseGen =
struct
  open BaseLanguage
  val system = "BASE"
  val free = Free
  val eq = Eq
  fun variable d = if d > 0 andalso Random.below 2 = 0 then Bound (Random.below d) else Free (Random.pick names)
  fun term d n = if n <= 0 then variable d else
    case Random.below 4 of 0 => variable d | 1 => App ("choice", [term d (n - 1)]) | _ => Abs (form (d + 1) (n - 1))
  and form d n = if n <= 0 then In (variable d, variable d) else
    case Random.below 7 of
      0 => Bot | 1 => In (term d (n - 1), term d (n - 1)) | 2 => Eq (term d (n - 1), term d (n - 1))
    | 3 => Imp (form d (n - 1), form d (n - 1)) | 4 => Meta ("P", []) | 5 => Meta ("F", [term d (n - 1)])
    | _ => All (form (d + 1) (n - 1))
  fun show (p : form) = PolyML.makestring p
end;
structure BaseLaws = ClassLaws (BaseGen);

structure NbgtGen =
struct
  open NBGTLanguage
  val system = "NBGT"
  val free = Free
  val eq = Eq
  fun variable d = if d > 0 andalso Random.below 2 = 0 then Bound (Random.below d) else Free (Random.pick names)
  fun term d n = if n <= 0 orelse Random.below 3 = 0 then variable d else
    if Random.below 2 = 0 then App ("compl", [term d (n - 1)]) else App ("upair", [term d (n - 1), term d (n - 1)])
  fun form d n = if n <= 0 then In (variable d, variable d) else
    case Random.below 5 of
      0 => Bot | 1 => In (term d (n - 1), term d (n - 1)) | 2 => Eq (term d (n - 1), term d (n - 1))
    | 3 => Imp (form d (n - 1), form d (n - 1)) | _ => All (form (d + 1) (n - 1))
  fun show (p : form) = PolyML.makestring p
end;
structure NbgtLaws = ClassLaws (NbgtGen);

(* BASE, formulas for metavariables. F has the parameter "x", which is no name of the random terms;
   G is a metavariable that occurs in the formula put for F. *)
local
  open BaseGen
  fun law name = Laws.law ("BASE metavariables: " ^ name)
  val differ = Laws.differ show
  fun rename (Meta ("P", _)) = Meta ("G", [Free "x"])
    | rename (Imp (a, b)) = Imp (rename a, rename b) | rename (All a) = All (rename a) | rename p = p
  (* a formula for F: x may occur, F does not; metavariables inside class terms are removed with inst_meta *)
  fun body n = inst_meta "F" ["y"] (In (Free "y", Free "x")) (rename (form 0 n))
in
  val _ = law "left unit" (fn n =>
    (* t without F, which inst_meta would replace in t too *)
    let val b = body n
        val t = (case inst_meta "F" ["y"] Bot (Eq (term 0 n, Free "a")) of Eq (t, _) => t | _ => Free "a")
    in differ (inst_meta "F" ["x"] b (Meta ("F", [t])), subst [("x", t)] b) (fn () => show b) end)
  val _ = law "right unit" (fn n =>
    let val p = form 0 n in differ (inst_meta "F" ["x"] (Meta ("F", [Free "x"])) p, p) (fn () => "") end)
  val _ = law "associativity" (fn n =>
    let val p = form 0 n val b = body n
        val c = inst_meta "G" ["y"] Bot (inst_meta "P" [] Bot (body n))
        val put_g = inst_meta "G" ["x"] c
    in differ (put_g (inst_meta "F" ["x"] b p), inst_meta "F" ["x"] (put_g b) (put_g p)) (fn () => show p) end)
  (* [WHY] The three laws above do not notice a missing shift in inst_meta: both sides are then wrong alike. *)
  val _ = law "goes under a binder" (fn n =>
    let val q = subst [("a", Free "z")] (form 0 n) val b = body n
    in differ (inst_meta "F" ["x"] b (all "z" q), all "z" (inst_meta "F" ["x"] b q)) (fn () => show q) end)
end;

(* MKTD3: named binders. Few names, so that capture is frequent. *)
local
  open DependentSyntax DependentSubstitution
  fun term n = if n <= 0 then Var (Random.pick names) else
    let fun t () = term (n - 1) val x = Random.pick names in
      case Random.below 8 of
        0 => Var x | 1 => Pi (x, t (), t ()) | 2 => Sigma (x, t (), t ()) | 3 => Lam (x, t (), t ())
      | 4 => Let (x, t (), t (), t ()) | 5 => Pair (t (), t ()) | _ => App (t (), t ())
    end
  (* bound names replaced by the number of binders between the occurrence and its binder *)
  fun nameless env t =
    let
      fun index [] _ = NONE | index (y :: r) (x, i) = if x = y then SOME i else index r (x, i + 1)
      val go = nameless env
      fun under x b = nameless (x :: env) b
    in
      case t of
        Var x => (case index env (x, 0) of SOME i => Var ("#" ^ Int.toString i) | NONE => t)
      | Pi (x, a, b) => Pi ("", go a, under x b) | Sigma (x, a, b) => Sigma ("", go a, under x b)
      | Lam (x, a, b) => Lam ("", go a, under x b) | Let (x, a, b, c) => Let ("", go a, go b, under x c)
      | Pair (a, b) => Pair (go a, go b) | App (a, b) => App (go a, go b) | _ => t
    end
  fun law name = Laws.law ("MKTD3: " ^ name)
  val show = PolyML.makestring : Term -> string
  fun differ (a, b) = Laws.differ show (nameless [] a, nameless [] b)
in
  val _ = law "left unit" (fn n =>
    let val x = Random.pick names val t = term n in differ (subst x t (Var x), t) (fn () => x) end)
  val _ = law "right unit" (fn n =>
    let val x = Random.pick names val t = term n in differ (subst x (Var x) t, t) (fn () => x) end)
  val _ = law "associativity (substitution lemma)" (fn n =>
    let
      val (x, y) = Random.pick [("a", "b"), ("b", "c"), ("c", "a"), ("b", "a")]
      val t = term n val s = term (n div 2)
      (* x is not free in the second term *)
      val u = subst x (Var "d") (term (n div 2))
    in
      differ (subst y u (subst x s t), subst x (subst y u s) (subst y u t))
        (fn () => "t[" ^ x ^ " := s][" ^ y ^ " := u]\n  t: " ^ show t ^ "\n  s: " ^ show s ^ "\n  u: " ^ show u)
    end)
  val _ = law "renaming a binder does not change the result" (fn n =>
    let
      val x = Random.pick names val y = Random.pick names val s = term (n div 2)
      val b = term n val z = "z"
    in differ (subst x s (Lam (y, TNat, b)), subst x s (Lam (z, TNat, subst y (Var z) b)))
         (fn () => x ^ " " ^ y ^ "\n  " ^ show b ^ "\n  " ^ show s) end)
end;
val _ = print "@@end\n";
