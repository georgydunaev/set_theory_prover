(* program/mktds/mktds_number_calculus.ML: primitive recursive functions of numbers, put together from expressions, with what they compute.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_number_programs.ML.dev.md.

   A known function of k numbers is |- p in number_programs with a law: for all numerals n1 ... nk the program p has a numeral as its value, of
   which a formula is known. *)
use "mktds/mktds_number_programs.ML";
use "mktds/mktds_fresh_names.ML";
structure MKTDSNumberCalculus =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSNumberPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    val (element, member_set, numerals) = (A.element, A.member_set, A.numerals)
    fun wrong s = raise MKTDS ("number_calculus: " ^ s)
    val (p, w0) = (V "p0", V "w0")          (* [WHY] names that no formula about a value uses *)
  in
    fun is s t = E.shows (A.equal s t)
    val hc = N.hc
    val n0 = A.pa_zero
    val h0 = E.zero_numeral
    val hS = E.succ_numeral
    fun closed_of hs = List.map E.closed_numeral hs
    fun sides th = case concl th of
        Node ("Proves", _, [_, Node ("pa_eq", _, [s, t])]) => (s, t) | _ => wrong "sides"
    fun equal_terms hs e = move (fn w => is (left_side e) w) e (L.reflexive (closed_of hs) (left_side e))      (* from |- s = t *)
    (* |- s = t for numerals, from |- PA proves s = t *)
    fun same_numeral (hs, ht) e = impEs (List.foldl (fn (h, th) => allInE th h) (L.renamed (impE M.numerals_are_different hc)) [hs, ht]) [e]
    val argument_names = List.map (fn i => V ("m" ^ Int.toString i)) [1, 2, 3, 4, 5, 6]

    type known = {program : thm, law : thm, arity : int}
    datatype expression = Arg of int | Zero | Succ of expression | Call of known * expression list
      | Op of (expr * expr -> expr) * known * expression * expression      (* a term of PA from two others: the function has its value *)

    fun projection 0 = nprogram 2 [] | projection i = nprogram 3 [projection (i - 1)]
    fun list_program hps = List.foldr (fn (h, l) => nprogram 6 [h, l]) (nprogram 5 []) hps
    fun program_of e = case e of
        Arg i => projection i
      | Zero => nprogram 0 []
      | Succ e => nprogram 4 [nprogram 1 [], list_program [program_of e]]
      | Call ({program, ...}, es) => nprogram 4 [program, list_program (List.map program_of es)]
      | Op (_, f, e1, e2) => program_of (Call (f, [e1, e2]))
    (* |- the projection i has the value n_i for the numbers of hs *)
    fun project hs i = case hs of
        h :: rest => if i = 0 then ncompute 2 (h :: rest) [element h, element (number_list rest)] [h, number_list rest]
                     else let val c = project rest (i - 1) val n = element (List.nth (rest, i - 1))
                          in ncompute 3 hs [element (projection (i - 1)), element h, element (number_list rest), n] [h, c] end
      | [] => wrong "project"
    (* |- (p1, ..., pk) has the list of the values for l; hl: |- l in number_lists; runs: |- pi is a program, |- yi is a numeral, |- pi has the value yi *)
    fun compute_list hl runs = case runs of
        [] => ncompute 5 [hl] [element hl] [hl]
      | (hp, hy, c) :: rest =>
          let val hps = list_program (List.map #1 rest) val ys = number_list (List.map #2 rest)
          in ncompute 6 [hp, hps, hl, hy, ys] [element hp, element hps, element hl, element hy, element ys] [hy, c, compute_list hl rest] end
    (* |- f(p1, ..., pk) has the value w for l, from |- f has the value w for the list of the values *)
    fun compose hl (hf, runs, hw, c) =
      let val hs = [hf, list_program (List.map #1 runs), hl, number_list (List.map #2 runs), hw]
      in ncompute 4 hs (List.map element hs) [compute_list hl runs, c] end

    (* the value of an expression for the numerals hs: use gets |- w is a numeral, |- the program has the value w, |- PA proves t = w for the term t
       of the expression, and for each call, in the order of evaluation, its arguments, its value, |- PA proves term = argument, and the fact *)
    type call = {arguments : thm list, equations : thm list, value : thm, computes : thm, fact : thm}
    fun apply (f : known) hs use = members (List.foldl (fn (h, th) => allInE th h) (L.renamed (#law f)) hs, fn (hw, h) => use (hw, andE1 h, andE2 h))
    fun eval hs e (use : thm * thm * thm * call list -> thm) =
      let val hl = number_list hs
          fun several [] use = use ([], [], [])
            | several (e :: es) use = eval hs e (fn (hw, c, q, calls) => several es (fn (runs, qs, calls') => use ((program_of e, hw, c) :: runs, q :: qs,
                calls @ calls')))
          fun reflexive h = L.reflexive (closed_of [h]) (element h)
          fun call f es use = several es (fn (runs, qs, calls) => apply f (List.map #2 runs) (fn (hw, c, fact) =>
                use (hw, compose hl (#program f, runs, hw, c), calls, {arguments = List.map #2 runs, equations = qs, value = hw, computes = c, fact = fact})))
      in case e of
          Arg i => use (List.nth (hs, i), project hs i, reflexive (List.nth (hs, i)), [])
        | Zero => use (h0, ncompute 0 [hl] [element hl] [hl], reflexive h0, [])
        | Succ e => eval hs e (fn (hw, c, q, calls) =>
            let val runs = [(program_of e, hw, c)] val w = element hw
                val (t, _) = sides q
                val q' = if t = w then reflexive (hS hw) else L.law_at L.succ_equal (closed_of (hw :: hs)) [t, w] [q]
            in use (hS hw, compose hl (nprogram 1 [], runs, hS hw, ncompute 1 [hw] [w] [hw]), q', calls) end)
        | Call (f, es) => call f es (fn (hw, c, calls, own) => use (hw, c, reflexive hw, calls @ [own]))
        | Op (f, g, e1, e2) => call g [e1, e2] (fn (hw, c, calls, {equations, arguments, fact, ...}) =>
            let val qs = List.filter (fn q => let val (s, t) = sides q in s <> t end) equations
                val terms = List.map (#1 o sides) equations
                val e = L.rewritten (closed_of (arguments @ hs)) qs (f (hd terms, List.nth (terms, 1)))
            in use (hw, c, L.chain (closed_of (hw :: arguments @ hs)) [e, fact], calls) end)
      end

    (* ---- known functions ----
       fact hs w: what is known of the value w for the arguments hs *)
    fun value_form k fact p = List.foldr (fn (x, q) => all_in x numerals q)
          (ex_in w0 numerals (conj (ncomputes p (List.foldr (fn (x, l) => pair (Var x) l) zero (List.take (argument_names, k))) (Var w0))
             (fact (List.map Var (List.take (argument_names, k))) (Var w0)))) (List.take (argument_names, k))
    fun value_law k fact hp prove =          (* prove hs use: use gets |- w is a numeral, |- the program has it, |- the fact *)
      let val hs = List.map (fn x => assume (is_number (Var x))) (List.take (argument_names, k))
          val us = List.map element hs
          fun q w = conj (ncomputes (element hp) (element (number_list hs)) w) (fact us w)
          val th = prove hs (fn (hw, c, h) => exInI w0 (q (Var w0)) hw (andI2 c h))
      in {program = hp, arity = k, law = List.foldr (fn (x, th) => allInI x numerals th) th (List.take (argument_names, k))} : known end
    (* the function of the expression e; prove hs (w, equation, calls) gives the fact *)
    fun defined k fact e prove = value_law k fact (program_of e) (fn hs => fn use => eval hs e (fn (hw, c, q, calls) => use (hw, c, prove hs (hw, q, calls))))
    (* |- p and q have the same value for the same arguments, for one program p = q *)
    fun one_value members (c1, c2) = case (concl c1, concl c2) of
        (Node (_, _, [Node (_, _, [j, Node (_, _, [x, y])]), _]), Node (_, _, [Node (_, _, [_, Node (_, _, [_, z])]), _])) =>
          impEs (at_with (List.map (is_set (List.map member_set members)) [j, x, y, z]) [j, x, y, z] number_programs_have_one_value) [c1, c2]
      | _ => wrong "one_value"
    (* recursion on the first number: g for the others, h for (n, z, the others), where z is the value for n. Its values at 0 and at S(n) *)
    fun recursion_program (g, h) = nprogram 7 [program_of g, program_of h]
    fun value_at_zero (g, h) hs use = eval hs g (fn (hw, c, e, calls) =>
          let val all = [program_of g, program_of h, number_list hs, hw] in use (hw, ncompute 7 all (List.map element all) [c], e, calls) end)
    fun value_at_next (g, h) hs hn (hz, c_z) use = eval (hn :: hz :: hs) h (fn (hw, c, e, calls) =>
          let val hl = number_list hs val all = [program_of g, program_of h, hn, hl, hz, hw]
          in use (hw, ncompute 8 all (List.map element all) [hn, c_z, c, hl], e, calls) end)
    fun recursion k fact gh base step =
      let val hp = recursion_program gh
          val hs = List.map (fn x => assume (is_number (Var x))) (List.tl (List.take (argument_names, k + 1)))
          val l = element (number_list hs)
          fun q n w = conj (ncomputes (element hp) (pair n l) w) (fact (n :: List.map element hs) w)
          fun claim n = ex_in w0 numerals (q n (Var w0))
          val at_zero = value_at_zero gh hs (fn (hw, c, e, calls) => exInI w0 (q n0 (Var w0)) hw (andI2 c (base hs (hw, e, calls))))
          fun at_next (hn, ih) = members (ih, fn (hz, ih) => value_at_next gh hs hn (hz, andE1 ih) (fn (hw, c, e, calls) =>
                exInI w0 (q (A.succ (element hn)) (Var w0)) hw (andI2 c (step hs hn (hz, andE2 ih) (hw, e, calls)))))
          val th = L.renamed (E.numeral_induction (hd argument_names, claim) at_zero at_next)
          val x = assume (is_number (Var (hd argument_names)))
      in {program = hp, arity = k + 1, law = List.foldr (fn (x, th) => allInI x numerals th) (allInE th x) (List.take (argument_names, k + 1))} : known end
    (* a theorem that such a function exists, without its long program, and its use *)
    fun exists_function k fact (f : known) = MKTDSFreshNames.given_consistency (exInI p (value_form k fact (Var p)) (#program f) (#law f))
    fun with_function (k, th) use = members (th, fn (hp, law) => use ({program = hp, arity = k, law = law} : known))

    (* ---- sums and products ---- *)
    fun binary f [m, n] w = is (f m n) w | binary _ _ _ = wrong "binary"
    val sum_exists = exists_function 2 (binary A.plus) (recursion 1 (binary A.plus) (Arg 0, Succ (Arg 1))
      (fn hs => fn _ => L.law_at L.zero_plus (closed_of hs) [element (hd hs)] [])
      (fn hs => fn hn => fn (hz, ih) => fn _ =>
         let val (m, n) = (element (hd hs), element hn) val hs = closed_of (hn :: hz :: hs)
         in L.chain hs [L.law_at L.succ_plus hs [n, m] [], L.rewritten hs [ih] (A.succ (A.plus n m))] end))
    fun with_sum use = with_function (2, sum_exists) (fn add => use (fn (e1, e2) => Op (fn (s, t) => A.plus s t, add, e1, e2)))
    val product_exists = with_sum (fn plus_ => exists_function 2 (binary A.times) (recursion 1 (binary A.times) (Zero, plus_ (Arg 1, Arg 2))
      (fn hs => fn _ => L.law_at L.zero_times (closed_of hs) [element (hd hs)] [])
      (fn hs => fn hn => fn (hz, ih) => fn (hw, e, _) =>
         let val (m, n) = (element (hd hs), element hn) val hs = closed_of (hn :: hz :: hw :: hs)
         in L.chain hs [L.law_at L.succ_times hs [n, m] [], L.rewritten hs [ih] (A.plus (A.times n m) m), e] end)))
    (* use gets the expressions for + and * *)
    fun with_arithmetic use = with_sum (fn plus_ => with_function (2, product_exists) (fn mul =>
          use (plus_, fn (e1, e2) => Op (fn (s, t) => A.times s t, mul, e1, e2))))
  end
end;
