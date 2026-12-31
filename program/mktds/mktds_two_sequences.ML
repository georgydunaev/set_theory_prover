(* program/mktds/mktds_two_sequences.ML: two sequences of classes, defined together, each from the other, by recursion on natural numbers. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_iteration.ML";
use "mktds/mktds_arithmetic_numbers.ML";
structure MKTDSTwoSequences =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure N = MKTDSArithmeticModel
    structure W = MKTDSTheoryTowers
    val (element, set_of, omega, sign_one) = (A.element, A.member_set, W.omega, MKTDSArithmeticNumbers.sign_one)
    val [c, j, k, n, q, s, t] = List.map V ["c", "j", "k", "n", "q", "s", "t"]
    val [vc, vj, vk, vn, vq, vs, vt] = List.map Var [c, j, k, n, q, s, t]
    fun into (u, t) su prove = A.into_class (u, t) su prove
    val out = A.out_of
    val next = N.next
    fun from_empty goal h = raa goal (MKTDSTruthClasses.not_in_empty h)
  in
    (* ---- two classes in one: the pairs (0, x) for x in a, and (1, x) for x in b ---- *)
    val () = List.app define_term
      [("both_of", ["a", "b"], class z (disj (ex_in x va (eq vz (pair zero vx))) (ex_in x vb (eq vz (pair sign_one vx))))),
       ("half_of", ["q", "c"], class x (mem (pair vq vx) vc))]
    fun both_of a b = sy "both_of" [a, b]
    fun half_of q c = sy "half_of" [q, c]
    val halves =                   (* the half 0 of both_of(a, b) is a, and the half 1 is b *)
      let
        val whole = both_of va vb
        fun half first =
          let
            val (q, own) = if first then (zero, va) else (sign_one, vb)
            fun forth hz =
              let val z = element hz
                  val goal = mem z own
                  val cases = out (out hz)
                  fun same p = members (assume p, fn (hy, e) => move (fn w => mem w own) (sym (#2 (pair_parts [set_of hz, set_of hy] e))) hy)
                  fun other p = members (assume p, fn (hy, e) =>
                        let val e' = #1 (pair_parts [set_of hz, set_of hy] e)
                        in raa goal (notE zero_is_not_one (if first then e' else sym e')) end)
                  val (p1, p2) = case concl cases of Node (_, _, [p1, p2]) => (p1, p2) | _ => raise MKTDS "halves"
              in orE2 cases ((if first then same else other) p1) ((if first then other else same) p2) end
            fun back hz =
              let val z = element hz val sz = set_of hz val u = pair q z
              in into (z, half_of q whole) sz (fn _ => into (u, whole) (is_set [sz] u) (fn goal =>
                   choose (if first then 1 else 2) (fn p => give [hz, refl u] [z] p) goal)) end
          in same_class (half_of q whole) own forth back end
      in allIs [a, b] (andI2 (half true) (half false)) end
    fun half_0 (a, b) = andE1 (alls [a, b] halves)
    fun half_1 (a, b) = andE2 (alls [a, b] halves)

    (* ---- the recursion ----
       some and all are the names of the sequences A and B, with a parameter s for a set, if parameter is the name of one:
       A(0) = a(s), B(0) = b(s), A(n + 1) = f(n, s, B(n)), B(n + 1) = g(n, s, A(n)).
       both is the name of the sequence of the two together; the names of the recursion are made from it.
       For |- isSet s, the results are |- A(0) = .., |- B(0) = .., |- all n in omega. A(n + 1) = .., and the same for B.
       [WHY] a, b, f and g get only variables: they are given by defined symbols, so that no bound variable of theirs is caught. *)
    fun two_sequences {some, all = all_, both, parameter} (a, b) (f, g) =
      let
        val step_name = both ^ "_step"
        fun capital s = str (Char.toUpper (String.sub (s, 0))) ^ String.extract (s, 1, NONE)
        val (first0, first1) = (a vs, b vs)
        val () = define_term (step_name, ["t", "c", "s"], class z (disj (conj (eq vc zero) (mem vz (both_of first0 first1)))
                   (ex_in j vc (conj (eq vc (next vj)) (mem vz (both_of (f (vj, vs, half_of sign_one (N.row2 vt vj vs)))
                      (g (vj, vs, half_of zero (N.row2 vt vj vs)))))))))
        fun after (j, s, x) = both_of (f (j, s, half_of sign_one x)) (g (j, s, half_of zero x))
        fun step (t, c, s) = sy step_name [t, c, s]
        val value = both ^ "_value"
        val (row_, equation) = N.recursion {rows = both ^ "_rows", value = value,
                                             attempt = "is" ^ String.concat (List.map capital (String.tokens (fn c => c = #"_") both)) ^ "Attempt"} step
          (N.both_ways step (fn ({sub, agree, sets, ...} : N.use) => fn (t', c, s) => fn hz =>
            let val z = element hz
            in into (z, step (t', c, s)) (set_of hz) (fn goal => let val cases = out hz in orE2 cases
                 (choose 1 (by [assume (case concl cases of Node (_, _, [p, _]) => p | _ => raise MKTDS "step")]) goal)
                 (case concl cases of
                    Node (_, _, [_, some]) => obtain (assume some) (fn (j, h) =>
                      let val [hj, e, m] = parts 3 h
                      in choose 2 (give [hj, e, move (fn w => mem z (after (Var j, s, w))) (agree (allInE (open_def sub) hj) (List.last sets)) m]
                          [Var j]) goal end)
                  | _ => raise MKTDS "step") end) end))
        val args = case parameter of SOME p => [p] | NONE => []
        fun arguments s = case parameter of SOME _ => [s] | NONE => []
        fun par name = case parameter of SOME p => Var (V p) | NONE => zero
        val () = define_term (both, args @ ["n"], sy value [vn, par ()])
        val () = define_term (some, args @ ["n"], half_of zero (sy both (arguments (par ()) @ [vn])))
        val () = define_term (all_, args @ ["n"], half_of sign_one (sy both (arguments (par ()) @ [vn])))
        fun both_at s n = sy both (arguments s @ [n])
        val rows = sy (both ^ "_rows") []
        fun results ss =
          let
            val s = set_name ss
            fun value_at sn = let val n = set_name sn
              in trans (unfold [] (both_at s n)) (at_with [sn, ss] [n, s] equation) end
            fun splits th n =    (* from |- both(n) = both_of(u, v): the two equations *)
              let val (u, v) = case concl th of Node (_, _, [_, Node (_, _, [u, v])]) => (u, v) | _ => raise MKTDS "splits"
              in (trans (unfold [] (sy some (arguments s @ [n]))) (trans (cong (half_of zero) th) (half_0 (u, v))),
                  trans (unfold [] (sy all_ (arguments s @ [n]))) (trans (cong (half_of sign_one) th) (half_1 (u, v)))) end
            val s0 = is_set [] zero
            val begins =
              let
                val first = both_of (a s) (b s)
                val whole = step (rows, zero, s)
                fun forth hz = let val z = element hz val th = out hz in orE2 th (andE2 (assume (conj (eq zero zero) (mem z first))))
                      (case concl th of Node (_, _, [_, p]) => obtain (assume p) (fn (_, h) => from_empty (mem z first) (andE1 h))
                       | _ => raise MKTDS "begins") end
                fun back hz = into (element hz, whole) (set_of hz) (choose 1 (by [refl zero, hz]))
              in splits (trans (value_at s0) (same_class whole first forth back)) zero end
            val goes_on =
              let
                val hn = assume (mem vn omega)
                val sn = set_of hn
                val hs = W.next_natural hn
                val new = after (vn, s, both_at s vn)
                val whole = step (rows, next vn, s)
                val row_n = trans (row_ [sn, ss] (vn, s)) (sym (unfold [] (both_at s vn)))
                fun forth hz = let val z = element hz val th = out hz in orE2 th
                      (case concl th of Node (_, _, [p, _]) => raa (mem z new) (notE (allSetE N.next_is_not_zero sn) (andE1 (assume p)))
                       | _ => raise MKTDS "goes_on")
                      (case concl th of Node (_, _, [_, p]) => obtain (assume p) (fn (j, h) =>
                         let val [hj, e, m] = parts 3 h
                             val j_natural = allInE (open_def (allInE (open_def N.omega_is_transitive) hs)) hj
                             val same = impE (allInE (allInE (MKTDSArithmeticLaws.renamed N.next_is_injective) hn) j_natural) e
                         in move (fn w => mem z (after (vn, s, w))) row_n (move (fn w => mem z (after (w, s, N.row2 rows w s))) (sym same) m) end)
                       | _ => raise MKTDS "goes_on") end
                fun back hz = into (element hz, whole) (set_of hz)
                      (choose 2 (give [W.own hn, refl (next vn), move (fn w => mem (element hz) (after (vn, s, w))) (sym row_n) hz] [vn]))
                val (e0, e1) = splits (trans (value_at (set_of hs)) (same_class whole new forth back)) (next vn)
                fun folded (th, f, name) =     (* half_of(q, both(n)) is the symbol called name *)
                  let val e = sym (unfold [] (sy name (arguments s @ [vn])))
                  in move (fn w => eq (left_side th) (f (vn, s, w))) e th end
              in (allInI n omega (folded (e0, f, all_)), allInI n omega (folded (e1, g, some))) end
          in {some_begins = #1 begins, all_begins = #2 begins, some_goes_on = #1 goes_on, all_goes_on = #2 goes_on} end
      in results end
  end
end;
