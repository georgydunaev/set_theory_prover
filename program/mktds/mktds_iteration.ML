(* program/mktds/mktds_iteration.ML: A(0) = a and A(n + 1) = f(A(n)) for each n in omega, where f is an operation on classes. Untrusted: every theorem
   is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md, "The tower". *)
use "mktds/mktds_arithmetic_laws.ML";
use "mktds/mktds_arithmetic_model.ML";
use "mktds/mktds_theory_towers.ML";
structure MKTDSIteration =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure N = MKTDSArithmeticModel
    structure W = MKTDSTheoryTowers
    val (element, set_of, omega) = (A.element, A.member_set, W.omega)
    val [c, j, n, s, t] = List.map V ["c", "j", "n", "s", "t"]
    val [vc, vj, vn, vs, vt] = List.map Var [c, j, n, s, t]
    fun into (u, t) su prove = A.into_class (u, t) su prove
    fun out th = A.out_of th
    val next = N.next
    fun from_empty goal h = raa goal (MKTDSTruthClasses.not_in_empty h)
  in
    (* The symbol called name is A. The other names are for the recursion: its step, its rows, their values and the partial functions.
       s is not used: the general recursion of the model has it. begins: |- A(0) = a. goes_on: |- all n in omega. A(n + 1) = f(A(n)). *)
    fun iterate {name, step = step_name, rows = rows_name, value, attempt} (first, f) =
      let
        val () = define_term (step_name, ["t", "c", "s"], class z (disj (conj (eq vc zero) (mem vz first))
                   (ex_in j vc (conj (eq vc (next vj)) (mem vz (f (N.row2 vt vj vs)))))))
        fun step (t, c, s) = sy step_name [t, c, s]
        val (row_, equation) = N.recursion {rows = rows_name, value = value, attempt = attempt} step
          (N.both_ways step (fn ({sub, agree, sets, ...} : N.use) => fn (t', c, s) => fn hz =>
            let val z = element hz
            in into (z, step (t', c, s)) (set_of hz) (fn goal => let val cases = out hz in orE2 cases
                 (choose 1 (by [assume (case concl cases of Node (_, _, [p, _]) => p | _ => raise MKTDS "step")]) goal)
                 (case concl cases of
                    Node (_, _, [_, some]) => obtain (assume some) (fn (j, h) =>
                      let val [hj, e, m] = parts 3 h
                      in choose 2 (give [hj, e, move (fn w => mem z (f w)) (agree (allInE (open_def sub) hj) (List.last sets)) m] [Var j]) goal end)
                  | _ => raise MKTDS "step") end) end))
        val () = define_term (name, ["n"], sy value [vn, zero])
        fun iterated n = sy name [n]
        val s0 = is_set [] zero
        fun value_at sn = let val n = (case concl sn of Node (_, _, [n]) => n | _ => raise MKTDS "value_at")
          in trans (unfold [] (iterated n)) (at_with [sn, s0] [n, zero] equation) end                    (* |- A(n) = step(rows, n, 0) *)
        val rows = sy rows_name []
        val begins =
          let
            val whole = step (rows, zero, zero)
            fun forth hz = let val z = element hz val th = out hz in orE2 th (andE2 (assume (conj (eq zero zero) (mem z first))))
                  (case concl th of Node (_, _, [_, p]) => obtain (assume p) (fn (_, h) => from_empty (mem z first) (andE1 h)) | _ => raise MKTDS "begins") end
            fun back hz = into (element hz, whole) (set_of hz) (choose 1 (by [refl zero, hz]))
          in trans (value_at s0) (same_class whole first forth back) end
        val goes_on =
          let
            val hn = assume (mem vn omega)
            val sn = set_of hn
            val hs = W.next_natural hn
            val new = f (iterated vn)
            val whole = step (rows, next vn, zero)
            val row_n = trans (row_ [sn, s0] (vn, zero)) (sym (unfold [] (iterated vn)))                  (* |- the row at n is A(n) *)
            fun forth hz = let val z = element hz val th = out hz in orE2 th
                  (case concl th of Node (_, _, [p, _]) => raa (mem z new) (notE (allSetE N.next_is_not_zero sn) (andE1 (assume p))) | _ => raise MKTDS "goes_on")
                  (case concl th of Node (_, _, [_, p]) => obtain (assume p) (fn (j, h) =>
                     let val [hj, e, m] = parts 3 h
                         val j_natural = allInE (open_def (allInE (open_def N.omega_is_transitive) hs)) hj
                         val same = impE (allInE (allInE (MKTDSArithmeticLaws.renamed N.next_is_injective) hn) j_natural) e
                     in move (fn w => mem z (f w)) row_n (move (fn w => mem z (f (N.row2 rows w zero))) (sym same) m) end)
                   | _ => raise MKTDS "goes_on") end
            fun back hz = into (element hz, whole) (set_of hz)
                  (choose 2 (give [W.own hn, refl (next vn), move (fn w => mem (element hz) (f w)) (sym row_n) hz] [vn]))
          in allInI n omega (trans (value_at (set_of hs)) (same_class whole new forth back)) end
      in {begins = begins, goes_on = goes_on} end
  end
end;
