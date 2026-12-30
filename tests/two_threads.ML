(* tests/two_threads.ML: two threads that do something at the same time (GitHub #317). Loaded by the tests of the pedestals
   that keep definitions: MKTD1A, MKTDS and MKTD3. *)
structure TwoThreads =
struct
  fun succeeds f = (ignore (f ()); true) handle _ => false

  (* Both start together, each in a thread; true if neither raised an exception. *)
  fun both (f, g) =
    let
      val ready = Array.array (2, false)
      val answer = ref (NONE : bool option)
      fun together (me, h) = (Array.update (ready, me, true); while not (Array.sub (ready, 1 - me)) do (); succeeds h)
      val _ = Thread.Thread.fork (fn () => answer := SOME (together (0, f)), [])
      val mine = together (1, g)
      val _ = while not (isSome (!answer)) do ()
    in mine andalso !answer = SOME true end

  (* No pair of the rounds 0 .. n - 1 succeeds twice. pair i makes two calls that exclude each other. *)
  fun exclude n pair = not (List.exists (both o pair) (List.tabulate (n, fn i => i)))
end;
