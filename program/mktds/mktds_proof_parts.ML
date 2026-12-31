(* program/mktds/mktds_proof_parts.ML: the proofs of the library of MKTDS as texts for the proof checker that is written as a theory file, in
   parts, because all steps together do not fit into memory. A part takes the theorems that it needs from the parts before it as axioms; the
   tool that runs the checker sees that a part before it proves them (tools/check_mktds_library_in_obt.py).
   The library is loaded twice: `plan` notes which steps the theorems need and where the parts end, `write_parts` writes these steps while the
   library is loaded again. The steps have the same numbers both times.
   Load after mktds_recorder.ML and mktds_proof_words.ML, and call `plan` or `write_parts` before the library is loaded. Untrusted. *)

structure MKTDSProofParts =
struct
  local
    structure K = MKTDSPedestal
    fun theorems arguments = List.mapPartial (fn K.Theorem th => SOME (K.number th) | _ => NONE) arguments

    (* A list of numbers below 2^32 that grows at its end. [WHY] Bytes, which the garbage collector does not go through: there are 300 million. *)
    val block = 4194304
    fun new_block () = Word8Array.array (4 * block, 0w0)
    val blocks : Word8Array.array array = Array.array (1024, Word8Array.array (0, 0w0))
    val used = ref 0
    fun push n =
      let val (b, i) = (!used div block, !used mod block) in
        if i = 0 then Array.update (blocks, b, new_block ()) else ();
        PackWord32Little.update (Array.sub (blocks, b), i, LargeWord.fromInt n);
        used := !used + 1
      end
    fun at i = LargeWord.toInt (PackWord32Little.subArr (Array.sub (blocks, i div block), i mod block))

    (* what plan.bin has for each step, sums of these *)
    val (needed, cited, ends) = (0w1 : Word8.word, 0w2 : Word8.word, 0w4 : Word8.word)
    fun has (w, bit) = Word8.andb (w, bit) <> 0w0
    fun mark (marks, i, bit) = Word8Array.update (marks, i, Word8.orb (Word8Array.sub (marks, i), bit))
  in
    (* the first loading; run the result when the library is loaded, with the theorems to be proved and the size of a part in steps *)
    fun plan folder =
      let
        val files = ref []
        val () = Libraries.after := (fn file => files := (file, K.steps ()) :: !files)
        val () = K.record := (fn (_, (_, arguments)) => let val ns = theorems arguments in List.app push ns; push (length ns) end)
      in
        fn entries => fn size =>
          let
            val count = K.steps ()
            val marks = Word8Array.array (count + 1, 0w0)
            val () = List.app (fn (_, th) => mark (marks, K.number th, needed)) entries
            (* the steps from the last to the first, each with its premises, whose numbers are smaller *)
            fun backwards f =
              let
                fun go (0, _) = ()
                  | go (i, last) =
                      let val n = at last in
                        if has (Word8Array.sub (marks, i), needed) then (f (i, List.tabulate (n, fn k => at (last - 1 - k)))) else ();
                        go (i - 1, last - 1 - n)
                      end
              in go (count, !used - 1) end
            val () = backwards (fn (_, ns) => List.app (fn n => mark (marks, n, needed)) ns)
            (* A part ends with a file of the library if it has half the size by then, and in a file when it has the full size. *)
            val ends_of_files = List.foldl (fn ((_, i), l) => case l of j :: _ => if i = j then l else i :: l | [] => [i]) [] (List.rev (!files))
            val total = ref 0
            fun cut (i, n, files) =
              if i > count then ()
              else
                let
                  val n = if has (Word8Array.sub (marks, i), needed) then n + 1 else n
                  val (file, files) = case files of j :: more => if i = j then (true, more) else (false, files) | [] => (false, [])
                in
                  if i = count orelse n >= size orelse (file andalso 2 * n >= size)
                  then (mark (marks, i, ends); total := !total + n; cut (i + 1, 0, files)) else cut (i + 1, n, files)
                end
            val () = cut (1, 0, List.filter (fn i => i > 0) (List.rev ends_of_files))
            (* the number of the first step of the part of i *)
            val start = ref (count + 1)
            fun find i = if i = 0 orelse has (Word8Array.sub (marks, i), ends) then i + 1 else find (i - 1)
            val () = backwards (fn (i, ns) =>
              (if i < !start then start := find (i - 1) else ();
               List.app (fn n => if n < !start then mark (marks, n, cited) else ()) ns))
            val out = BinIO.openOut (folder ^ "/plan.bin")
            val () = BinIO.output (out, Word8Array.vector marks)
            val () = BinIO.closeOut out
            val out = TextIO.openOut (folder ^ "/entries.txt")
            val () = List.app (fn (n, th) => TextIO.output (out, Int.toString (K.number th) ^ " " ^ n ^ "\n")) entries
            val () = TextIO.closeOut out
          in print ("steps " ^ Int.toString count ^ ", needed " ^ Int.toString (!total) ^ "\n") end
      end

    (* The second loading writes the part i into the folder i, which has to exist, and then prints "part i". Run the result at the end. *)
    fun write_parts folder =
      let
        val marks = let val f = BinIO.openIn (folder ^ "/plan.bin") val v = BinIO.inputAll f in BinIO.closeIn f; v end
        val entries =
          let
            val f = TextIO.openIn (folder ^ "/entries.txt")
            fun go l = case TextIO.inputLine f of
                NONE => List.rev l
              | SOME s => (case String.tokens Char.isSpace s of [i, n] => go ((valOf (Int.fromString i), n) :: l) | _ => raise Fail s)
          in go [] before TextIO.closeIn f end
        val named = Word8Array.array (Word8Vector.length marks, 0w0)
        val () = List.app (fn (i, _) => Word8Array.update (named, i, 0w1)) entries
        val part = ref 1
        val first = ref 1                                               (* the number of the first step of this part *)
        val steps : (int * (string * K.argument list)) list ref = ref []
        val kept : (int * K.thm) list ref = ref []                      (* the theorems of this part that the text has to prove *)
        fun name i = "step_" ^ Int.toString i

        fun write_part (part, first, last, definitions, steps, kept) =
          let
            val nodes = Array.array (last + 1 - first, 0)
            val taken = ref []                                          (* the theorems of other parts *)
            val seen = HashArray.hash 1000
            fun node th =
              let val i = K.number th in
                if i >= first then Array.sub (nodes, i - first)
                else
                  case HashArray.sub (seen, name i) of
                    SOME n => n
                  | NONE =>
                      let val n = MKTDSProofWords.cited (name i) th
                      in HashArray.update (seen, name i, n); taken := (i, th) :: !taken; n end
              end
            val () = List.app (fn (i, s) => Array.update (nodes, i - first, MKTDSProofWords.step node s)) steps
            fun axiom (i, th) = (name i, MKTDSProofWords.stated th)
            fun names i = if Word8Array.sub (named, i) = 0w0 then [] else List.mapPartial (fn (j, n) => if i = j then SOME n else NONE) entries
            fun theorems (i, th) =
              let val p = Array.sub (nodes, i - first) in
                (if has (Word8Vector.sub (marks, i), cited) then [(name i, [MKTDSProofWords.lasting (th, p)])] else [])
                @ List.map (fn n => (n, [p])) (names i)
              end
            fun lines (i, th) = List.map (fn n => MKTDSProofWords.theorem_line (n, th)) (names i)
          in
            MKTDSProofWords.write (folder ^ "/" ^ Int.toString part) definitions
              (List.map axiom (List.rev (!taken)), List.concat (List.map theorems kept)) (List.concat (List.map lines kept));
            MKTDSProofWords.reset ();
            print ("part " ^ Int.toString part ^ "\n"); TextIO.flushOut TextIO.stdOut
          end

        (* [WHY] The library is loaded further while a part is written, by a thread of its own, so the two take the time of the longer one. Only
           this thread uses the tables of ProofWords. The next part waits for it, so at most two parts are in memory. *)
        val lock = Thread.Mutex.mutex ()
        val ended = Thread.ConditionVar.conditionVar ()
        val busy = ref false
        val fault : exn option ref = ref NONE
        fun locked f = (Thread.Mutex.lock lock; f () before Thread.Mutex.unlock lock)
        fun wait () = (locked (fn () => while !busy do Thread.ConditionVar.wait (ended, lock)); case !fault of SOME e => raise e | NONE => ())
        fun start work =
          (wait (); busy := true;
           ignore (Thread.Thread.fork (fn () =>
             ((work () handle e => fault := SOME e); locked (fn () => (busy := false; Thread.ConditionVar.signal ended))), [])))
        fun end_part () =
          let val (p, f, l, d, s, k) = (!part, !first, K.steps (), K.definitions (), List.rev (!steps), List.rev (!kept))
          in part := p + 1; first := l + 1; steps := []; kept := []; start (fn () => write_part (p, f, l, d, s, k)) end
      in
        K.record := (fn (th, s) =>
          let val i = K.number th val m = Word8Vector.sub (marks, i) in
            if has (m, needed) then steps := (i, s) :: !steps else ();
            if has (m, cited) orelse Word8Array.sub (named, i) <> 0w0 then kept := (i, th) :: !kept else ();
            if has (m, ends) then end_part () else ()
          end);
        wait
      end
  end
end;
