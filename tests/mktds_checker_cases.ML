(* tests/mktds_checker_cases.ML: random applications of the rules of MKTDSPedestal, for tests/test_mktds_checker.py. Load after
   mktds/mktds_proof_words.ML. Each line of cases.txt: the words of the case, a tab, and the line that the checker has to print, or
   "error" if the pedestal refuses the step. What is left out, because the checker decides it in another way (mktds_checker.obt.dev.md):
   a metavariable with two sorts, and an instance of the wrong sort. *)
structure MKTDSCheckerCases =
struct
  local
    open MKTDSLanguage
    structure K = MKTDSPedestal
    val seed = ref (IntInf.fromInt 20261231)
    fun pick n = (seed := (!seed * 1103515245 + 12345) mod 2147483648; IntInf.toInt ((!seed div 1024) mod IntInf.fromInt n))
    fun one l = List.nth (l, pick (length l))
    (* half of the cases have no metavariables *)
    val schematic = ref false
    fun var () = if !schematic andalso pick 3 = 0 then MV (one ["x", "y"]) else V (one ["x", "y", "z"])
    fun sy s es = Node (s, [], es)
    fun term k =
      case pick (if k = 0 then 5 else 9) of
        0 => if !schematic then Meta (one ["S", "T"], Term) else Var (var ())
      | 1 => sy "empty_class" [] | 5 => class (var ()) (form (k - 1)) | 6 => sy "singleton" [term (k - 1)] | 7 => sy "pair" [term (k - 1), term 0]
      | 8 => if !schematic then Sub (term (k - 1), term 0, var ()) else choice (term (k - 1))
      | _ => Var (var ())
    and form k =
      case pick (if k = 0 then 4 else 14) of
        0 => mem (term 0) (term 0) | 1 => eq (term 0) (term 0) | 2 => sy "isSet" [term 0]
      | 3 => if !schematic then Meta (one ["P", "Q"], Form) else bot ()
      | 4 => imp (form (k - 1)) (form (k - 1)) | 5 => sy "And" (forms (k - 1)) | 6 => sy "Or" (forms (k - 1)) | 7 => sy "Not" [form (k - 1)]
      | 8 => sy "Iff" [form (k - 1), form (k - 1)] | 9 => Node (one ["AllIn", "ExIn"], [var ()], [term 0, form (k - 1)])
      | 10 => if !schematic then Sub (form (k - 1), term 0, var ()) else mem (term 1) (term 0)
      | _ => Node (one ["All", "Ex", "ExUnique", "AllSet"], [var ()], [form (k - 1)])
    and forms k = List.tabulate (pick 4, fn _ => form k)
    fun condition () =
      case pick 3 of 0 => Distinct (var (), var ()) | 1 => NotFree (var (), form 1) | _ => FreeFor (term 1, var (), form 1)

    (* what a rule is applied to, and the theorem; NONE if the pedestal refuses it *)
    fun case_of rule arguments f = ((rule, arguments), SOME (f ()) handle MKTDS _ => NONE)
    val (T, E, X) = (K.Theorem, K.Expr, K.Variable)
    val a' = Var (V "a")
    fun instance t x p = evaluate [] (Sub (p, t, x))

    (* p from p and perhaps another formula, with conditions if there are metavariables *)
    fun from p =
      let val th = K.assume p
          val th = if pick 3 = 0 then K.andE 1 (K.andI [th, K.assume (form 1)]) else th
      in if !schematic andalso pick 2 = 0 then K.with_conditions (List.tabulate (1 + pick 2, fn _ => condition ())) th handle MKTDS _ => th else th end
    (* a theorem with this conclusion, or seldom with another one *)
    fun of_formula p = from (if pick 8 = 0 then form 1 else p)
    fun one_of (th, rules) = (one rules) th

    (* one step from the theorem th *)
    fun step th =
      let
        val p = K.concl th
        val (x, t, q, a) = (var (), term 1, form 2, term 0)
        fun two rule f s = let val u = of_formula s in case_of rule [T th, T u] (fn () => f th u) end
        fun first rule f s = let val u = of_formula s in case_of rule [T u, T th] (fn () => f u th) end
        fun left () = case K.hyps th of [] => q | hs => one hs
      in
        case (pick 3, p) of
          (0, Node ("Imp", _, [p, _])) => two "impE" K.impE p
        | (0, Node ("Not", _, [p])) => two "notE" K.notE p
        | (0, Node ("And", _, ps)) => let val i = 1 + pick (length ps + 1) in case_of "andE" [K.Number i, T th] (fn () => K.andE i th) end
        | (0, Node ("Or", _, ps)) =>
            let val cases = List.map (fn p => K.andE 1 (K.andI [from q, K.assume p])) (if pick 6 = 0 then [] else ps)
            in case_of "orE" (E q :: T th :: List.map T cases) (fn () => K.orE q th cases) end
        | (0, Node ("Iff", _, _)) => one [fn () => case_of "iffE1" [T th] (fn () => K.iffE1 th), fn () => case_of "iffE2" [T th] (fn () => K.iffE2 th)] ()
        | (0, Node ("All", _, _)) => case_of "allE" [E t, T th] (fn () => K.allE t th)
        | (0, Node ("AllSet", _, _)) => two "allSetE" K.allSetE (sy "isSet" [t])
        | (0, Node ("AllIn", _, [b, _])) => two "allInE" K.allInE (mem t b)
        | (0, Node ("Ex", [y], [r])) =>
            let val u = K.andE 1 (K.andI [from (if pick 3 = 0 then r else q), K.assume r]) in case_of "exE" [T th, T u] (fn () => K.exE th u) end
        | (0, Node ("ExIn", [y], [b, r])) =>
            let val u = K.andE 1 (K.andI [from (if pick 3 = 0 then r else q), K.assume r, K.assume (mem (Var y) b)])
            in case_of "exInE" [T th, T u] (fn () => K.exInE th u) end
        | (0, Node ("ExUnique", [y], [r])) =>
            if pick 3 = 0 then case_of "exUniqueE1" [T th] (fn () => K.exUniqueE1 th)
            else let val (u, v) = (of_formula (instance t y r), of_formula (instance a y r))
                 in case_of "exUniqueE2" [E t, E a, T th, T u, T v] (fn () => K.exUniqueE2 t a th u v) end
        | (0, Node ("Bot", _, _)) => let val p = left () in case_of "notI" [E p, T th] (fn () => K.notI p th) end
        | _ =>
          case pick 17 of
            0 => let val p = left () in case_of "impI" [E p, T th] (fn () => K.impI p th) end
          | 1 => case_of "allI" [X x, T th] (fn () => K.allI x th)
          | 2 => case_of "allSetI" [X x, T th] (fn () => K.allSetI x th)
          | 3 => case_of "allInI" [X x, E a, T th] (fn () => K.allInI x a th)
          | 4 => let val u = from q in case_of "andI" [T th, T u, T th] (fn () => K.andI [th, u, th]) end
          | 5 => let val i = 1 + pick 4 in case_of "orI" [K.Number i, E q, E (form 0), T th] (fn () => K.orI i [q, form 0] th) end
          | 6 => let val (r, u) = (K.impI (left ()) th, from q)
                     val v = case K.concl r of Node (_, _, [p, q]) => of_formula (imp q p) | _ => u
                 in case_of "iffI" [T r, T v] (fn () => K.iffI r v) end
          | 7 =>    (* th is q[t/x] *)
              let val th = of_formula (instance t x q) in case_of "exI" [X x, E q, E t, T th] (fn () => K.exI x q t th) end
          | 8 =>
              let val (u, v) = (of_formula (mem t a), of_formula (instance t x q)) in case_of "exInI" [X x, E q, T u, T v] (fn () => K.exInI x q u v) end
          | 9 =>    (* mostly with a witness in which x is not free *)
              let val t = if pick 4 > 0 then sy "empty_class" [] else t
                  (* the equation follows from q alone if q is the equation *)
                  val q = if pick 3 > 0 then eq (Var x) t else q
                  val (u, v) = (of_formula (instance t x q), if pick 6 > 0 then K.assume q else of_formula (eq (Var x) t))
              in case_of "exUniqueI" [X x, E q, E t, T u, T v] (fn () => K.exUniqueI x q t u v) end
          | 10 => let val cs = List.tabulate (1 + pick 2, fn _ => condition ()) in case_of "with_conditions" (List.map K.Condition cs @ [T th]) (fn () => K.with_conditions cs th) end
          | 11 =>
              let val _ = schematic := (pick 2 = 0)
                  val a = {vars = [("x", var ()), ("y", var ())], exprs = [("P", form 1), ("Q", form 1), ("S", term 1), ("T", term 1)]}
              in case_of "instantiate" [K.Assignment a, T th] (fn () => K.instantiate a th) end
          | 12 =>
              let val (n, _, _) = one K.axioms
                  val a = {vars = [("x", x)], exprs = [("P", q), ("S", a), ("T", t)]}
              in case_of "axiom" [K.Name n, K.Assignment a] (fn () => K.axiom n a) end
          | 13 =>
              (* the number of variables is mostly the right one *)
              let val (n, k) = one [("isSet", 2), ("pair", 2), ("empty_class", 1), ("NotFreeIn", 5), ("upair", 3)]
                  val xs = List.tabulate (if pick 5 = 0 then pick 4 else k, fn i => if pick 5 = 0 then var () else V ("v" ^ Int.toString i))
              in case_of "definition" (K.Name n :: List.map X xs) (fn () => K.definition n xs) end
          | 15 =>
              let val u = K.assume (Node ("ExUnique", [x], [form 1])) in case_of "exUniqueE1" [T u] (fn () => K.exUniqueE1 u) end
          | _ =>    (* a condition with a metavariable becomes one without, and a theorem removes it *)
              let val (c, d) = (condition (), if pick 3 = 0 then condition () else NotFree (V "z", form 0))
                  val a = {vars = [("x", V "x"), ("y", V "z")], exprs = [("P", form 0), ("Q", form 0), ("S", Var (V "x")), ("T", Var (V "y"))]}
                  val u = K.instantiate a (K.with_conditions [c, NotFree (MV "x", sy "isSet" [Meta ("S", Term)])] (K.assume (form 1)))
                          handle MKTDS _ => K.assume (bot ())
                  val lemma = MKTDSSideConditions.metalemma (if pick 3 = 0 then d else case K.conds u of [] => d | cs => one cs)
                              handle MKTDS _ => K.axiom "refl" {vars = [], exprs = [("T", a')]}
              in case_of "discharge" [T lemma, T u] (fn () => K.discharge lemma u) end
      end

    (* all hypotheses become premises, so that a theorem is left *)
    fun closed th = List.foldl (fn (p, th) => K.impI p th) th (K.hyps th)
    fun words node =
      let val file = OS.FileSys.tmpName ()
          val out = TextIO.openOut file
          val _ = ProofWords.write out (fn _ => ("keep", "ref")) [([node], "'case theorem")]
          val _ = TextIO.closeOut out
          val back = TextIO.openIn file
          val text = TextIO.inputAll back
          val _ = TextIO.closeIn back
      in OS.FileSys.remove file; String.map (fn #"\n" => #" " | c => c) text end
    (* [WHY] The limit: the proof of a condition by MKTDSSideConditions can have 6 million characters. Such a step is left out. *)
    fun steps 0 _ = []
      | steps n th =
          let
            val (rule, result) = step th
            val next = getOpt (result, th)
            val (text, line) = case result of
                                   NONE => (words (MKTDSProofWords.step MKTDSProofWords.proof rule), "error\n")
                                 | SOME th => (words (MKTDSProofWords.proof (closed th)), MKTDSProofWords.theorem_line ("case", closed th))
          in if size text > 50000 then steps (n - 1) th else (#1 rule, text ^ "\t" ^ line) :: steps (n - 1) next end
  in
    (* the name of the rule stands before each case *)
    fun write file n =
      let val out = TextIO.openOut file
          fun series i = (schematic := (i mod 2 = 1); steps 4 (from (if pick 6 = 0 then Node ("ExUnique", [var ()], [form 1]) else form 3)))
      in List.app (fn (rule, text) => TextIO.output (out, rule ^ "\t" ^ text)) (List.concat (List.tabulate (n, series))); TextIO.closeOut out end
  end
end;
