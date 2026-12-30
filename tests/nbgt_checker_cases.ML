(* tests/nbgt_checker_cases.ML: random applications of the rules of NBGTPedestal, for tests/test_nbgt_checker.py. Load after
   nbgt/nbgt_proof_words.ML. Each line of cases.txt: the words of the case, a tab, and the line that the checker has to print,
   or "error" if the pedestal refuses the step. *)
structure NBGTCheckerCases =
struct
  local
    open NBGTLanguage
    structure K = NBGTPedestal
    val seed = ref (IntInf.fromInt 20261230)
    fun pick n = (seed := (!seed * 1103515245 + 12345) mod 2147483648; IntInf.toInt ((!seed div 1024) mod IntInf.fromInt n))
    fun one l = List.nth (l, pick (length l))
    fun name () = one ["x", "y", "z"]
    (* Few names, and now and then a variable without a quantifier or a symbol with another arity. *)
    fun term k d =
      case pick (if k = 0 then 6 else 10) of
        0 => Bound (pick (if pick 12 = 0 then d + 1 else Int.max (d, 1))) | 1 => if d > 0 then Bound (pick d) else Free (name ())
      | 6 => App ("compl", [term (k - 1) d]) | 7 => App ("upair", [term (k - 1) d, term (k - 1) d]) | 8 => App ("omega", [])
      | 9 => if pick 6 = 0 then App (one ["compl", "omega", "iota"], List.tabulate (pick 3, fn _ => term 0 d)) else App ("mem_rel", [])
      | _ => Free (name ())
    fun form k d =
      case pick (if k = 0 then 3 else 7) of
        0 => Bot | 1 => In (term 1 d, term 0 d) | 2 => Eq (term 0 d, term 1 d)
      | 3 => Imp (form (k - 1) d, form (k - 1) d) | 4 => Imp (form (k - 1) d, form (k - 1) d) | _ => All (form (k - 1) (d + 1))

    (* a proof is the text that proves it, with the theorem *)
    fun join ws = String.concatWith " " ws
    fun tm t = case t of
        Bound n => join [Int.toString n, "bound"] | Free x => join ["'" ^ x, "free"]
      | App (f, ts) => join (List.map tm ts @ [Int.toString (length ts), "'" ^ f, "app"])
    fun fm p = case p of
        Bot => "bot" | In (s, t) => join [tm s, tm t, "in"] | Eq (s, t) => join [tm s, tm t, "eq"]
      | Imp (a, b) => join [fm a, fm b, "imp"] | All a => join [fm a, "all"]
    fun schema () =
      let val (p, q, r, x, s, t) = (form 2 0, form 2 0, form 1 0, name (), term 2 0, term 2 0)
      in
        case pick 8 of
          0 => (join [fm p, fm q, "weakening"], fn () => K.weakening p q)
        | 1 => (join [fm p, fm q, fm r, "frege"], fn () => K.frege p q r)
        | 2 => (join [fm p, "double_negation"], fn () => K.double_negation p)
        | 3 => (join [fm p, tm t, "'" ^ x, "instantiation"], fn () => K.instantiation x p t)
        | 4 => (join [fm p, fm q, "'" ^ x, "quantified_implication"], fn () => K.quantified_implication x p q)
        | 5 => (join [tm t, "refl"], fn () => K.refl t)
        | 6 => (join [fm p, tm s, tm t, "'" ^ x, "leibniz"], fn () => K.leibniz x p s t)
        | _ => let val a = one (List.map #1 axioms) in (join ["'" ^ a, "axiom"], fn () => K.axiom a) end
      end
    fun step (w, th) =
      case pick 5 of
        0 => let val x = name () in (join [w, "'" ^ x, "gen"], fn () => K.gen x th) end
      | 1 => let val q = form 1 0 val p = K.concl th in (join [fm p, fm q, "weakening", w, "mp"], fn () => K.mp (K.weakening p q) th) end
      | 2 => let val (v, f) = schema () in (join [w, v, "mp"], fn () => K.mp th (f ())) end       (* seldom the premise *)
      | 3 =>      (* the instance of what is generalised *)
          let val (x, t, p) = (name (), term 1 0, K.concl th)
          in (join [fm p, tm t, "'" ^ x, "instantiation", w, "'" ^ x, "gen", "mp"], fn () => K.mp (K.instantiation x p t) (K.gen x th)) end
      | _ =>      (* the generalised consequence *)
          let val x = name ()
          in case K.concl th of
               Imp (p, q) => (join [fm p, fm q, "'" ^ x, "quantified_implication", w, "'" ^ x, "gen", "mp"],
                              fn () => K.mp (K.quantified_implication x p q) (K.gen x th))
             | p => (join [fm p, "double_negation"], fn () => K.double_negation p)
          end
    fun result (w, f) = case (SOME (f ()) handle NBGT _ => NONE) of NONE => (w, NONE) | SOME th => (w, SOME th)
    fun steps n (w, NONE) = [(w, "error")]
      | steps 0 _ = []
      | steps n (w, SOME th) = if size w > 3000 then [] else (w, NBGTProofWords.line ("case", K.concl th)) :: steps (n - 1) (result (step (w, th)))
  in
    fun write file n =
      let val out = TextIO.openOut file
          fun line (w, r) = TextIO.output (out, w ^ " 'case theorem\t" ^ (if r = "error" then "error\n" else r))
      in List.app line (List.concat (List.tabulate (n, fn _ => steps 5 (result (schema ()))))); TextIO.closeOut out end
  end
end;
