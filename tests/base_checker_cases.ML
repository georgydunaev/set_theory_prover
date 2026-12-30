(* tests/base_checker_cases.ML: random applications of the rules of BasePedestal, for tests/test_base_checker.py. Load after
   base_proof_words.ML. Each line of cases.txt: the words of the case, a tab, and the line that the checker has to print,
   or "error" if the pedestal refuses the step. *)
structure BaseCheckerCases =
struct
  local
    open BaseLanguage
    structure K = BaseRecorder.K
    structure W = BaseProofWords
    val seed = ref (IntInf.fromInt 20261230)
    fun pick n = (seed := (!seed * 1103515245 + 12345) mod 2147483648; IntInf.toInt ((!seed div 1024) mod IntInf.fromInt n))
    fun one l = List.nth (l, pick (length l))
    val names = ["x", "y", "z", "a"]
    (* Few names, and now and then a bound variable without a binder: captures, repeated names and ill-formed terms are frequent. *)
    fun term k d =
      case pick (if k = 0 then 5 else 8) of
        0 => Bound (pick (d + 1)) | 1 => if d > 0 then Bound (pick d) else Free "x"
      | 5 => App ("choice", [term (k - 1) d]) | 6 => Abs (form (k - 1) (d + 1)) | 7 => Abs (form (k - 1) (d + 1))
      | _ => Free (one names)
    and form k d =
      case pick (if k = 0 then 4 else 9) of
        0 => Bot | 1 => In (term 0 d, term 0 d) | 2 => Meta ("P", []) | 3 => Meta ("F", [term 0 d])
      | 4 => Imp (form (k - 1) d, form (k - 1) d) | 5 => All (form (k - 1) (d + 1)) | 6 => Meta ("F", [term (k - 1) d])
      | 7 => Meta ("F", [term (k - 1) d, term (k - 1) d]) | _ => Eq (term (k - 1) d, term (k - 1) d)
    fun params () = List.tabulate (pick 3, fn _ => one names)

    (* a proof is the text that proves it, with the theorem *)
    fun join ws = String.concatWith " " ws
    fun tm t = case t of
        Bound n => join [Int.toString n, "bound"] | Free x => join ["'" ^ x, "free"]
      | App (_, ts) => join [tm (hd ts), "choice"] | Abs p => join [fm p, "class"]
    and fm p = case p of
        Bot => "bot" | In (s, t) => join [tm s, tm t, "in"] | Eq (s, t) => join [tm s, tm t, "eq"]
      | Imp (a, b) => join [fm a, fm b, "imp"] | All a => join [fm a, "all"]
      | Meta (m, ts) => join (List.map tm ts @ ["'" ^ m, Int.toString (length ts), "meta"])
    fun axiom () = let val a = one (List.map #1 (logic_axioms @ axioms)) in (join ["'" ^ a, "axiom"], K.axiom a) end
    fun step (w, th) =
      case pick 5 of
        0 => let val x = one names in (join [w, "'" ^ x, "allI"], fn () => K.gen x th) end
      | 1 => let val (x, t) = (one names, term 2 0) in (join [w, tm t, "'" ^ x, "instTerm"], fn () => K.inst_term x t th) end
      | 2 => (join ["'weakening axiom", fm (K.concl th), w, "impE"],     (* the antecedent is the metavariable P *)
              fn () => K.mp (K.axiom "weakening") th)
      | 3 =>    (* the axiom weakening for the formula of the proof *)
          let val p = K.concl th
          in (join ["'weakening axiom", fm p, "'P instMeta", w, "impE"], fn () => K.mp (K.inst_meta "P" [] p (K.axiom "weakening")) th) end
      | _ =>
          let val (m, xs, body) = (one ["F", "F", "F", "P", "Q"], params (), form 2 0)
          in (join ([w, fm body, "'" ^ m] @ List.map (fn x => "'" ^ x) xs @ ["instMeta"]), fn () => K.inst_meta m xs body th) end
    fun steps 0 acc p = acc
      | steps n acc p =
          let val (w, f) = step p
          in case (SOME (f ()) handle BASE _ => NONE) of
               NONE => (w, "error") :: acc
             | SOME th => if size w > 3000 then acc else steps (n - 1) ((w, W.line ("case", K.concl th)) :: acc) (w, th)
          end
  in
    fun write file n =
      let val out = TextIO.openOut file
          fun line (w, r) = TextIO.output (out, w ^ " 'case theorem\t" ^ (if r = "error" then "error\n" else r))
      in List.app line (List.concat (List.tabulate (n, fn _ => steps 6 [] (axiom ())))); TextIO.closeOut out end
  end
end;
