(* tests/mktds_kernel.ML: accepted and refused inferences of program/mktds/mktds_kernel.ML, and the side conditions
   proved in the theory compared with their computation. Run by tests/test_mktds_kernel.py. *)
local
  structure K = MKTDSKernel
  structure S = MKTDSSideConditions
  open MKTDSLanguage MKTDSDeduction
  fun check name ok = print ((if ok then "@@ok " else "@@FAIL ") ^ name ^ "\n")
  fun refused name f = check name ((ignore (f ()); false) handle MKTDS _ => true)
  val (x, y, z) = (V "x", V "y", V "z")
  val (vx, vy, vz) = (Var x, Var y, Var z)
  val (P, Q, T) = (Meta ("P", Form), Meta ("Q", Form), Meta ("T", Term))
  val mx = MV "x"
  val empty = sy "empty_class" []
  fun not_equal s t = neg (eq s t)
  fun mk vars exprs = {vars = vars, exprs = exprs}

  (* the rules of a concrete proof decide their side conditions *)
  val other = all x (ex y (not_equal vx vy))
  val _ = refused "allE: a bound variable catches the term" (fn () => K.allE vy (K.assume other))
  val _ = check "allE: another term" (K.concl (K.allE vz (K.assume other)) = ex y (not_equal vz vy))
  val _ = refused "allE of a formula" (fn () => K.allE (bot ()) (K.assume other))
  val _ = refused "allI: free in a hypothesis" (fn () => K.allI x (K.assume (mem vx vy)))
  val _ = check "allI: not free" (K.concl (K.allI z (K.assume (mem vx vy))) = all z (mem vx vy))
  val _ = refused "leibniz: capture" (fn () => K.axiom "leibniz" (mk [("x", x)] [("P", ex y (mem vx vy)), ("S", vy), ("T", vz)]))
  val _ = refused "comprehension: capture" (fn () => K.axiom "comprehension_elim" (mk [("x", x)] [("P", ex y (mem vx vy)), ("T", vy)]))
  val _ = refused "comprehension: no sethood" (fn () =>
    K.impE (K.axiom "comprehension_intro" (mk [("x", x)] [("P", eq vx vx), ("T", vz)])) (refl vz))
  val _ = refused "impE: another premise" (fn () => K.impE (K.assume (imp P Q)) (K.assume Q))
  val _ = refused "an axiom with the wrong sort" (fn () => K.axiom "refl" (mk [] [("T", bot ())]))
  val _ = refused "unknown axiom" (fn () => K.axiom "falsity" none)
  val _ = refused "ill-formed" (fn () => K.assume (Node ("In", [], [vx])))
  val _ = refused "a metavariable with two sorts" (fn () => K.assume (mem (Meta ("P", Term)) (class x P)))

  (* definitions *)
  fun define name vars args apart body =
    fn () => K.define {name = name, vars = vars, args = args, apart = apart, body = body, result = Form}
  val a = ("A", Term) val A = Meta a
  val _ = refused "definition: a free variable" (define "D1" [] [a] [] (mem A (Var mx)))
  val _ = refused "definition: a name for a variable" (define "D2" [] [a] [] (all x (mem A vx)))
  val _ = refused "definition: another metavariable" (define "D3" [] [a] [] Q)
  val _ = refused "definition: again" (define "And" [] [("P", Form), ("Q", Form)] [] (imp P Q))
  val _ = refused "definition: x is free in A" (define "D4" ["x"] [a, ("P", Form)] [] (conj (mem A A) (all mx P)))
  val _ = refused "definition: through itself" (define "D5" [] [a] [] (neg (sy "D5" [A])))
  val _ = check "definition" ((define "D6" ["x"] [a, ("P", Form)] [("x", "A")] (conj (mem A A) (all mx P)) (); true))
  val _ = refused "unfold_scheme: x is free in A" (fn () => K.unfold_scheme [] (bi "AllIn" x [vx, bot ()]))
  val _ = refused "unfold: the auxiliary variable is free" (fn () => unfold [x] (set vx))
  val set_sentence = all x (iff (set vx) (ex y (mem vx vy)))
  val _ = check "a predicate symbol is defined by a sentence"
    (let val th = K.definition "Set" [x, y] in K.concl th = set_sentence andalso K.is_theorem th end)
  val _ = refused "definition: a bound variable twice" (fn () => K.definition "Set" [x, x])
  val _ = refused "definition: too few bound variables" (fn () => K.definition "Set" [x])
  val _ = refused "definition: the instance binds the argument" (fn () => K.allE vy (K.definition "Set" [x, y]))
  val _ = refused "definition: a connective has a scheme" (fn () => K.definition "And" [])
  val _ = refused "unfold_scheme: a predicate symbol has a sentence" (fn () => K.unfold_scheme [y] (set vx))
  val _ = refused "fold_scheme: a predicate symbol has a sentence" (fn () => K.fold_scheme [y] (set vx))
  val _ = check "each function and predicate symbol is defined by a theorem, each other symbol by a scheme"
    (List.all (fn d => is_scheme d orelse K.is_theorem (K.definition (#name d) (MKTDSPrint.bound_names d))) (K.definitions ())
     andalso List.all (fn d => is_scheme d = member (#name d)
       ["Not", "And", "Or", "Iff", "Ex", "ExUnique", "AllSet", "AllIn", "ExIn", "D6"]) (K.definitions ()))
  val _ = refused "allE under a defined binder" (fn () => K.allE vx (K.assume (all z (bi "AllIn" x [vz, mem vx vz]))))

  (* theorem schemes: the conditions of an instance stay until they are proved *)
  fun scheme name = #theorem (valOf (List.find (fn s => #name s = name) MKTDSTheorems.schemes))
  val rename = scheme "rename_all"
  val good = K.instantiate (mk [("x", x), ("y", z)] [("P", ex y (not_equal vx vy))]) rename
  val bad = K.instantiate (mk [("x", x), ("y", y)] [("P", ex y (not_equal vx vy))]) rename
  val _ = check "a scheme is no theorem" (not (K.is_theorem rename))
  val _ = check "an instance is no theorem before its conditions are proved"
    (not (K.is_theorem good) andalso List.all (holds []) (K.conds good) andalso K.is_theorem (S.discharge_all good))
  val _ = check "a false instance" (K.concl bad = imp other (all y (ex y (not_equal vy vy))) andalso not (List.all (holds []) (K.conds bad)))
  val _ = refused "a false condition is not proved" (fn () => S.discharge_all bad)
  val _ = refused "discharge: another statement" (fn () => K.discharge (S.metalemma (Distinct (x, y))) bad)
  val _ = refused "discharge: a hypothesis is left" (fn () => K.discharge (K.assume (K.statement (hd (K.conds good)))) good)
  val _ = refused "discharge: by a conditional theorem" (fn () =>
    let val c = hd (K.conds good) val s = K.statement c
    in K.discharge (K.with_conditions [Distinct (x, x)] (S.metalemma c)) good end)
  val _ = refused "a statement with a metavariable" (fn () => K.statement (NotFree (x, P)))
  val _ = refused "an instance of the wrong sort" (fn () => K.instantiate (mk [] [("P", vx)]) rename)
  val _ = check "all_and has no condition, but metavariables"
    (null (K.conds (scheme "all_and")) andalso not (K.is_theorem (scheme "all_and")))

  (* the prover succeeds exactly for the conditions that hold *)
  val seed = ref 0w12345 : Word.word ref
  fun random n =
    (seed := Word.andb (!seed * 0w1103515245 + 0w12345, 0wx7fffffff); Word.toInt (Word.mod (Word.>> (!seed, 0w8), Word.fromInt n)))
  fun name () = List.nth ([x, y, z], random 3)
  fun term 0 = Var (name ())
    | term n = case random 4 of 0 => class (name ()) (form (n - 1)) | 1 => choice (term (n - 1)) | _ => Var (name ())
  and form 0 = mem (term 0) (term 0)
    | form n = case random 6 of
        0 => imp (form (n - 1)) (form (n - 1)) | 1 => all (name ()) (form (n - 1)) | 2 => ex (name ()) (form (n - 1))
      | 3 => eq (term (n - 1)) (term (n - 1)) | 4 => set (term (n - 1)) | _ => mem (term (n - 1)) (term (n - 1))
  fun random_condition () = case random 5 of
      0 => Distinct (name (), name ()) | 1 => NotFree (name (), form 3) | _ => FreeFor (term 2, name (), form 3)
  fun proved c = K.concl (S.metalemma c) = K.statement c handle MKTDS _ => false
  val conditions = List.tabulate (300, fn _ => random_condition ())
  val wrong = List.filter (fn c => proved c <> holds [] c) conditions
  val _ = check "a condition is proved exactly when it holds" (null wrong)
  val _ = check "conditions of both kinds were tried"
    (List.exists (holds []) conditions andalso List.exists (not o holds []) conditions)

  (* the axioms are those of BASE, all definitions unfolded *)
  val _ = List.app (fn (n, _) =>
      if String.isPrefix "comprehension" n then ()
      else check ("axiom of BASE " ^ n) (K.is_theorem (MKTDSFromBase.leaf [] (BaseKernel.axiom n))))
    BaseLanguage.axioms
  val _ = check "every theorem is one" (List.all (fn e => K.is_theorem (#theorem e) andalso null (K.hyps (#theorem e))) MKTDSTheorems.entries)
in end;
