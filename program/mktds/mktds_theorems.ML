(* program/mktds/mktds_theorems.ML: theorem schemes of MKTDS, and theorems that use them. Load after
   mktds_side_conditions.ML. Untrusted: every theorem is a value of MKTDSKernel.thm. *)

structure MKTDSTheorems =
struct
  local
    open MKTDSLanguage MKTDSKernel MKTDSDeduction
    val (P, Q) = (Meta ("P", Form), Meta ("Q", Form))
    val T = Meta ("T", Term)
    val (x, y) = (MV "x", MV "y")
    (* p[t/x] as the kernel writes it *)
    fun at t x p = put [] t x p
  in
    type scheme = {name : string, meaning : string, theorem : thm}
    (* a use of a scheme in a proof: its name and the side conditions of the instance *)
    type use = string * cond list
    type entry = {name : string, meaning : string, uses : use list, theorem : thm}

    val all_and =
      let val h = all x (conj P Q) val th = allE (Var x) (assume h)
      in impI h (andI (allI x (andE1 th)) (allI x (andE2 th))) end
    val vacuous_all = with_conditions [NotFree (x, P)] (impI P (allI x (assume P)))
    val all_imp =
      let val h = all x (imp P Q)
      in impI h (impI P (allI x (impE (allE (Var x) (assume h)) (assume P)))) end
    val rename_all = let val h = all x P in impI h (allI y (allE (Var y) (assume h))) end
    val ex_intro = let val p = at T x P in impI p (exI x P T (assume p)) end
    val ex_elim =
      let val (h, e) = (all x (imp P Q), ex x P)
      in impI h (impI e (exE (assume e) (impE (allE (Var x) (assume h)) (assume P)))) end
    val class_member =
      let
        val m = mem T (class x P)
        val right = conj (set T) (at T x P)
        val r = assume right
        (* all x. x in {x | P} --> isSet x; y is the bound variable in the definition of Set *)
        val h = mem (Var x) (class x P)
        val some = exI y (mem (Var x) (Var y)) (class x P) (with_conditions [Distinct (x, y)] (assume h))
        val sets = allI x (impI h (impE (iffE2 (allE (Var x) (definition "isSet" [x, y]))) some))
        val elim = andI (impE (allE T sets) (assume m)) (impE (class_elim x P T) (assume m))
      in iffI (impI m elim) (impI right (impEs (class_intro x P T) [andE1 r, andE2 r])) end

    val schemes : scheme list = List.map (fn (n, m, th) => {name = n, meaning = m, theorem = th})
      [("all_and", "a universal quantifier distributes over a conjunction", all_and),
       ("vacuous_all", "a formula in which x is not free may be quantified over x", vacuous_all),
       ("all_imp", "a premise in which x is not free moves out of the quantifier", all_imp),
       ("rename_all", "the bound variable of a universal formula may be renamed", rename_all),
       ("ex_intro", "an instance gives the existential formula", ex_intro),
       ("ex_elim", "what follows from every instance follows from the existential formula", ex_elim),
       ("class_member", "the elements of {x | P} are the sets that satisfy P", class_member)]

    (* ---- the use of schemes ---- *)
    val used : use list ref = ref []
    fun scheme name a =
      case List.find (fn s : scheme => #name s = name) schemes of
        NONE => raise MKTDS ("no scheme " ^ name)
      | SOME s => let val th = instantiate a (#theorem s) in (used := !used @ [(name, conds th)]; th) end
    (* the proof is run, then every side condition is proved and discharged *)
    fun entry (name, meaning, proof) : entry =
      let
        val _ = used := []
        val th = MKTDSSideConditions.discharge_all (proof ())
      in
        if is_theorem th andalso null (hyps th) then {name = name, meaning = meaning, uses = !used, theorem = th}
        else raise MKTDS ("not a theorem: " ^ name)
      end

    local
      val (x, y, z) = (V "x", V "y", V "z")
      val (vx, vy, vz) = (Var x, Var y, Var z)
      val empty = sy "empty_class" []
      fun given th = fn () => th
      (* {x | x is not in x} *)
      val not_own = neg (mem vx vx)
      val r = class x not_own
      fun russell () =
        let
          val member = scheme "class_member" {vars = [("x", x), ("y", y)], exprs = [("P", not_own), ("T", r)]}
          val out = notI (mem r r) (notE (andE2 (impE (iffE1 member) (assume (mem r r)))) (assume (mem r r)))
        in notI (set r) (notE out (impE (iffE2 member) (andI (assume (set r)) out))) end
      (* some set has no elements *)
      fun empty_set () =
        let
          val none = all y (neg (mem vy vx))
          val nothing = scheme "class_member" {vars = [("x", V "u"), ("y", V "v")], exprs = [("P", bot ()), ("T", vy)]}
          val in_empty = mem vy empty
          val absurd = impE (iffE1 nothing) (impE (replace z (mem vy vz) (unfold [V "u"] empty)) (assume in_empty))
          val p = conj (set vx) none
          val th = andI MKTDSSideConditions.empty_is_set (allI y (notI in_empty (andE2 absurd)))
        in impE (scheme "ex_intro" {vars = [("x", x)], exprs = [("P", p), ("T", empty)]}) th end
      fun renamed () =
        let val p = imp (set vx) (ex z (mem vx vz))
        in scheme "rename_all" {vars = [("x", x), ("y", y)], exprs = [("P", p)]} end
    in
      val entries : entry list = List.map entry
        [("empty_is_set", "the empty class is a set", given MKTDSSideConditions.empty_is_set),
         ("pair_is_set", "an ordered pair of sets is a set", given MKTDSSideConditions.pair_is_set),
         ("pair_injective", "equal ordered pairs of sets have equal components", given MKTDSSideConditions.pair_injective),
         ("empty_set_exists", "some set has no elements", empty_set),
         ("russell_class_is_proper", "the class of the sets that are not in themselves is no set", russell),
         ("renamed", "an example: a bound variable renamed by the scheme rename_all", renamed)]
    end
  end
end;
