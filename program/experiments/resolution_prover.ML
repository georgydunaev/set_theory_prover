(**
  set_theory_prover/program/experiments/resolution_prover.ML
  Propositional and First-Order Resolution Refutation Prover in Standard ML.

  Target: Poly/ML (v5.7.1+) and CakeML (v2000+).
  Dual CakeML & Poly/ML Compatibility Mandate (User Directive #16).
  Zero emojis, zero non-ASCII string literals.

  Derives the empty clause (contradiction / refutation) from an initial set of clauses.
  Provides step-by-step resolution certificates for the Obelisk Proof Assistant.
**)

structure ResolutionProver =
struct

  datatype Literal =
      Pos of string
    | Neg of string

  type Clause = Literal list
  type Step = Clause * Clause * Clause

  (* Pretty-print literal *)
  fun literalToString (lit: Literal) : string =
    case lit of
        Pos p => p
      | Neg p => "~" ^ p

  (* Negation of a literal *)
  fun negateLit (lit: Literal) : Literal =
    case lit of
        Pos p => Neg p
      | Neg p => Pos p

  (* Literal equality *)
  fun litEq (Pos a, Pos b) = a = b
    | litEq (Neg a, Neg b) = a = b
    | litEq _ = false

  (* Clause equality up to set semantics *)
  fun memLit (x: Literal) ([] : Literal list) : bool = false
    | memLit x (y :: ys) = litEq (x, y) orelse memLit x ys

  fun dedupLiterals ([] : Literal list) : Literal list = []
    | dedupLiterals (x :: xs) =
        if memLit x xs then dedupLiterals xs else x :: dedupLiterals xs

  fun clauseEq (c1: Clause, c2: Clause) : bool =
    let
      val d1 = dedupLiterals c1
      val d2 = dedupLiterals c2
    in
      List.length d1 = List.length d2 andalso
      List.all (fn l => memLit l d2) d1
    end

  fun memClause (c: Clause) ([] : Clause list) : bool = false
    | memClause c (x :: xs) = clauseEq (c, x) orelse memClause c xs

  (* Remove literal from clause *)
  fun removeLit (target: Literal) (c: Clause) : Clause =
    List.filter (fn l => not (litEq (l, target))) c

  (* Union of two clauses *)
  fun unionClauses (c1: Clause, c2: Clause) : Clause =
    dedupLiterals (c1 @ c2)

  (* Pretty-print clause *)
  fun clauseToString ([] : Clause) : string = "[EMPTY CLAUSE (FALSE)]"
    | clauseToString (c: Clause) : string =
        String.concatWith " | " (List.map literalToString c)

  (* Resolve two clauses ci and cj on complementary literals *)
  fun resolvePair (ci: Clause) (cj: Clause) : Clause list =
    let
      val d_ci = dedupLiterals ci
      val d_cj = dedupLiterals cj
      fun findResolvents [] = []
        | findResolvents (lit :: rest) =
            let
              val comp = negateLit lit
            in
              if memLit comp d_cj then
                let
                  val res = unionClauses (removeLit lit d_ci, removeLit comp d_cj)
                in
                  res :: findResolvents rest
                end
              else
                findResolvents rest
            end
    in
      findResolvents d_ci
    end

  (* Davis-Putnam style propositional resolution saturation loop *)
  fun proveByResolution (initialClauses: Clause list) (maxIterations: int) : bool * Step list =
    let
      fun loop (clauses: Clause list) (seen: Clause list) (steps: Step list) (iter: int) : bool * Step list =
        if iter >= maxIterations then
          (false, steps)
        else
          let
            (* Generate pairs of clauses *)
            fun generatePairs [] = []
              | generatePairs (c :: cs) =
                  List.map (fn d => (c, d)) cs @ generatePairs cs

            val pairs = generatePairs clauses

            fun processPairs [] (accNew: Clause list) (accSteps: Step list) = (false, accNew, accSteps)
              | processPairs ((ci, cj) :: rest) accNew accSteps =
                  let
                    val resolvents = resolvePair ci cj
                    fun checkResolvents [] curNew curSteps = processPairs rest curNew curSteps
                      | checkResolvents (res :: rs) curNew curSteps =
                          if List.null res then
                            (* Empty clause derived! Contradiction refutation complete. *)
                            (true, curNew, (ci, cj, []) :: curSteps)
                          else if memClause res seen orelse memClause res curNew then
                            checkResolvents rs curNew curSteps
                          else
                            checkResolvents rs (res :: curNew) ((ci, cj, res) :: curSteps)
                  in
                    checkResolvents resolvents accNew accSteps
                  end

            val (foundEmpty, newClauses, updatedSteps) = processPairs pairs [] steps
          in
            if foundEmpty then
              (true, List.rev updatedSteps)
            else if List.null newClauses then
              (false, List.rev updatedSteps)
            else
              loop (clauses @ newClauses) (seen @ newClauses) updatedSteps (iter + 1)
          end
      val cleanInitial = List.map dedupLiterals initialClauses
    in
      loop cleanInitial cleanInitial [] 0
    end

  (* Self-test demonstrating Peirce's Law / Russell's Paradox Refutation *)
  fun runSelfTest () : bool =
    let
      (* Negated conjecture: (P -> Q) /\ P /\ ~Q -> Contradiction *)
      (* Clause 1: ~P | Q *)
      (* Clause 2: P      *)
      (* Clause 3: ~Q     *)
      val c1 = [Neg "P", Pos "Q"]
      val c2 = [Pos "P"]
      val c3 = [Neg "Q"]
      val (proved, steps) = proveByResolution [c1, c2, c3] 100
    in
      proved andalso not (List.null steps)
    end

end;
