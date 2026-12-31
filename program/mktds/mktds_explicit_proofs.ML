(* program/mktds/mktds_explicit_proofs.ML: proofs in PA that are written out as terms, also below quantifiers, and a check of such terms in MKTDS.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_induction.ML.dev.md.

   A proof is a term of by_axiom and by_mp. Each axiom of PA with quantifiers in front is an axiom again, so a derivation can be written below
   "for all x, for all y": distributed_proof and distributed_twice do modus ponens there. *)
use "mktds/mktds_consistency_selector.ML";
structure MKTDSExplicitProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    val x_ = F.x_
    val forall = A.forall
  in
    (* ---- modus ponens below quantifiers ----
       From a proof u of "for all y, a --> b": the proof of (for all y, a) --> (for all y, b); and the same for "for all x, for all y". *)
    fun distribution y a b = oimp (forall y (oimp a b)) (oimp (forall y a) (forall y b))
    val () = define_term ("distributed_proof", ["y", "a", "b", "u"], by_mp (by_axiom (distribution vy va vb)) vu)
    fun distributed y a b u = sy "distributed_proof" [y, a, b, u]
    val () = define_term ("distributed_twice", ["y", "a", "b", "u"],
          distributed x_ (forall vy va) (forall vy vb)
            (by_mp (distributed x_ (forall vy (oimp va vb)) (oimp (forall vy va) (forall vy vb)) (by_axiom (forall x_ (distribution vy va vb)))) vu))
    fun distributed_twice y a b u = sy "distributed_twice" [y, a, b, u]
    (* the propositional axioms below "for all x, for all y", as proofs *)
    val () = List.app define_term
      [("first_twice", ["y", "a", "b"], by_axiom (forall x_ (forall vy (oimp va (oimp vb va))))),
       ("second_twice", ["y", "a", "b", "c"], by_axiom (forall x_ (forall vy (oimp (oimp va (oimp vb vc)) (oimp (oimp va vb) (oimp va vc)))))),
       ("classical_twice", ["y", "a"], by_axiom (forall x_ (forall vy (oimp (oimp (oimp va code_bot) code_bot) va))))]
    val () = constructors := !constructors @ ["distributed_proof", "distributed_twice", "first_twice", "second_twice", "classical_twice"]

    (* ---- derivations below the quantifiers ys ----
       (term, formula): the term proves "for all ys, formula". ys: [], [y], or [x_, y] *)
    type written = expr * expr
    fun below ys q = List.foldr (fn (y, q) => forall y q) q ys
    fun sides q = case q of Node ("code_imp", _, [a, b]) => (a, b) | _ => raise MKTDS "explicit proof: no implication"
    fun axiom ys q : written = (by_axiom (below ys q), q)
    fun detach ys ((u, i) : written) ((v, a') : written) : written =
      let val (a, b) = sides i
          val () = if a = a' then () else raise MKTDS "explicit proof: another premise"
      in case ys of
          [] => (by_mp u v, b) | [y] => (by_mp (distributed y a b u) v, b)
        | [x, y] => if x = x_ then (by_mp (distributed_twice y a b u) v, b) else raise MKTDS "explicit proof: the first name"
        | _ => raise MKTDS "explicit proof: too many quantifiers" end
    fun named_axiom f us ys q : written = case ys of [_, y] => (sy f (y :: us), q) | _ => axiom ys q
    fun first ys (a, b) = named_axiom "first_twice" [a, b] ys (oimp a (oimp b a))
    fun second ys (a, b, c) = named_axiom "second_twice" [a, b, c] ys (oimp (oimp a (oimp b c)) (oimp (oimp a b) (oimp a c)))
    fun classical ys a = named_axiom "classical_twice" [a] ys (oimp (oimp (oimp a code_bot) code_bot) a)
    (* a derivation: Lam (a, t) discharges the hypothesis Hyp a; it is eliminated as in MKTDSProofCodes.derive *)
    datatype derivation = Hyp of expr | Written of written | App of derivation * derivation | Lam of expr * derivation | Classical of expr
    fun formula t = case t of
        Hyp a => a | Written (_, q) => q | App (s, _) => #2 (sides (formula s)) | Lam (a, t) => oimp a (formula t)
      | Classical a => oimp (oimp (oimp a code_bot) code_bot) a
    fun written_below ys t : written =
      let
        fun uses a t = case t of Hyp b => a = b | App (s, t) => uses a s orelse uses a t | _ => false
        fun K (a, b) = Written (first ys (a, b))
        fun S abc = Written (second ys abc)
        fun out a t =
          if not (uses a t) then App (K (formula t, a), t) else case t of
            App (s, r) =>
              if r = Hyp a andalso not (uses a s) then s
              else let val (b, c) = sides (formula s) in App (App (S (a, b, c), out a s), out a r) end
          | _ => let val i = oimp a a in App (App (S (a, i, a), K (a, i)), K (a, a)) end
        fun simple t = case t of
            Lam (a, t) => out a (simple t) | App (s, t) => App (simple s, simple t) | Classical a => Written (classical ys a) | _ => t
        fun run t = case t of Written w => w | App (s, t) => detach ys (run s) (run t) | _ => raise MKTDS "explicit proof: an open hypothesis"
      in run (simple t) end

    (* ---- the check of a term ----
       known: |- u is a proof of a in PA, |- a is an axiom of PA, |- y is a name, |- isSet a, for the parts of the term that are not opened. *)
    type known = {proofs : thm list, axioms : thm list, names : thm list, sets : thm list}
    val pa = A.pa
    datatype shape = First of expr * expr | Second of expr * expr * expr | Classical_ of expr | Distribution of expr * expr * expr
    fun shape q =                             (* the kind of an axiom that shows its kind *)
      let
        fun imp_ q = case q of Node ("code_imp", _, [a, b]) => SOME (a, b) | _ => NONE
        fun try [] = raise MKTDS "explicit proof: not a known axiom"
          | try ((s, r) :: more) = if r = q then s else try more
        val first_ = (case imp_ q of SOME (a, r) => (case imp_ r of SOME (b, _) => [(First (a, b), oimp a (oimp b a))] | _ => []) | _ => [])
        val second_ = (case imp_ q of SOME (l, _) => (case imp_ l of SOME (a, r) => (case imp_ r of
              SOME (b, c) => [(Second (a, b, c), #2 (second [] (a, b, c)))] | _ => []) | _ => []) | _ => [])
        val classical_ = (case imp_ q of SOME (_, a) => [(Classical_ a, #2 (classical [] a))] | _ => [])
        val distribution_ = (case q of Node (_, _, [Node ("code_forall", _, [y, i]), _]) =>
              (case imp_ i of SOME (a, b) => [(Distribution (y, a, b), distribution y a b)] | _ => []) | _ => [])
      in try (first_ @ second_ @ classical_ @ distribution_) end
    fun axiom_member (k : known) q =          (* |- q in PA *)
      let
        val sets = List.map A.member_set (#names k) @ #sets k
        fun name y = List.find (fn h => element h = y) (#names k)
        and element h = case concl h of Node (_, _, [y, _]) => y | _ => raise MKTDS "axiom_member"
        fun member s ws facts = A.axiom_member s q sets ws (facts @ List.map (is_set sets) ws @ [refl q])
        fun propositional (a, b, c) f us =
          let val ss = List.map (is_set sets) [a, b, c]
          in up_to [f, "code_neg"] (mem q pa) (A.axiom_member "propositional_axioms" (sy f us) ss [a, b, c] (ss @ [refl (sy f us)])) end
      in case List.find (fn h => element h = q) (#axioms k) of
          SOME h => h
        | NONE => (case q of
            Node ("code_forall", _, [y, a]) =>
              let val hy = (case name y of SOME h => h | NONE => raise MKTDS "axiom_member: not a known name")
                  val ha = axiom_member k a
              in A.in_least (q, pa) (is_set sets q) (fn (cs, lift) => allInE (allInE (List.last cs) hy) (lift ha)) end
          | _ => (case shape q of
              First (a, b) => propositional (a, b, zero) "axiom_k" [a, b] | Second (a, b, c) => propositional (a, b, c) "axiom_s" [a, b, c]
            | Classical_ a => propositional (a, zero, zero) "axiom_dn" [a]
            | Distribution (y, a, b) => (case name y of SOME hy => member "distribution_axioms" [y, a, b] [hy]
                | NONE => raise MKTDS "axiom_member: not a known name"))) end
    fun proof_sides h = case concl h of Node ("isProofOf", _, [u, a, _]) => (u, a) | _ => raise MKTDS "proof_sides"
    (* |- f(us) is a proof of a, from |- the definition of f(us) is one *)
    fun folded_proof t th = case concl th of
        Node (_, _, [_, a, d]) => move (fn w => proof w a d) (sym (unfold [] t)) th | _ => raise MKTDS "folded_proof"
    (* rules for symbols: from the check of the parts of f(us) to |- f(us) is a proof. Other symbols are opened. *)
    val symbol_rules = ref [] : (string * (known -> (expr -> thm) -> expr list -> thm)) list ref
    fun check (k : known) u =                 (* |- u is a proof in PA of its formula *)
      case List.find (fn h => #1 (proof_sides h) = u) (#proofs k) of
        SOME h => h
      | NONE =>
          let val sets = List.map A.member_set (#names k) @ #sets k
          in case u of
              Node ("by_axiom", _, [a]) => impE (at_with [is_set sets a] [pa, a] axiom_lemma) (axiom_member k a)
            | Node ("by_mp", _, [v, w]) =>
                let val (hv, hw) = (check k v, check k w)
                    val (a, b) = sides (#2 (proof_sides hv))
                    val () = if a = #2 (proof_sides hw) then () else raise MKTDS "check: another premise"
                in impEs (at_with (List.map (is_set sets) [v, w, a, b]) [pa, v, w, a, b] mp_lemma) [hv, hw] end
            | Node (f, _, us) => (case List.find (fn (g, _) => f = g) (!symbol_rules) of
                SOME (_, rule) => rule k (check k) us | NONE => folded_proof u (check k (definiens (unfold [] u))))
            | _ => raise MKTDS "check: not a known proof" end
    val x_name = F.name_of x_
    val [ha, hb, hu] = List.map (assume o set) [va, vb, vu]
    val hy = assume (mem vy A.names)
    fun rule_below f ys =
      let val h = assume (proof vu (below ys (forall vy (oimp va vb))) pa)
          val t = sy f [vy, va, vb, vu]
          val th = check {proofs = [h], axioms = [], names = [x_name, hy], sets = [ha, hb, hu]} (definiens (unfold [] t))
          val law = allInI y A.names (allSetIs [a, b, u] (impI (concl h) (folded_proof t th)))
          fun rule (k : known) check_ us = (case us of
              [y, a, b, u] =>
                let val hy = valOf (List.find (fn h => case concl h of Node (_, _, [z, _]) => z = y | _ => false) (#names k))
                    val sets = List.map A.member_set (#names k) @ #sets k
                in impE (at_with (List.map (is_set sets) [a, b, u]) [a, b, u] (allInE law hy)) (check_ u) end
            | _ => raise MKTDS "rule_below")
      in (symbol_rules := (f, rule) :: !symbol_rules; law) end
    val distributed_is_proof = rule_below "distributed_proof" []
    val distributed_twice_is_proof = rule_below "distributed_twice" [x_]
  end
end;
