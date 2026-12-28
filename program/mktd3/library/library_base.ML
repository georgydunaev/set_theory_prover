(**
  set_theory_prover/program/mktd3/library/library_base.ML
  The SML part of the MKTD3 library: term constructors, the types of the pedestal's symbols, the record type,
  and the searches that build proof terms (by classEquation N, by routine N in the .mktd3 files). The
  axioms, the definitions and the records are in program/mktd3/theories/*.mktd3.
**)

structure LibraryBase =
struct

  open DependentSyntax
  open DependentEval
  open DependentTypeChecker


  (* Helper shorthand constructors *)
  fun Impl a b = Pi ("_", a, b)
  fun And a b = Sigma ("_", a, b)
  (* A or B: the defined type Or (DependentEval.definitionTable) *)
  fun Or a b = App (App (Const "Or", a), b)
  fun Forall x sort body = Pi (x, sort, body)
  (* [WHY] #8096 step 3: impredicative existential (DependentEval.existsP), a proposition like
     Or. ExIntro / ExElim are its introduction and elimination. *)
  fun Exists x sort body = DependentEval.existsP (x, sort, body)
  (* the proof of True (True := Pi P:Prop. P -> P, definitionTable) *)
  val TrueIntro = Lam ("P", TProp, Lam ("h", Var "P", Var "h"))
  (* ExIntro (x, sort, body) w prf : Exists x sort body, given prf : body[w/x] *)
  fun ExIntro (x, sort, body) (w: Term) (prf: Term) : Term =
    let
      val used = x :: DependentEval.freeVars sort @ DependentEval.freeVars body @
                 DependentEval.freeVars w @ DependentEval.freeVars prf
      val c = DependentEval.fresh "C" (x :: DependentEval.freeVars sort @ DependentEval.freeVars body)
      val k = DependentEval.fresh "k" (c :: used)
    in
      Lam (c, TProp, Lam (k, Pi (x, sort, Pi ("_", body, Var c)), App (App (Var k, w), prf)))
    end
  (* ExElim h goal (x, sort, body) hx inner : goal, where h : Exists x sort body and
     inner : goal under x : sort, hx : body *)
  fun ExElim (h: Term) (goal: Term) (x, sort, body) (hx: string) (inner: Term) : Term =
    App (App (h, goal), Lam (x, sort, Lam (hx, body, inner)))

  fun In x y = App (App (Const "In", x), y)
  fun Eq x y = Id (TClass, x, y)
  fun Subset x y = App (App (Const "Subclass", x), y)
  fun IsSet x = App (Const "isSet", x)
  fun IsProper x = App (Const "isProper", x)
  fun Power x = App (Const "Power", x)
  val EmptySet = Const "EmptySet"
  val UnivV = Const "V"
  val Omega = Const "omega"
  fun Ind x = App (Const "isIndClass", x)
  fun Trans x = App (Const "isTransClass", x)
  fun Ord x = App (Const "isOrdClass", x)
  fun Func x = App (Const "isFunc", x)
  fun UPair a b = App (App (Const "UPair", a), b)
  (* Kuratowski encoding, retained only for explicit set-level calculations.
     The general class pair below is Dunaev-tagged and must not use this. *)
  fun OPair a b = UPair (UPair a a) (UPair a b)
  (* A <--> B: the defined type Iff (DependentEval.definitionTable), i.e. (A -> B) x (B -> A) *)
  fun Iff a b = App (App (Const "Iff", a), b)
  (* [WHY] Iff is a type former on Prop. Two large types (e.g. strong Sigma over Class, M4) have
     no Iff; their mutual implication is the explicit pair, written out by IffLarge. *)
  fun IffLarge a b = And (Impl a b) (Impl b a)
  fun NatAdd (a: Term) (b: Term) : Term =
    NatRec (Lam ("_", TNat, TNat), b, Lam ("_", TNat, Lam ("ih", TNat, Succ (Var "ih"))), a)
  fun DefIff (lhs: Term) (rhs: Term) : Term =
    Pair (
      Lam ("h", lhs, Let ("res", rhs, Var "h", Var "res")),
      Lam ("h", rhs, Let ("res", lhs, Var "h", Var "res")))

  (* Derived closed equality proofs. Old pst_eq_* names (ax_ until 2026-12-05) are lookup labels only:
     they are absent from globalTheoremContext and never become trusted constants. *)
  val derivedEqualityTypes : Context = [
    ("pst_eq_subst", Forall "P" (Pi ("_", TClass, TProp)) (Forall "x" TClass (Forall "y" TClass (Impl (Eq (Var "x") (Var "y")) (Impl (App (Var "P", Var "x")) (App (Var "P", Var "y"))))))),
    ("pst_eq_sym", Forall "x" TClass (Forall "y" TClass (Impl (Eq (Var "x") (Var "y")) (Eq (Var "y") (Var "x"))))),
    ("pst_eq_trans", Forall "x" TClass (Forall "y" TClass (Forall "z" TClass (Impl (Eq (Var "x") (Var "y")) (Impl (Eq (Var "y") (Var "z")) (Eq (Var "x") (Var "z"))))))),
    ("pst_eq_cong_pr1", Forall "p1" TClass (Forall "p2" TClass (Impl (Eq (Var "p1") (Var "p2")) (Eq (App (Const "DunaevPr1", Var "p1")) (App (Const "DunaevPr1", Var "p2")))))),
    ("pst_eq_cong_pr2", Forall "p1" TClass (Forall "p2" TClass (Impl (Eq (Var "p1") (Var "p2")) (Eq (App (Const "DunaevPr2", Var "p1")) (App (Const "DunaevPr2", Var "p2"))))))
  ]

  val derivedEqualityProofs : (string * Term) list =
    let
      fun eqP a b = Eq a b
      fun leibniz (motive : Term) (x : Term) (y : Term) (h : Term) (px : Term) : Term =
        Transport (TClass, motive, x, y, h, px)
      fun pr1 t = App (Const "DunaevPr1", t)
      fun pr2 t = App (Const "DunaevPr2", t)
    in
      [
        ("pst_eq_subst",
         Lam ("P", Pi ("_", TClass, TProp),
           Lam ("x", TClass, Lam ("y", TClass,
             Lam ("h", eqP (Var "x") (Var "y"),
               Lam ("px", App (Var "P", Var "x"),
                 leibniz (Var "P") (Var "x") (Var "y") (Var "h") (Var "px"))))))),
        (* x = y  implies  y = x : transport Refl x along the motive w |-> w = x *)
        ("pst_eq_sym",
         Lam ("x", TClass, Lam ("y", TClass, Lam ("h", eqP (Var "x") (Var "y"),
           leibniz (Lam ("w", TClass, eqP (Var "w") (Var "x")))
                   (Var "x") (Var "y") (Var "h") (Refl (Var "x")))))),
        (* x = y, y = z  implies  x = z : transport h1 along w |-> x = w *)
        ("pst_eq_trans",
         Lam ("x", TClass, Lam ("y", TClass, Lam ("z", TClass,
           Lam ("h1", eqP (Var "x") (Var "y"), Lam ("h2", eqP (Var "y") (Var "z"),
             leibniz (Lam ("w", TClass, eqP (Var "x") (Var "w")))
                     (Var "y") (Var "z") (Var "h2") (Var "h1"))))))),
        (* p1 = p2  implies  pr1 p1 = pr1 p2 *)
        ("pst_eq_cong_pr1",
         Lam ("p1", TClass, Lam ("p2", TClass, Lam ("h", eqP (Var "p1") (Var "p2"),
           leibniz (Lam ("w", TClass, eqP (pr1 (Var "p1")) (pr1 (Var "w"))))
                   (Var "p1") (Var "p2") (Var "h") (Refl (pr1 (Var "p1"))))))),
        (* p1 = p2  implies  pr2 p1 = pr2 p2 *)
        ("pst_eq_cong_pr2",
         Lam ("p1", TClass, Lam ("p2", TClass, Lam ("h", eqP (Var "p1") (Var "p2"),
           leibniz (Lam ("w", TClass, eqP (pr2 (Var "p1")) (pr2 (Var "w"))))
                   (Var "p1") (Var "p2") (Var "h") (Refl (pr2 (Var "p1")))))))
      ]
    end

  fun equalityProof name =
    case List.find (fn (n, _) => n = name) derivedEqualityProofs of
      SOME (_, proof) => proof
    | NONE => raise Fail ("Unknown derived equality lemma: " ^ name)

  (* Typing context establishing foundational constants and axiomatic witnesses *)
  (* [WHY] (operator, 2026-12-20) Every symbol is defined before it is used, in the pedestal's
     definitionTable, by a definition of a .mktd3 file or by a definitional record of the library, except the symbols listed here,
     each with the reason it has no definition. The outline shows the reason beside the symbol and
     refuses a symbol that is neither defined nor listed (dependent_html_common.ML,
     outline2_check_defined). *)
  val primitiveSymbols : (string * string) list = [
    ("false_intro", "primitive: the introduction rule of False (DependentTypeChecker.falseRules)"),
    ("false_elim", "primitive: the elimination rule of False (DependentTypeChecker.falseRules)"),
    ("In", "primitive: membership, governed by the axioms"),
    ("choice", "primitive: the global choice operation, governed by axm_global_choice")
  ]

  val globalTheoremContext : Context = [
    (* [WHY] Prop is the sort of propositions, not a type of truth values: atoms are
       Prop-valued (In x y : Prop), and True / False are the only truth constants (top and
       bottom).  The lower-case true / false, used only to write atoms as Id(Prop, a, true),
       were removed on 2026-11-24 (docs/reference/models/mktd3_model.tex, M1). *)
    ("True", TProp)
    ] @ DependentTypeChecker.falseRules @ [
    ("EmptySet", TClass),
    ("In", Pi ("_", TClass, Pi ("_", TClass, TProp))),
    ("Iff", Pi ("_", TProp, Pi ("_", TProp, TProp))),
    ("Or", Pi ("_", TProp, Pi ("_", TProp, TProp))),
    ("isSet", Pi ("_", TClass, TProp)),
    ("UPair", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("TaggedElement", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("Mark", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("DOPair", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("set1", TClass),
    ("set2", TClass),
    ("BinUnion", Pi ("_", TClass, Pi ("_", TClass, TClass))),
    ("Singleton", Pi ("_", TClass, TClass)),
    ("Kappa", Pi ("_", Pi ("_", TClass, TProp), TClass))
  ] @
  (* the defined data constants (DefTerm, #8226) are declared with their types; their bodies are
     checked against these types at load time *)
  List.mapPartial (fn DependentEval.DefTerm (c, ty, _) => SOME (c, ty) | _ => NONE) DependentEval.pedestalDefinitions

  (* Structure of a Theorem with Statement and Proof Program *)
  type TheoremRecord = {
    id: int,
    name: string,
    statement: Term,
    proofProgram: Term
  }


  (* ------------------------------------------------------------------------ *)
  (* Proof terms. [WHY] Nothing here is trusted: each function returns a term,  *)
  (* and the type checker checks the finished term against the statement.       *)
  (* ------------------------------------------------------------------------ *)

  (* t : ty, with the type written out. [WHY] Application needs the type of the function to be a
     product as it stands; conversion unfolds the definitions, application does not. *)
  fun asT ty t = Let ("asT", ty, t, Var "asT")

  (* ty with the defined constants at its head unfolded *)
  fun unfoldStatement (ty: Term) : Term =
    let fun go u = case lookupDefinition u of SOME v => go (eval [] v) | NONE => u
    in case go ty of
      u as App (App (Const "In", z), c) =>
        (case lookupDefinition c of SOME c' => unfoldStatement (In z (eval [] c')) | NONE => u)
    | u => u
    end
  (* p : ty, used at the unfolded form of ty *)
  fun unfolded ty p = asT (unfoldStatement ty) p

  fun apply f args = List.foldl (fn (a, f') => App (f', a)) f args
  (* An earlier record, applied. [WHY] The proof names the record instead of repeating its proof
     (2026-12-14): repeated proofs were checked again at every use, and the cost multiplied along a
     chain of citations. A record is checked in the context of the records before it
     (VerifiedTheorems.citationContext), so a proof cannot cite itself. *)
  fun cite (th: TheoremRecord) args =
    apply (case #proofProgram th of Const c => Const c | _ => Const (#name th)) args
  fun lamClasses xs body = List.foldr (fn (x, b) => Lam (x, TClass, b)) body xs
  fun forallClasses xs body = List.foldr (fn (x, b) => Pi (x, TClass, b)) body xs

  fun Not a = Impl a (Const "False")
  fun Kappa x body = App (Const "Kappa", Lam (x, TClass, body))
  fun BinUnion a b = App (App (Const "BinUnion", a), b)
  fun BinInter a b = App (App (Const "BinInter", a), b)
  fun UnionOf a = App (Const "Union", a)
  fun InterOf a = App (Const "Inter", a)
  fun Single a = App (Const "Singleton", a)
  fun Successor a = App (Const "Succ", a)
  fun CardLessEq a b = App (App (Const "CardLessEq", a), b)
  val On = Const "ON"

  fun eqSym x y h = apply (equalityProof "pst_eq_sym") [x, y, h]
  fun eqTrans x y z h k = apply (equalityProof "pst_eq_trans") [x, y, z, h, k]
  (* h : x = y and p : body[x/v] give body[y/v] *)
  fun rewrite (v, body) x y h p = Transport (TClass, Lam (v, TClass, body), x, y, h, p)
  (* t : a (left) or t : b gives a or b; the bound proposition must not capture a variable of t *)
  fun orIntro a b left t =
    let val c = fresh "C" (freeVars a @ freeVars b @ freeVars t)
    in Lam (c, TProp, Lam ("l%", Impl a (Var c), Lam ("r%", Impl b (Var c),
         App (Var (if left then "l%" else "r%"), t)))) end
  (* p : a or b, from which l : a -> goal and r : b -> goal give goal *)
  fun orElim a b p goal l r = apply (unfolded (Or a b) p) [goal, l, r]
  fun exFalso goal p = App (App (Const "false_elim", goal), p)
  (* body : False under h : not goal *)
  fun byContradiction goal h body = App (App (Const "pst_dneg_elim", goal), Lam (h, Not goal, body))
  fun inClass z a p q = asT (In z a) (asT (unfoldStatement (In z a)) (Pair (p, q)))
  (* s : Subset a b and h : z in a give z in b *)
  fun useSubset a b s z h = App (App (unfolded (Subset a b) s, z), h)
  (* [WHY] The search cites the named facts instead of proving them again in each proof: thm_a06 and
     thm_a07 (a or b from a, from b) and thm_true of logic.mktd3, thm_member_is_set (an element is a set)
     and thm_every_set_in_v of set_axioms.mktd3, and the inclusions of membership.mktd3: a class in a
     union and in V, and a union, intersection or pair in the same with its two classes exchanged; every
     file with a tactic proof comes after these. *)
  fun citeMemberIsSet z a h = apply (Const "thm_member_is_set") [z, a, h]
  (* t : a (left) or t : b gives goal, which is a or b by definition *)
  fun citeOrIntro goal a b left t =
    case goal of
      App (App (Const "In", z), u as App (App (Const "BinUnion", x), y)) =>
        if left then useSubset x u (apply (Const "thm_union_subset_left") [x, y]) z t
        else useSubset y u (apply (Const "thm_union_subset_right") [x, y]) z t
    | _ => asT goal (apply (Const (if left then "thm_a06" else "thm_a07")) [a, b, t])
  (* the first result among the attempts *)
  fun firstOf [] = NONE
    | firstOf (f :: fs) = (case f () of SOME p => SOME p | NONE => firstOf fs)
  (* p : z in a, where goal is z in V, or z in a with the two arguments of a exchanged *)
  fun citeInclusion goal (p, statement) =
    let
      fun exchanged operation lemma =
        case (statement, goal) of
          (App (App (Const "In", z), c as App (App (Const f, x), y)),
           App (App (Const "In", z'), d as App (App (Const f', y'), x'))) =>
            if f = operation andalso f' = operation andalso z = z' andalso x = x' andalso y = y'
            then SOME (useSubset c d (apply (Const lemma) [x, y]) z p) else NONE
        | _ => NONE
      fun inV () =
        case (statement, goal) of
          (App (App (Const "In", z), a), App (App (Const "In", z'), v as Const "V")) =>
            if z = z' then SOME (useSubset a v (apply (Const "thm_subset_v") [a]) z p) else NONE
        | _ => NONE
    in
      firstOf [fn () => exchanged "BinUnion" "thm_union_exchange", fn () => exchanged "BinInter" "thm_inter_exchange",
               fn () => exchanged "UPair" "thm_upair_exchange", inV]
    end

  fun withoutCasts (Let ("asT", _, t, Var "asT")) = withoutCasts t
    | withoutCasts t = t

  (* The proof with fewer steps: (fn (h : a) => b) q becomes b with q for h, unless a longer q would be
     repeated, and fn (h : a) => f h becomes f.
     [WHY] The search splits a hypothesis such as (a and b -> c) into functions of one hypothesis each,
     and their applications to proofs at hand would be written out in every proof. The type a stays as a
     cast of q, because a projection or an application needs its argument at the type as written. *)
  fun shortened (proof : Term) : Term =
    let
      fun isShort (Var _) = true
        | isShort (Const _) = true
        | isShort (Fst t) = isShort (withoutCasts t)
        | isShort (Snd t) = isShort (withoutCasts t)
        | isShort _ = false
      fun uses x t =
        let val n = ref 0
        in ignore (mapTerm (fn Var y => (if x = y then n := !n + 1 else (); NONE) | _ => NONE) t); !n end
      fun go t =
        mapTerm (fn App (f, q) => SOME (applied (go f) (go q))
                  | Lam (x, a, b) => SOME (abstracted x a (go b))
                  | _ => NONE) t
      and applied f q =
        case withoutCasts f of
          Lam (x, a, b) =>
            if isShort (withoutCasts q) orelse uses x b <= 1 then go (subst x (asT a q) b) else App (f, q)
        | _ => App (f, q)
      and abstracted x a b =
        case withoutCasts b of
          App (f, q) =>
            if withoutCasts q = Var x andalso not (List.exists (fn y => y = x) (freeVars f)) then f
            else Lam (x, a, b)
        | _ => Lam (x, a, b)
    in go proof end

  (* equal members: p proves forall z. z in x <-> z in y *)
  fun byExtensionality x y p = apply (Const "axm_extensionality") [x, y, p]

  (* [WHY] A small search for the routine steps: propositional logic, unfolding of definitions,
     quantifiers over classes instantiated with the classes at hand. It returns a proof term or
     raises Fail; `keep` lists the constants that are not unfolded. *)
  datatype StatementShape = IsFalse | IsTrue | IsAnd of Term * Term | IsOr of Term * Term
    | IsExists of string * Term * Term | IsForall of string * Term * Term | IsImpl of Term * Term | IsAtom

  (* equality up to the names of bound variables *)
  fun alphaEq a b = alphaEqEnv [] a b

  fun statementHead (App (App (Const "In", _), c)) = statementHead c
    | statementHead (App (f, _)) = statementHead f
    | statementHead (Const c) = c
    | statementHead _ = ""

  fun shapeOf (keep : string list) (t : Term) : StatementShape =
    let
      fun free x b = List.exists (fn y => y = x) (freeVars b)
      fun classify u =
        case u of
          Sigma (x, a, b) => if free x b then IsAtom else IsAnd (a, b)
        | Pi (c, TProp, Pi (_, Pi (_, a, Var c1), Pi (_, Pi (_, b, Var c2), Var c3))) =>
            if c = c1 andalso c = c2 andalso c = c3 then IsOr (a, b) else IsAtom
        | Pi (c, TProp, Pi (_, Pi (x, s, Pi (_, b, Var c1)), Var c2)) =>
            if c = c1 andalso c = c2 then IsExists (x, s, b) else IsAtom
        | Pi (x, TClass, b) => IsForall (x, TClass, b)
        | Pi (x, TProp, b) => IsForall (x, TProp, b)
        | Pi (x, a, b) => if free x b then IsAtom else IsImpl (a, b)
        | _ => IsAtom
    in
      case t of
        Const "False" => IsFalse
      | Const "True" => IsTrue
      | _ => if List.exists (fn k => k = statementHead t) keep then IsAtom
             else classify (unfoldStatement t)
    end

  fun search (keep : string list) (depth : int) (classes : Term list)
             (hyps : (Term * Term) list) (goal : Term) : Term option =
    let
      val counter = ref 0
      fun new base = (counter := !counter + 1; base ^ "_" ^ Int.toString (!counter))
      fun pick _ _ [] = NONE
        | pick seen f (h :: hs) = (case f h (List.rev seen @ hs) of SOME p => SOME p | NONE => pick (h :: seen) f hs)
      fun open' ty p = asT (unfoldStatement ty) p
      (* hs: hypotheses (proof, statement), all still usable *)
      fun go n cs hs g =
        if n < 0 then NONE else
        case List.find (fn (_, t) => alphaEq t g) hs of
          SOME (p, _) => SOME p
        | NONE =>
        case List.find (fn (_, t) => shapeOf keep t = IsFalse) hs of
          SOME (p, _) => SOME (if g = Const "False" then p else exFalso g p)
        | NONE =>
        case firstOf (List.map (fn h => fn () => citeInclusion g h) hs) of
          SOME p => SOME p
        | NONE =>
        case disjunctAtHand hs g of
          SOME p => SOME p
        | NONE =>
        case pick [] (splitHyp n cs g) hs of
          SOME r => r
        | NONE =>
        case shapeOf keep g of
          IsTrue => SOME (Const "thm_true")
        | IsAnd (a, b) =>
            (case (go n cs hs a, g) of
               (NONE, _) => NONE
             | (SOME p, App (App (Const "In", z), Const "V")) => SOME (apply (Const "thm_every_set_in_v") [z, p])
             | (SOME p, _) => Option.map (fn q => asT g (asT (And a b) (Pair (p, q)))) (go n cs hs b))
        | IsImpl (a, b) =>
            let val h = new "h"
            in Option.map (fn p => asT g (Lam (h, a, p))) (go n cs ((Var h, a) :: hs) b) end
        | IsForall (x, s, b) =>
            let val x' = new x
            in Option.map (fn p => asT g (Lam (x', s, p)))
                 (go n (if s = TClass then Var x' :: cs else cs) hs (eval [] (subst x (Var x') b)))
            end
        | shape => firstOf (goalSteps n cs hs g shape @ hypSteps n cs hs g)
      (* [WHY] A disjunction with a side at hand is proved before a hypothesis is split, or each case of
         the split would repeat its proof. *)
      and disjunctAtHand hs g =
        case shapeOf keep g of
          IsOr (a, b) =>
            firstOf (List.map (fn (side, left) => fn () =>
              Option.map (fn (p, _) => citeOrIntro g a b left p) (List.find (fn (_, t) => alphaEq t side) hs))
              [(a, true), (b, false)])
        | _ => NONE
      (* invertible steps on a hypothesis; SOME r ends the search with r *)
      and splitHyp n cs g (p, t) rest =
        case shapeOf keep t of
          IsAnd (a, b) =>
            let val q = open' t p in SOME (go n cs ((Fst q, eval [] a) :: (Snd q, eval [] b) :: rest) g) end
        | IsOr (a, b) =>
            let
              val h = new "h"
              val k = new "h"
            in
              case go n cs ((Var h, a) :: rest) g of
                NONE => SOME NONE
              | SOME l => (case go n cs ((Var k, b) :: rest) g of
                             NONE => SOME NONE
                           | SOME r => SOME (SOME (App (App (App (open' t p, g), Lam (h, a, l)), Lam (k, b, r)))))
            end
        | IsExists (x, s, b) =>
            let
              val x' = new x
              val h = new "h"
              val b' = eval [] (subst x (Var x') b)
            in
              SOME (Option.map (fn q => App (App (open' t p, g), Lam (x', s, Lam (h, b', q))))
                      (go n (if s = TClass then Var x' :: cs else cs) ((Var h, b') :: rest) g))
            end
        | IsImpl (a, b) =>
            (* modus ponens with a premise that is at hand *)
            (case List.find (fn (_, t') => alphaEq t' a) rest of
               SOME (q, _) => SOME (go n cs ((App (open' t p, q), eval [] b) :: rest) g)
             | NONE =>
                 (case shapeOf keep a of
                    IsOr (a1, a2) =>
                      let
                        val h = new "h"
                        fun through left a' = (Lam (h, a', App (open' t p, citeOrIntro a a1 a2 left (Var h))), Impl a' b)
                      in SOME (go n cs (through true a1 :: through false a2 :: rest) g) end
                  | IsAnd (a1, a2) =>
                      let
                        val h = new "h"
                        val k = new "h"
                      in SOME (go n cs ((Lam (h, a1, Lam (k, a2, App (open' t p, asT a (asT (And a1 a2) (Pair (Var h, Var k)))))),
                                         Impl a1 (Impl a2 b)) :: rest) g) end
                  | _ => NONE))
        | IsTrue => SOME (go n cs rest g)
        | _ => NONE
      and goalSteps n cs hs g shape =
        case shape of
          IsOr (a, b) =>
            [fn () => Option.map (fn p => citeOrIntro g a b true p) (go (n - 1) cs hs a),
             fn () => Option.map (fn p => citeOrIntro g a b false p) (go (n - 1) cs hs b)]
        | IsExists (x, s, b) =>
            if s = TClass then
              List.map (fn c => fn () =>
                Option.map (fn p => asT g (ExIntro (x, s, b) c p)) (go (n - 1) cs hs (eval [] (subst x c b)))) cs
            else []
        | _ => (case g of
                  App (Const "isSet", z) =>
                    [fn () => case List.find (fn (_, t) => case t of App (App (Const "In", z'), _) => z' = z | _ => false) hs of
                                SOME (p, App (App (Const "In", _), a)) => SOME (citeMemberIsSet z a p)
                              | _ => NONE]
                | _ => [])
      and hypSteps n cs hs g =
        [fn () => pick [] (fn (p, t) => fn rest =>
            case shapeOf keep t of
              IsImpl (a, b) =>
                (case go (n - 1) cs rest a of
                   SOME q => go (n - 1) cs ((App (open' t p, q), eval [] b) :: rest) g
                 | NONE => NONE)
            | IsForall (x, TClass, b) =>
                firstOf (List.map (fn c => fn () =>
                  let val b' = eval [] (subst x c b)
                  in if List.exists (fn (_, t') => alphaEq t' b') hs then NONE
                     else go (n - 1) cs (rest @ [(App (open' t p, c), b'), (p, t)]) g end) cs)
            | _ => NONE) hs,
         (* classical logic: refute the negation of the goal *)
         fn () => if g = Const "False" then NONE
                  else let val h = new "h"
                       in Option.map (fn p => byContradiction g h p)
                            (go (n - 1) cs ((Var h, Not g) :: hs) (Const "False")) end]
    in
      go depth classes hyps goal
    end

  fun proveWith keep depth classes hyps goal =
    case search keep depth classes hyps goal of
      SOME p => asT goal (shortened p)
    | NONE => raise Fail ("no proof found: " ^ termToString goal)
  val keepAtoms = ["isSet", "Id"]
  fun routine depth goal = proveWith keepAtoms depth [] [] goal
  (* forall xs. lhs = rhs for class operations, by extensionality and propositional logic *)
  fun classEquation depth xs lhs rhs =
    lamClasses xs (byExtensionality lhs rhs
      (proveWith keepAtoms depth (List.map Var xs) [] (Forall "z" TClass (Iff (In (Var "z") lhs) (In (Var "z") rhs)))))

  (* [WHY] #8213: a record number names one record; new records take consecutive numbers here. *)
  fun record id name statement proofProgram : TheoremRecord =
    {id = id, name = name, statement = statement, proofProgram = proofProgram}

end;
