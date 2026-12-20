(**
  program/mktd1/theories/mktd1_reader.ML
  PLAN 12 (#8480): the reader of .mktd1 files, the MKTD1 library as source text.
  Declarations, each ending with ";":
      theory MKTD1;
      use "file.mktd1";
      section "Title";   subsection "Title";
      abbrevFm NAME (x y) := FORMULA;      abbrevTerm NAME (x y) := CLASS;
      lemma NAME : FORMULA proof STEP; ... STEP; qed;
  A STEP is one of
      take x y;                 the block is closed by forall x, forall y (allI)
      assume h : FORMULA;       a hypothesis, discharged at the end of the block (impI)
      have h : FORMULA by J;    a fact, J must prove FORMULA
      have h : FORMULA proof STEP; ... qed;   a fact proved by a block of its own
      note h = J;               a fact, the formula that J proves
      obtain v1 ... vn where h : FORMULA by J;   opens an existential (no take/assume after)
      show FORMULA by J;        the last step (or show FORMULA proof ... qed)
  and a justification J is a word with its arguments: a fact or hypothesis h, a named theorem
  with its instance (NAME [t1, t2]), a definition (unfold DEF [t1, t2], elem DEF [t1, t2] [z]) or
  a procedure of the table in word (use J1 J2, andI J1 J2, orE J F G, rewrite [h1, h2] J,
  compr [{y | phi}] [t], eqSub1 J, eqSub2 J, if_true {phi} [A, B], top, ...). Formulas and classes are written in the
  ASCII notation of NOTATION.txt and read by mktd1/ansii_parser.ML; "forall x y. phi" is short
  for "forall x. forall y. phi". Comments: # to the end of the line. Invariants: mktd1_reader.ML.dev.md.

  [WHY] Not trusted: it reads text and calls the forward kit (mktd1/library/seq_kit_base.ML); every
  theorem it returns is built by the kernel (Thm), and its statement is compared with the stated one.
  [WHY] Loaded in the library chain (mktd1/library/foundations.ML) after mktd1/library/seq_kit.ML
  and mktd1/ansii_parser.ML, whose procedures it names; the later library files cite the lemmas it
  reads with Mktd1Reader.theorem.
**)

structure Mktd1Reader =
struct
  exception Mktd1Error of string
  fun fail (where_ : string) (m : string) = raise Mktd1Error (where_ ^ ": " ^ m)

  datatype Entry =
      Section of int * string
    | Lemma of { name : string, statement : Truth.Expression, theorem : Thm, file : string }

  (* ---- text ---- *)

  fun stripComments (text : string) : string =
    let
      fun go [] acc = String.implode (List.rev acc)
        | go (#"\"" :: cs) acc = str cs (#"\"" :: acc)
        | go (#"#" :: cs) acc = go (lineEnd cs) acc
        | go (c :: cs) acc = go cs (c :: acc)
      and str [] acc = go [] acc
        | str (#"\"" :: cs) acc = go cs (#"\"" :: acc)
        | str (c :: cs) acc = str cs (c :: acc)
      and lineEnd [] = []
        | lineEnd (cs as #"\n" :: _) = cs
        | lineEnd (_ :: cs) = lineEnd cs
    in go (String.explode text) [] end

  (* without spaces at the ends, and every run of spaces and line breaks as one space *)
  fun trim s = String.concatWith " " (String.tokens Char.isSpace s)

  (* the pieces between the ";" outside strings *)
  fun pieces (text : string) : string list =
    let
      fun go [] cur acc = List.rev (if trim (String.implode (List.rev cur)) = "" then acc else trim (String.implode (List.rev cur)) :: acc)
        | go (#";" :: cs) cur acc = go cs [] (trim (String.implode (List.rev cur)) :: acc)
        | go (#"\"" :: cs) cur acc = inStr cs (#"\"" :: cur) acc
        | go (c :: cs) cur acc = go cs (c :: cur) acc
      and inStr [] cur acc = go [] cur acc
        | inStr (#"\"" :: cs) cur acc = go cs (#"\"" :: cur) acc
        | inStr (c :: cs) cur acc = inStr cs (c :: cur) acc
    in go (String.explode text) [] [] end

  fun firstWord (s : string) : string * string =
    let val ss = Substring.dropl Char.isSpace (Substring.full s)
        val (w, rest) = Substring.splitl (fn c => not (Char.isSpace c)) ss
    in (Substring.string w, trim (Substring.string rest)) end

  fun quoted where_ s =
    let val n = String.size s
    in if n >= 2 andalso String.sub (s, 0) = #"\"" andalso String.sub (s, n - 1) = #"\""
       then String.substring (s, 1, n - 2) else fail where_ ("expected a text in quotes, got " ^ s) end

  (* "a : b" -> (a, b) at the first ":" *)
  fun splitColon where_ s =
    case CharVector.findi (fn (_, c) => c = #":") s of
        SOME (i, _) => (trim (String.substring (s, 0, i)), trim (String.extract (s, i + 1, NONE)))
      | NONE => fail where_ ("expected ':' in " ^ s)

  (* "a by b" -> (a, b) at the last " by " *)
  fun splitBy where_ s =
    let
      val n = String.size s
      fun find i = if i < 0 then NONE else if String.substring (s, i, 4) = " by " then SOME i else find (i - 1)
    in case (if n >= 4 then find (n - 4) else NONE) of
           SOME i => (trim (String.substring (s, 0, i)), trim (String.extract (s, i + 4, NONE)))
         | NONE => fail where_ ("expected 'by' in " ^ s)
    end

  fun isNameChar c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"

  (* ---- formulas: abbreviations, then "forall x y." ---- *)

  type Abbrev = { name : string, params : string list, body : string }

  (* the words of s with name(a1, ..., an) replaced by the body of an abbreviation *)
  fun expandAbbrevs (abbrevs : Abbrev list) (s : string) : string =
    let
      fun args cs depth cur acc =
        case cs of
            [] => NONE
          | #")" :: rest => if depth = 0 then SOME (List.rev (trim (String.implode (List.rev cur)) :: acc), rest)
                            else args rest (depth - 1) (#")" :: cur) acc
          | #"(" :: rest => args rest (depth + 1) (#"(" :: cur) acc
          | #"," :: rest => if depth = 0 then args rest depth [] (trim (String.implode (List.rev cur)) :: acc)
                            else args rest depth (#"," :: cur) acc
          | c :: rest => args rest depth (c :: cur) acc
      fun subst (env : (string * string) list) (body : string) =
        let
          fun go [] acc = String.concat (List.rev acc)
            | go (cs as c :: _) acc =
                if isNameChar c then
                  let val (w, rest) = (List.take (cs, len cs), List.drop (cs, len cs))
                      val word = String.implode w
                  in go rest ((case List.find (fn (p, _) => p = word) env of SOME (_, a) => "(" ^ a ^ ")" | NONE => word) :: acc) end
                else go (tl cs) (String.str c :: acc)
          and len cs = let fun n (c :: r) k = if isNameChar c then n r (k + 1) else k | n [] k = k in n cs 0 end
        in go (String.explode body) [] end
      fun go [] acc = String.concat (List.rev acc)
        | go (cs as c :: _) acc =
            if isNameChar c then
              let
                fun wordLen (d :: r) k = if isNameChar d then wordLen r (k + 1) else k | wordLen [] k = k
                val k = wordLen cs 0
                val word = String.implode (List.take (cs, k))
                val rest = List.drop (cs, k)
              in
                case (List.find (fn (a : Abbrev) => #name a = word) abbrevs, rest) of
                    (SOME a, #"(" :: more) =>
                      (case args more 0 [] [] of
                           SOME (actuals, after) =>
                             if length actuals = length (#params a)
                             then go after ("(" ^ expandAbbrevs abbrevs (subst (ListPair.zip (#params a, actuals)) (#body a)) ^ ")" :: acc)
                             else raise Mktd1Error (word ^ " takes " ^ Int.toString (length (#params a)) ^ " arguments")
                         | NONE => raise Mktd1Error ("unclosed arguments of " ^ word))
                  | (SOME a, _) =>
                      if null (#params a) then go rest ("(" ^ expandAbbrevs abbrevs (#body a) ^ ")" :: acc)
                      else go rest (word :: acc)
                  | _ => go rest (word :: acc)
              end
            else go (tl cs) (String.str c :: acc)
    in go (String.explode s) [] end

  (* "forall x y. " -> "forall x. forall y. ", likewise exists *)
  fun expandBinders (s : string) : string =
    let
      val ws = String.tokens Char.isSpace s
      fun quant w = w = "forall" orelse w = "exists"
      fun go [] acc = String.concatWith " " (List.rev acc)
        | go (q :: rest) acc =
            if quant q then
              let
                fun vars (w :: r) vs =
                      if String.isSuffix "." w then SOME (List.rev (String.substring (w, 0, String.size w - 1) :: vs), r)
                      else if List.all isNameChar (String.explode w) then vars r (w :: vs) else NONE
                  | vars [] _ = NONE
              in case vars rest [] of
                     SOME (vs, r) => go r (List.rev (List.map (fn v => q ^ " " ^ v ^ ".") vs) @ acc)
                   | NONE => go rest (q :: acc)
              end
            else go rest (q :: acc)
    in go ws [] end

  fun formula (abbrevs : Abbrev list) where_ (s : string) : Truth.Expression =
    AnsiiParser.parseTruthExpression (expandBinders (expandAbbrevs abbrevs s))
    handle AnsiiParser.AnsiiParseError m => fail where_ ("cannot read the formula " ^ s ^ ": " ^ m)
         | Mktd1Error m => fail where_ m
  fun class (abbrevs : Abbrev list) where_ (s : string) : Class.Expression =
    AnsiiParser.parseClassExpression (expandBinders (expandAbbrevs abbrevs s))
    handle AnsiiParser.AnsiiParseError m => fail where_ ("cannot read the class " ^ s ^ ": " ^ m)
         | Mktd1Error m => fail where_ m

  fun sameFormula (a : Truth.Expression, b : Truth.Expression) = a = b orelse AnsiiParser.alphaEqTruth (a, b)

  (* ---- justifications ---- *)

  datatype Arg = AProof of Thm | AClasses of Class.Expression list | AFormula of Truth.Expression

  (* the arguments of a word: (J), [t1, ..., tn], {phi} or a name *)
  fun argTexts where_ (s : string) : string list =
    let
      fun close opener closer cs depth cur =
        case cs of
            [] => fail where_ ("unclosed " ^ String.str opener ^ " in " ^ s)
          | c :: rest =>
              if c = closer andalso depth = 0 then (String.implode (List.rev (c :: cur)), rest)
              else if c = closer then close opener closer rest (depth - 1) (c :: cur)
              else if c = opener then close opener closer rest (depth + 1) (c :: cur)
              else close opener closer rest depth (c :: cur)
      fun go [] acc = List.rev acc
        | go (c :: cs) acc =
            if Char.isSpace c then go cs acc
            else if c = #"(" then let val (t, r) = close #"(" #")" cs 0 [c] in go r (t :: acc) end
            else if c = #"[" then let val (t, r) = close #"[" #"]" cs 0 [c] in go r (t :: acc) end
            else if c = #"{" then let val (t, r) = close #"{" #"}" cs 0 [c] in go r (t :: acc) end
            else let val (w, r) = (List.take (c :: cs, wl (c :: cs) 0), List.drop (c :: cs, wl (c :: cs) 0))
                 in if null w then fail where_ ("unexpected " ^ String.str c ^ " in " ^ s) else go r (String.implode w :: acc) end
      and wl (d :: r) k = if isNameChar d then wl r (k + 1) else k | wl [] k = k
    in go (String.explode s) [] end

  fun inner s = String.substring (s, 1, String.size s - 2)
  (* the items of [a, b, c], split at the commas outside brackets *)
  fun items (s : string) : string list =
    let
      fun go [] _ cur acc = List.rev (trim (String.implode (List.rev cur)) :: acc)
        | go (c :: cs) d cur acc =
            if c = #"," andalso d = 0 then go cs d [] (trim (String.implode (List.rev cur)) :: acc)
            else go cs (if c = #"(" orelse c = #"{" orelse c = #"[" then d + 1
                        else if c = #")" orelse c = #"}" orelse c = #"]" then d - 1 else d) (c :: cur) acc
    in List.filter (fn t => t <> "") (go (String.explode (inner s)) 0 [] []) end

  (* the context of a step: facts by name, the hypotheses gl (latest first) and the formula to show *)
  type Env = { facts : (string * Thm) list, gl : Truth.Expression list, goal : Truth.Expression, abbrevs : Abbrev list }

  val lift = SeqKitBase.lift
  val concl = SeqKitBase.concl

  (* [WHY] Library theorems that are SML values, not named in the kernel: cited by their proof
     until the .mktd1 file of universe_definitions.ML names them. *)
  fun valueTheorems () : (string * Thm) list =
    all_universe_v_kappa_theorems @ [("thm_eq_refl", thm_eq_refl), ("thm_eq_sym", thm_eq_sym), ("thm_eq_trans", thm_eq_trans)]

  (* kernel axioms with class-variable parameters, at fresh variables *)
  fun axiom (w : string) : Thm option =
    let open GlobVar
        val f = DefGen.fresh_lvar
    in case w of
           "PairSetAx" => SOME (EqSubst.freshen (PairSetAx (f ()) (f ())))
         | "HeredityAx" => SOME (EqSubst.freshen (HeredityAx (f ()) (f ())))
         | _ => NONE
    end

  fun defCert where_ (n : string) =
    if KernelDefinitions.is_registered n then KernelDefinitions.lookup_cert n else fail where_ ("no definition " ^ n)

  (* from f : A --> C, the proof of C under A :: gl *)
  fun under (gl : Truth.Expression list) (f : Thm) : Thm =
    let val (a, _) = SeqKitBase.dest_impl (concl f)
    in SeqKitBase.use f (SeqKitBase.hyp (a :: gl) a) end

  fun proof where_ (env : Env) (s : string) : Thm =
    case argTexts where_ s of
        [] => fail where_ "an empty justification"
      | [single] =>
          if String.isPrefix "(" single then proof where_ env (inner single)
          else word where_ env single []
      (* rewrite [h1, ..., hn] J: J with the sides of the equations hi exchanged, giving the goal *)
      | ["rewrite", hs, j] =>
          if String.isPrefix "[" hs then
            let
              val eqs = List.map (fn h => lift (#gl env) (proof where_ env h)) (items hs)
              val th = lift (#gl env) (proof where_ env j)
            in SeqKitBase.bwd (EqSubst.eq_subst_fm eqs (#goal env) (concl th)) th end
          else fail where_ "rewrite [facts] J"
      (* unfold DEF [t1, ..., tn] and elem DEF [t1, ..., tn] [z]: a definition is a name, not a proof *)
      | ["unfold", d, ts] => lift (#gl env) (SeqKitBase.unf (defCert where_ d) (List.map (class (#abbrevs env) where_) (items ts)))
      | ["elem", d, ts, z] =>
          (case List.map (class (#abbrevs env) where_) (items z) of
               [zz] => lift (#gl env) (SeqKitBase.elem (defCert where_ d) (List.map (class (#abbrevs env) where_) (items ts)) zz)
             | _ => fail where_ "elem DEF [t1, ..., tn] [z]")
      | w :: args => word where_ env w (List.map (argument where_ env) args)
  and argument where_ (env : Env) (a : string) : Arg =
    if String.isPrefix "[" a then AClasses (List.map (class (#abbrevs env) where_) (items a))
    else if String.isPrefix "{" a then AFormula (formula (#abbrevs env) where_ (inner a))
    else if String.isPrefix "(" a then AProof (proof where_ env (inner a))
    else AProof (word where_ env a [])
  and word where_ (env : Env) (w : string) (args : Arg list) : Thm =
    let
      open SeqKit
      val gl = #gl env
      fun p (AProof th) = lift gl th | p _ = fail where_ (w ^ ": expected a proof argument")
      fun cs (AClasses ts) = ts | cs _ = fail where_ (w ^ ": expected [classes]")
      fun f (AFormula phi) = phi | f _ = fail where_ (w ^ ": expected {formula}")
      fun instance (_, th) [] = th
        | instance (fresh, th) [ts] = SeqKitBase.allE (if fresh then EqSubst.freshen th else th) (cs ts)
        | instance _ _ = fail where_ (w ^ ": a theorem takes one instance [t1, ..., tn]")
      (* a fact is instantiated as it is; a theorem of the library first gets fresh bound variables *)
      fun named () =
        case List.find (fn (n, _) => n = w) (#facts env) of
            SOME (_, th) => SOME (false, th)
          | NONE => Option.map (fn th => (true, th)) (

            if List.exists (fn n => n = w) (Thm.named_theorems ()) then SOME (Thm.check (Prf_id (PThm_prf w)))
            else case List.find (fn (n, _) => n = w) (valueTheorems ()) of
                     SOME (_, th) => SOME th
                   | NONE => axiom w)
    in
      case (w, args) of
          ("top", []) => A13 (cx gl)
        | ("not_bot", []) => negI (hyp [Bot] Bot)
        | ("use", [a, b]) => use (p a) (p b)
        | ("fwd", [a, b]) => fwd (p a) (p b)
        | ("bwd", [a, b]) => bwd (p a) (p b)
        | ("andI", [a, b]) => andI (p a) (p b)
        | ("andE1", [a]) => andE1 (p a)
        | ("andE2", [a]) => andE2 (p a)
        | ("orI1", [b, a]) => orI1 (f b) (p a)
        | ("orI2", [b, a]) => orI2 (f b) (p a)
        (* orE o f g: o proves A \/ B, f proves A --> C and g proves B --> C *)
        | ("orE", [d, a, b]) => orE (p d) (under gl (p a)) (under gl (p b))
        (* cases f g: f proves A --> C and g proves ~A --> C *)
        | ("cases", [a, b]) =>
            let val (x, _) = dest_impl (concl (p a))
            in cases gl x (under gl (p a)) (under gl (p b)) end
        (* classical f: f proves ~C --> C *)
        | ("classical", [a]) =>
            let val (_, c) = dest_impl (concl (p a))
            in cases gl c (hyp (c :: gl) c) (under gl (p a)) end
        | ("inst", [a, ts]) => allE (p a) (cs ts)
        | ("id", [a]) => impI (hyp (f a :: gl) (f a))
        (* negI f: f proves A --> Bot *)
        | ("negI", [a]) => negI (under gl (p a))
        | ("negE", [a, b]) => negE (p a) (p b)
        | ("botE", [a, c]) => botE (p a) (f c)
        | ("eqSym", [a]) => eqSym (p a)
        | ("eqTrans", [a, b]) => eqTrans (p a) (p b)
        | ("refl", [t]) => (case cs t of [x] => eqRefl gl x | _ => fail where_ "refl [t]")
        | ("in_set", [a]) => in_set (p a)
        | ("iff", [a, b]) => DefGen.iff_intro (p a) (p b)
        | ("subE", [a, b]) => subE (p a) (p b)
        (* eqSub1 e, eqSub2 e: from e : X = Y, X c= Y and Y c= X *)
        | ("eqSub1", [a]) => eq_sub1 (p a)
        | ("eqSub2", [a]) => eq_sub2 (p a)
        (* compr [{y | phi}] [t]: t in {y | phi} <--> (t set /\ phi[t/y]) *)
        | ("compr", [k, t]) =>
            (case (cs k, cs t) of
                 ([kk], [tt]) => lift gl (kappa_iff kk tt)
               | _ => fail where_ "compr [{y | phi}] [t]")
        (* subI f: f proves forall v. v in X --> v in Y *)
        | ("subI", [a]) =>
            (case DefGen.strip_fora (concl (p a)) of
                 ([v], body) =>
                   let val (vx, y) = dest_impl body
                       val (_, x) = dest_in vx val (_, yy) = dest_in y
                   in bwd (sub_iff x yy v) (p a) end
               | _ => fail where_ "subI: expected forall v. v in X --> v in Y")
        | ("exI", [fm, t, a]) => (case cs t of [x] => exI (f fm) x (p a) | _ => fail where_ "exI {phi} [t] J")
        | ("if_true", [phi, ab]) => (case cs ab of [a, b] => lift gl (CondFromCompr.if_true (f phi) a b) | _ => fail where_ "if_true {phi} [A, B]")
        | ("if_false", [phi, ab]) => (case cs ab of [a, b] => lift gl (CondFromCompr.if_false (f phi) a b) | _ => fail where_ "if_false {phi} [A, B]")
        | _ =>
          (case named () of
               SOME th => lift gl (instance th args)
             | NONE => fail where_ ("unknown justification " ^ w ^ " with " ^ Int.toString (length args) ^ " argument(s)"))
    end

  (* ---- blocks: the proof of a lemma, and of a have or show with its own proof ... qed ---- *)

  (* "head proof first" -> (head, first) *)
  fun splitProof (s : string) : (string * string) option =
    case CharVector.findi (fn (i, _) => i + 7 <= String.size s andalso String.substring (s, i, 7) = " proof ") s of
        SOME (i, _) => SOME (trim (String.substring (s, 0, i)), trim (String.extract (s, i + 7, NONE)))
      | NONE => if String.isSuffix " proof" s then SOME (trim (String.substring (s, 0, String.size s - 6)), "") else NONE

  (* the steps of a block, from its first piece to its qed, run in the context gl0 with the facts
     facts0; returns the proof of head under gl0 and the pieces after qed *)
  fun block (file : string) where_ (abbrevs : Abbrev list) (gl0 : Truth.Expression list)
            (facts0 : (string * Thm) list) (head : Truth.Expression) (pieces0 : string list) : Thm * string list =
    let
      fun env gl facts goal = { facts = facts, gl = gl, goal = goal, abbrevs = abbrevs }
      fun checked what fm th =
        if sameFormula (concl th, fm) then th else fail where_ (what ^ ": the justification proves another formula")
      (* a have or show: by J, or a block of its own *)
      fun claim gl facts what text rest =
        case splitProof text of
            SOME (phi, first) =>
              let val fm = formula abbrevs where_ phi
                  val (th, after) = block file (where_ ^ ", " ^ what) abbrevs gl facts fm
                                          (if first = "" then rest else first :: rest)
              in (fm, th, after) end
          | NONE =>
              let val (phi, j) = splitBy where_ text
                  val fm = formula abbrevs where_ phi
              in (fm, checked what fm (lift gl (proof where_ (env gl facts fm) j)), rest) end
      fun go [] _ _ _ _ = fail where_ "no qed"
        | go (s :: rest) vars gl facts result =
            let val (w, more) = firstWord s
            in case (w, result) of
                   ("qed", SOME th) => (vars, gl, th, rest)
                 | ("qed", NONE) => fail where_ "no show step"
                 | (_, SOME _) => fail where_ ("a step after show: " ^ s)
                 | ("take", _) => go rest (vars @ String.tokens Char.isSpace more) gl facts NONE
                 | ("assume", _) =>
                     let val (h, phi) = splitColon where_ more
                         val fm = formula abbrevs where_ phi
                         val gl' = fm :: gl
                     in go rest vars gl' ((h, SeqKitBase.hyp gl' fm) :: List.map (fn (n, th) => (n, lift gl' th)) facts) NONE end
                 | ("have", _) =>
                     let val (h, text) = splitColon where_ more
                         val (_, th, after) = claim gl facts ("have " ^ h) text rest
                     in go after vars gl ((h, th) :: facts) NONE end
                 (* note h = J: a fact whose formula is the one J proves *)
                 | ("note", _) =>
                     (case CharVector.findi (fn (_, c) => c = #"=") more of
                          SOME (i, _) =>
                            let val h = trim (String.substring (more, 0, i))
                                val j = trim (String.extract (more, i + 1, NONE))
                            in go rest vars gl ((h, lift gl (proof where_ (env gl facts Bot) j)) :: facts) NONE end
                        | NONE => fail where_ ("note h = J, got " ^ s))
                 (* obtain v1 ... vn where h : FORMULA by J: J proves exists v1 ... vn. psi, and the
                    rest of the block runs with the hypothesis psi at the new variables v1 ... vn *)
                 | ("obtain", _) => obtain rest vars gl facts more
                 | ("show", _) =>
                     let val (_, th, after) = claim gl facts "show" more rest
                     in go after vars gl facts (SOME th) end
                 | _ => fail where_ ("unknown step " ^ w)
            end
      (* [WHY] exE_as discharges the witness hypothesis of the rest of the block, so no take or
         assume may follow: the hypotheses after the rest are those before obtain *)
      and obtain rest vars gl facts more =
        let
          val (head, text) = case CharVector.findi (fn (i, _) => i + 7 <= String.size more andalso String.substring (more, i, 7) = " where ") more of
                                 SOME (i, _) => (String.substring (more, 0, i), String.extract (more, i + 7, NONE))
                               | NONE => fail where_ ("obtain v where h : FORMULA by J, got obtain " ^ more)
          val ws = String.tokens Char.isSpace head
          val _ = if null ws then fail where_ ("obtain needs at least one variable: obtain " ^ more) else ()
          val (h, claimText) = splitColon where_ text
          val (phi, j) = splitBy where_ claimText
          val stated = formula abbrevs where_ phi
          val ex = lift gl (proof where_ (env gl facts Bot) j)
          val after = ref ([] : string list)
          (* opens the variables one by one; the last witness is the hypothesis h *)
          fun open_ [] gl' th =
                if sameFormula (concl th, stated) then
                  let val (vars', gl'', result, rest') =
                        go rest vars gl' ((h, th) :: List.map (fn (n, t) => (n, lift gl' t)) facts) NONE
                  in if vars' = vars andalso gl'' = gl' then (after := rest'; result)
                     else fail where_ "take or assume after obtain"
                  end
                else fail where_ ("obtain " ^ h ^ ": the justification proves another formula")
            | open_ (w :: ws') gl' th =
                SeqKitBase.exE_as (zero_name w) th (fn witness =>
                  let val gl'' = witness :: gl' in open_ ws' gl'' (SeqKitBase.hyp gl'' witness) end)
          val th = open_ ws gl ex
                   handle Mktd1Error m => raise Mktd1Error m
                        | e => fail where_ ("obtain " ^ h ^ ": " ^ exnMessage e)
        in (vars, gl, th, !after) end
      val (vars, gl, body, after) = go pieces0 [] gl0 facts0 NONE
      val own = length gl - length gl0
      val discharged = List.foldl (fn (_, th) => SeqKitBase.impI th) body (List.take (gl, own))
      val closed = List.foldr (fn (v, th) => SeqKitBase.allI (zero_name v) th) discharged vars
    in
      if sameFormula (concl closed, head) then (closed, after)
      else fail where_ "the steps prove another statement"
    end

  (* the lemmas read so far, each as DefGen.verify returned it: its citation by name *)
  val read : (string * Thm) list ref = ref []

  (* a lemma is checked, then named in the kernel (DefGen.verify), so later proofs cite it *)
  fun lemma (file : string) (abbrevs : Abbrev list) (name : string) (head : string) (pieces : string list) : Entry * string list =
    let
      val where_ = file ^ ": " ^ name
      val statement = formula abbrevs where_ head
      val (closed, after) = block file where_ abbrevs [] [] statement pieces
      val _ = if null (SeqKitBase.gl_of closed) then () else fail where_ "hypotheses left open"
      val _ = read := (name, DefGen.verify name closed) :: !read
    in (Lemma { name = name, statement = statement, theorem = closed, file = file }, after) end

  (* the theorem a .mktd1 file proved, as the library cites it (by name, PThm_prf) *)
  fun theorem (name : string) : Thm =
    case List.find (fn (n, _) => n = name) (!read) of
        SOME (_, th) => th
      | NONE => raise Mktd1Error ("no .mktd1 file has proved " ^ name)
  (* ---- files ---- *)

  fun readFile (path : string) : string =
    let val is = TextIO.openIn path in TextIO.inputAll is before TextIO.closeIn is end
    handle IO.Io _ => raise Mktd1Error ("cannot read " ^ path)

  fun dirOf (path : string) : string =
    case List.rev (String.fields (fn c => c = #"/") path) of
        _ :: rest => String.concatWith "/" (List.rev ("" :: rest))
      | [] => ""

  (* the entries of a file and of the files it uses, in order; a used file is read once *)
  fun readEntries (path : string) : Entry list =
    let
      val seen = ref ([] : string list)
      val abbrevs = ref ([] : Abbrev list)
      fun file (p : string) : Entry list =
        if List.exists (fn q => q = p) (!seen) then []
        else
          let
            val _ = seen := p :: !seen
            fun go [] = []
              | go (d :: ds) =
                  (case firstWord d of
                       ("theory", "MKTD1") => go ds
                     | ("theory", other) => fail p ("a .mktd1 file is of theory MKTD1, not " ^ other)
                     | ("use", q) => file (dirOf p ^ quoted p q) @ go ds
                     | ("section", q) => Section (1, quoted p q) :: go ds
                     | ("subsection", q) => Section (2, quoted p q) :: go ds
                     | (kw, rest) =>
                         if kw = "abbrevFm" orelse kw = "abbrevTerm" then
                           (abbrev p rest; go ds)
                         else if kw = "lemma" then
                           let
                             val (name, more) = splitColon p rest
                             val (head, first) = case splitProof more of
                                                     SOME hf => hf
                                                   | NONE => fail p (name ^ ": expected 'proof'")
                             val (entry, after) = lemma p (!abbrevs) name head (if first = "" then ds else first :: ds)
                           in entry :: go after end
                         else fail p ("unknown declaration " ^ kw))
          in
            case pieces (stripComments (readFile p)) of
                first :: rest => (case firstWord first of
                                      ("theory", _) => go (first :: rest)
                                    | _ => fail p "a .mktd1 file begins with 'theory MKTD1;'")
              | [] => fail p "an empty file"
          end
      (* abbrevFm NAME (x y) := BODY *)
      and abbrev p rest =
        let
          val (name, more) = firstWord rest
          val (params, body) =
            if String.isPrefix "(" more then
              case CharVector.findi (fn (_, c) => c = #")") more of
                  SOME (i, _) => (String.tokens Char.isSpace (String.substring (more, 1, i - 1)), trim (String.extract (more, i + 1, NONE)))
                | NONE => fail p (name ^ ": unclosed parameters")
            else ([], more)
          val body = if String.isPrefix ":=" body then trim (String.extract (body, 2, NONE)) else fail p (name ^ ": expected :=")
        in abbrevs := { name = name, params = params, body = body } :: !abbrevs end
    in file path end

  (* a file of the library chain (mktd1/library/foundations.ML), read like
     CheckSelection.useIfNeeded loads an SML file: skipped after the file named by OBELISK_CHECK_UPTO *)
  (* [WHY] the files read by useIfNeeded, in the order of the library chain: the MKTD1 site
     generator writes them as one file, MKTD1.mktd1, the "mktd1" download of the outline (#8483) *)
  val chain : string list ref = ref []
  fun useIfNeeded (path : string) : unit =
    if !CheckSelection.passedUpto then print ("[check-selection] skipped " ^ path ^ "\n")
    else (ignore (readEntries path); chain := !chain @ [path];
          case CheckSelection.upto of SOME f => if f = path then CheckSelection.passedUpto := true else () | NONE => ())
end;
val _ = CheckSelection.theoryReader := Mktd1Reader.useIfNeeded;
