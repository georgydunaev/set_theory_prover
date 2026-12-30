(**
  program/mktd1/library/def_generators.ML

  Derived-proof generators over PedestalDefinitions.def_cert.

  [WHY] Every conservative definition registered in mktd1/pedestal/06_definitions.ML has a
  uniform certificate, so its unfolding equivalence and (for comprehension-shaped class
  operators F(X) = { w : Class | phi(w, X) }) its membership characterisation
  (z in F(X)) <-> ((z set) /\ phi(z, X)) follow one deterministic derivation.
  Before this module every such lemma was assembled by hand (e.g. thm_in_power_iff in
  power_and_union_members.ML), together with five local copies of
  close_forall_direct and three of iff_intro_ctx.

  Trust: this file adds NO rules and NO axioms.  Every function only composes existing
  ThmWithPrf rules (PedestalDef / PPedestalDef_prf, LeftInSound, ComprIff, ForaR, MP, Weak,
  InCtx, Ident, ImplR, AndR) and the shared helpers of mktd1/main/09_entries.ML
  (inst, iff_elim_right_I, iff_elim_left_I, impl_to_infer).  Results are
  re-verified by Thm.checkPipeline and Thm.slow_check in mktd1/library/def_generators_apply.ML.

  Congruence (A = B |- F(A) = F(B)) is in mktd1/library/eq_subst.ML.
**)

structure DefGen =
struct
  local
    open GlobVar
    open ThmWithPrf
  in
    exception DefGenError of string

    fun lo_class (c: Class.Expression) : Large.Obj.Expression = EInject (HLO (VClass c))

    fun concl (th: Thm) : Truth.Expression =
      case Thm.Stmt_Expression th of
          EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
        | _ => raise DefGenError "concl: unexpected statement shape"

    fun ctx1 (f: Truth.Expression) : Ctx.Expression = Ctx_EQuote (XCtx_of_formulas [f])

    (* Leading universally quantified variables of a formula. *)
    fun strip_fora (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), b)))))) =
          let val (xs, core) = strip_fora b in (x :: xs, core) end
      | strip_fora f = ([], f)

    (* Fresh-variable supply.  [WHY] Only used as a fallback when the certificate's own
       canonical variables would be captured; the pedestal's substitution returns NONE on
       capture, so a wrong choice can only fail, never produce an unsound theorem. *)
    val fresh_counter = ref 0
    fun fresh_var () : Variable =
      (fresh_counter := !fresh_counter + 1; zero_name ("dg" ^ Int.toString (!fresh_counter)))
    fun fresh_lvar () : Variable = (fresh_var ())

    (* |- forall x. phi   from   |- phi   (context must not mention x) *)
    fun close_forall_direct (v: Variable) (th_body: Thm) : Thm =
      ForaR (Fm_EQuote (concl th_body)) v v TClass th_body

    (* The names that a proof written with the pedestal rules themselves opens; proofs in natural deduction use SeqKit. *)
    structure SequentSteps =
    struct
      val (lo_class, ctx1, close_forall_direct) = (lo_class, ctx1, close_forall_direct)
      (* [phi] |- psi   ==>   |- forall v. phi --> psi *)
      fun close_forall (v: Variable) (th_in_ctx: Thm) : Thm = close_forall_direct v (ImplR th_in_ctx)
      (* the inference  G |- A  ==>  G |- B  of a theorem  G |- A <-> B *)
      fun def_to_elim (th_iff: Thm) : Thm -> Thm = impl_to_infer (iff_elim_right_I th_iff)
    end

    fun close_foralls (vs: Variable list) (th: Thm) : Thm =
      List.foldr (fn (v, acc) => close_forall_direct v acc) th vs

    (* A[t1..tn/x1..xn] from forall x1..xn. A.  [WHY] The pedestal's substitution fails if a variable
       of a term would be captured; only then the quantified variables are first renamed to fresh
       ones, because the renaming costs five or more steps for each variable. *)
    fun inst_all (th: Thm) (ts : Class.Expression list) : Thm =
      let
        fun direct th = List.foldl (fn (t, th) => inst (lo_class t) th) th ts
        fun renamed () =
          let val fs = List.map (fn _ => fresh_var ()) (#1 (strip_fora (concl th)))
          in close_foralls fs (List.foldl (fn (v, th) => inst (lo_class (EVar v)) th) th fs) end
      in direct th handle Thread.Thread.Interrupt => raise Thread.Thread.Interrupt | _ => direct (renamed ()) end

    (* G |- P --> Q,  G |- Q --> R   ==>   G |- P --> R *)
    fun impl_trans (th_pq: Thm) (th_qr: Thm) : Thm =
      case concl th_pq of
          EInject (HP (TpImpl (p, _))) =>
            let
              val g = ctx_of th_pq
              val h_p = InCtx g (Ident Fau p)
              val h_q = MP h_p (Weak (ctx1 p) th_pq)
              val h_r = MP h_q (Weak (ctx1 p) th_qr)
            in
              ImplR h_r
            end
        | _ => raise DefGenError "impl_trans: expected an implication"

    (* G |- A --> B,  G |- B --> A   ==>   G |- A <-> B *)
    fun iff_intro (th_ab: Thm) (th_ba: Thm) : Thm =
      case concl th_ab of
          EInject (HP (TpImpl (a, b))) =>
            Thm.alias "iff_intro" (fn [ab, ba] => MP ba (MP ab (Weak (ctx_of ab) (IffIntro a b)))
                                    | _ => raise DefGenError "iff_intro: two premises") [th_ab, th_ba]
        | _ => raise DefGenError "iff_intro: expected an implication"

    (* G |- A <-> B,  G |- B <-> C   ==>   G |- A <-> C *)
    fun iff_trans (th_ab: Thm) (th_bc: Thm) : Thm =
      iff_intro
        (impl_trans (iff_elim_right_I th_ab) (iff_elim_right_I th_bc))
        (impl_trans (iff_elim_left_I th_bc) (iff_elim_left_I th_ab))

    (* Number of leading quantifiers of the definitional formula (params, plus the
       element variable for membership-style definitions). *)
    fun unfold_arity (cert: PedestalDefinitions.def_cert) : int =
      List.length (#1 (strip_fora (PedestalDefinitions.def_formula cert)))

    (* |- lhs(args) <-> rhs(args)   (predicates, membership definitions)
       |- lhs(args) =  rhs(args)    (class operators)                          *)
    (* [WHY] A definiens may use an abbreviation (Succ(a) for a u {a}).
       EqSubst.expand_on_unfold sets this hook so that unfold returns the closed theorem with
       the abbreviation expanded, proved from the definition by equality substitution; the
       proofs written against the expanded body stay unchanged. NONE: the definition itself. *)
    val unfold_hook : (PedestalDefinitions.def_cert -> Class.Expression list -> Thm option) ref =
      ref (fn _ => fn _ => NONE)

    fun unfold (cert: PedestalDefinitions.def_cert) (args: Class.Expression list) : Thm =
      let
        val name = PedestalDefinitions.def_name cert
        val _ =
          if List.length args <> unfold_arity cert then
            raise DefGenError ("unfold " ^ name ^ ": wrong number of arguments")
          else ()
      in
        case !unfold_hook cert args of
            SOME th => th
          | NONE =>
              let
                val canon = PedestalDefinitions.def_vars cert
                fun attempt vars = inst_all (Thm.PedestalDef cert vars) args
              in
                attempt canon
                handle _ => attempt (List.map (fn _ => fresh_lvar ()) canon)
              end
      end

    (* s = t --> forall z. (z in s <-> z in t), and s = t --> forall w. (s in w <-> t in w), as citations of the
       two theorems. [WHY] inst_all renames only the leading quantified variables: if s or t has the inner
       variable free, the statement at fresh variables is instantiated instead. *)
    fun sound_at closed general ts = inst_all closed ts
      handle Thread.Thread.Interrupt => raise Thread.Thread.Interrupt
           | _ => inst_all (general (fresh_lvar ()) (fresh_lvar ()) (fresh_lvar ())) ts
    fun left_in_sound_at (s: Class.Expression, t) : Thm = sound_at LeftInSound_closed LeftInSound [s, t]
    fun right_in_sound_at (s: Class.Expression, t) : Thm = sound_at RightInSound_closed RightInSound [s, t]

    (* For F with definiens { w : Class | phi(w, X) }:
         |- (z in F(args)) <-> ((z set) /\ phi(z, args))                       *)
    fun elem_iff (cert: PedestalDefinitions.def_cert) (args: Class.Expression list) (z: Class.Expression) : Thm =
      let
        val name = PedestalDefinitions.def_name cert
        val th_eq = unfold cert args
        val (lhs, rhs, bphi) =
          case eqParts (concl th_eq) of
              SOME (l, r as EInject (HC (CpKappa fb))) => (l, r, fb)
            | _ => raise DefGenError ("elem_iff " ^ name ^ ": definiens is not a class comprehension")
        val Fm_TyBound_id (TyBound_id (TyVariable_id (w, _), _)) = bphi
        (* z in F(args) <-> z in K *)
        val th_in_eq = inst (lo_class z) (MP th_eq (left_in_sound_at (lhs, rhs)))
        (* z in K <-> ((z set) /\ phi(z)) *)
        val th_compr = inst (lo_class z) (close_forall_direct w (ComprIff bphi))
      in
        iff_trans th_in_eq th_compr
      end

    (* Closed form:  |- forall X1..Xn. forall w. (w in F(X)) <-> ((w set) /\ phi(w, X)),
       using the certificate's own parameter names and the comprehension binder w. *)
    fun elem_iff_thm (cert: PedestalDefinitions.def_cert) : Thm =
      let
        val n = unfold_arity cert
        val params = List.map (fn v => v) (List.take (PedestalDefinitions.def_vars cert, n))
        val th_eq = unfold cert (List.map EVar params)
        val w =
          case eqParts (concl th_eq) of
              SOME (_, EInject (HC (CpKappa (Fm_TyBound_id (TyBound_id (TyVariable_id (w, _), _)))))) => w
            | _ => raise DefGenError ("elem_iff_thm " ^ PedestalDefinitions.def_name cert ^ ": not a comprehension")
      in
        close_foralls (params @ [w]) (elem_iff cert (List.map EVar params) (EVar w))
      end

    (* Same theorem closed over caller-chosen names  vars = X1..Xn @ [z]
       (e.g. to reproduce an existing lemma's bound-variable spelling). *)
    fun elem_iff_closed (cert: PedestalDefinitions.def_cert) (vars: Variable list) : Thm =
      let
        val n = unfold_arity cert
        val _ =
          if List.length vars <> n + 1 then
            raise DefGenError ("elem_iff_closed " ^ PedestalDefinitions.def_name cert ^ ": expected params @ [z]")
          else ()
        val params = List.take (vars, n)
        val z = List.nth (vars, n)
      in
        close_foralls vars (elem_iff cert (List.map EVar params) (EVar z))
      end

    fun is_comprehension_def (cert: PedestalDefinitions.def_cert) : bool =
      case eqParts (#2 (strip_fora (PedestalDefinitions.def_formula cert))) of
          SOME (_, EInject (HC (CpKappa _))) => true
        | _ => false

    (* [WHY] Names are lowercase snake_case with a lowercase kind prefix;
       a library lemma is lem_<words>. snake "BinaryInter" = "binary_inter",
       snake "ZFSet" = "zf_set": an underscore before an upper-case letter that follows a
       lower-case letter or digit, or that starts a word after an upper-case run. *)
    fun snake (s: string) : string =
      let
        val cs = String.explode s
        fun go (_, []) = []
          | go (prev, c :: rest) =
              let
                val next_lower = (case rest of n :: _ => Char.isLower n | [] => false)
                val brk = Char.isUpper c andalso
                          (case prev of
                             NONE => false
                           | SOME p => Char.isLower p orelse Char.isDigit p
                                       orelse (Char.isUpper p andalso next_lower))
              in
                (if brk then [#"_", Char.toLower c] else [Char.toLower c]) @ go (SOME c, rest)
              end
      in
        String.implode (go (NONE, cs))
      end
    (* lemma_name "def_binary_inter" "congruence" = "lem_binary_inter_congruence" *)
    fun lemma_name (defname: string) (what: string) : string =
      let val stem = if String.isPrefix "def_" defname then String.extract (defname, 4, NONE) else defname
      in "lem_" ^ snake stem ^ "_" ^ what end

    (* Library lemmas checked by verify, newest first ([WHY] the generated outline lists every
       checked lemma; MKTD1A_html_generator.ML, MKTD1A_outline.html / .txt). *)
    val checked_lemmas : (string * Thm) list ref = ref []
    fun lemmas () : (string * Thm) list = List.rev (!checked_lemmas)

    (* Re-derive th's proof through the 3-pass pipeline and the slow checker and
       demand the same statement back; record it in checked_lemmas.  [WHY] #8220: the result is
       the named theorem (Thm.name_theorem), so a proof that uses the lemma cites it by name
       instead of copying its proof; checked_lemmas keeps the lemma with its own proof. *)
    fun verify (label: string) (th: Thm) : Thm =
      let
        val (th_pipe, _) = Thm.checkPipeline (Thm.prf th)
        val th_slow = Thm.slow_check (Thm.prf th)
      in
        if Thm.Stmt_Expression th_pipe = Thm.Stmt_Expression th
           andalso Thm.Stmt_Expression th_slow = Thm.Stmt_Expression th
        then (checked_lemmas := (label, th) :: !checked_lemmas; Thm.name_theorem label th)
        else raise DefGenError ("verify " ^ label ^ ": checker returned a different statement")
      end

    (* Second names under which a .mktd1 file cites a theorem that is a Standard ML value; each library gives those of its own
       theorems. [WHY] The reader (mktd1_reader.ML) would otherwise have to name the theorems, and every .mktd1 file with it. *)
    val cited : (string * Thm) list ref = ref []
    fun cite_as (name: string) (th: Thm) : unit = cited := (name, th) :: !cited
  end
end;
