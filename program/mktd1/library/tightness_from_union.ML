(* Union implies tightness, without Tarski's axiom, GitLab #8251.

   thm_union_iff_tightness:  (forall x. x set --> U(x) set)  <->  V tight

   The direction from right to left is thm_tightness_implies_union.  For the other one, the proof of
   thm_universal_class_is_tight uses Tarski's axiom only through lem_union_set_from_tarski, the closed
   theorem H = "the union of every set is a set".  HypothesisForTheorem replaces this citation by the
   hypothesis H: it turns a proof of |- S into a proof of |- H --> S, and does the same for every cited
   theorem that depends on the replaced one.  The program is not trusted: it only builds proof terms,
   and DefGen.verify checks each of them, so the axioms of the result are read off a checked proof.

   How a proof term is rewritten.  Every node that concludes C |- A and depends on the replaced theorem
   becomes a node that concludes C,H |- A.  The rules act at the front of a context, so H at the end
   does not disturb them.  Only the two rules that put a context behind another one (PInCtx and PCut)
   can leave H inside the context; arrange then derives the same formula in the wanted context, through
   implications.  A node that does not depend on the theorem is kept, with H added by PInCtx. *)
structure HypothesisForTheorem =
struct
local
  open ThmWithPrf SeqKit
  fun node p = Prf_id p
  fun contextOf st = case st of
      EInject (HA (ApStmt (_, EInject (HX (XCtx l)), _))) => List.map Fm_Unquote l
    | _ => err "HypothesisForTheorem: malformed statement"
  (* C |- h for a member h of C *)
  fun hypothesis C h =
    let
      fun split (_, []) = err "HypothesisForTheorem: not a member of the context"
        | split (pre, x :: post) = if x = h then (rev pre, post) else split (x :: pre, post)
      val (pre, post) = split ([], C)
    in node (PWeak_prf (cx pre, node (PInCtx_prf (cx post, node (PIdent_prf (Fau, h)))))) end
  (* p : source |- A  ==>  target |- A, for source contained in target *)
  fun arrange target source p =
    let
      val closed = List.foldl (fn (_, q) => node (PImplR_prf q)) p source
      val start = node (PWeak_prf (cx target, closed))
    in List.foldl (fn (h, q) => node (PMP_prf (hypothesis target h, q))) start (rev source) end
in
  (* relative base rename: the function that sends the name of a theorem |- S that depends on the theorem
     called base, |- H, to the checked theorem |- H --> S, called rename name *)
  fun relative (base : string) (rename : string -> string) : string -> Thm =
    let
      val H = concl (named_theorem base)
      val done = ref ([] : (string * string option) list)

      (* the new name of a cited theorem, NONE if it does not depend on base *)
      fun newName nm = case List.find (fn (n,_) => n = nm) (!done) of
          SOME (_, r) => r
        | NONE =>
            let
              val th = named_theorem nm
              val r = if not (dependsOn (prf th)) then NONE
                      else (if null (gl_of th) then () else err "HypothesisForTheorem: an open theorem";
                            ignore (DefGen.verify (rename nm) (check (node (PImplR_prf (rewrite (prf th))))));
                            SOME (rename nm))
            in done := (nm, r) :: !done; r end

      and dependsOn pp =
        let
          val memo = NodeMemo.new node_hash : (Prf, bool) NodeMemo.table
          fun go (q as Prf_id p) = NodeMemo.lookup memo q (fn () =>
            case p of PThm_prf nm => nm = base orelse isSome (newName nm)
                    | _ => List.exists go (prev_proofs q))
        in go pp end

      and rewrite pp =
        let
          val depends = NodeMemo.new node_hash : (Prf, bool) NodeMemo.table
          fun dep (q as Prf_id p) = NodeMemo.lookup depends q (fn () =>
            case p of PThm_prf nm => nm = base orelse isSome (newName nm)
                    | _ => List.exists dep (prev_proofs q))
          val slots = NodeMemo.new node_hash : (Prf, bool) NodeMemo.table
          fun slot (q as Prf_id p) = NodeMemo.lookup slots q (fn () =>
            case p of PSlot_prf _ => true
                    | PAlias_prf (_, ps, _) => List.exists slot ps
                    | _ => List.exists slot (prev_proofs q))
          (* env (): the conclusions of the premises of the enclosing alias, before the rewriting;
             slotsChange: those premises get the hypothesis H *)
          fun go env slotsChange =
            let
              val memo = NodeMemo.new node_hash : (Prf, Prf) NodeMemo.table
              fun changes q = dep q orelse (slotsChange andalso slot q)
              fun context q = contextOf (derive_in (env ()) q)
              fun walk (q as Prf_id p) = NodeMemo.lookup memo q (fn () =>
                if not (changes q) then node (PInCtx_prf (cx [H], q)) else
                case p of
                  PThm_prf nm =>
                    if nm = base then node (PIdent_prf (Fau, H))
                    else node (PMP_prf (node (PIdent_prf (Fau, H)),
                                        node (PWeak_prf (cx [H], node (PThm_prf (valOf (newName nm)))))))
                | PSlot_prf _ => q
                | PAlias_prf (nm, ps, body) =>
                    let
                      val change = List.exists changes ps
                      val stored = ref NONE
                      fun inner () = case !stored of SOME l => l
                        | NONE => let val l = List.map (derive_in (env ())) ps in stored := SOME l; l end
                    in node (PAlias_prf (nm, if change then List.map walk ps else ps, go inner change body)) end
                | PInCtx_prf (l, q1) =>
                    let val C = context q1
                        val old = context q
                    in if null C then node (PWeak_prf (l, walk q1))
                       else arrange (old @ [H]) (C @ [H]) (walk q1) end
                | PCut_prf (q1, q2) =>
                    if not (changes q1) then node (PCut_prf (q1, walk q2))
                    else
                      let val C = context q
                          val made = node (PCut_prf (walk q1, if changes q2 then walk q2 else q2))
                          val C1 = context q1
                          val rest = List.drop (C, length C1)
                          val source = C1 @ [H] @ rest @ (if changes q2 then [H] else [])
                      in arrange (C @ [H]) source made end
                | PWeakening_prf (a, q1) => node (PWeakening_prf (a, walk q1))
                | PWeak_prf (l, q1) => node (PWeak_prf (l, walk q1))
                | PMP_prf (q1, q2) => node (PMP_prf (walk q1, walk q2))
                | PAnd1L_prf (a, q1) => node (PAnd1L_prf (a, walk q1))
                | PAnd2L_prf (a, q1) => node (PAnd2L_prf (a, walk q1))
                | PAndR_prf (q1, q2) => node (PAndR_prf (walk q1, walk q2))
                | POr1R_prf (a, q1) => node (POr1R_prf (a, walk q1))
                | POr2R_prf (a, q1) => node (POr2R_prf (a, walk q1))
                | POrL_prf (q1, q2) => node (POrL_prf (walk q1, walk q2))
                | PImplL_prf (q1, q2) => node (PImplL_prf (walk q1, walk q2))
                | PImplR_prf q1 => node (PImplR_prf (walk q1))
                | PNegL_prf (a, q1) => node (PNegL_prf (a, walk q1))
                | PNegR_prf q1 => node (PNegR_prf (walk q1))
                | PForaL_prf (a, t, x, q1) => node (PForaL_prf (a, t, x, walk q1))
                | PExisR_prf (a, t, x, q1) => node (PExisR_prf (a, t, x, walk q1))
                | PForaR_prf (a, y, x, ty, q1) => node (PForaR_prf (a, y, x, ty, walk q1))
                | PExisL_prf (a, y, x, ty, q1) => node (PExisL_prf (a, y, x, ty, walk q1))
                | _ => err "HypothesisForTheorem: a rule that needs an empty context")
            in walk end
        in go (fn () => []) false pp end
    in fn nm => case newName nm of
         SOME new => named_theorem new
       | NONE => err ("HypothesisForTheorem: " ^ nm ^ " does not depend on " ^ base) end
end
end;

local
  open GlobVar ThmWithPrf SeqKit
  fun rename nm =
    (if String.isPrefix "thm_" nm then "lem_" ^ String.extract (nm, 4, NONE) else nm) ^ "_from_union"
  val tight = HypothesisForTheorem.relative "lem_union_set_from_tarski" rename "thm_universal_class_is_tight"
in
  val thm_union_iff_tightness = DefGen.verify "thm_union_iff_tightness"
    (DefGen.iff_intro tight thm_tightness_implies_union)
  (* the point of the theorem: its proof does not use Tarski's axiom *)
  val _ = if List.exists (fn a => a = "axm_tarski_universes") (axioms_used (prf thm_union_iff_tightness))
          then err "thm_union_iff_tightness uses axm_tarski_universes" else ()
end;
