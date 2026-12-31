(* program/mktds/mktds_code_recursion.ML: from nine programs, one for each symbol of terms and formulas of PA, one program for the recursion along codes of
   terms and formulas. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_code_recursion.ML.dev.md. *)
use "mktds/mktds_code_recursion_steps.ML";
structure MKTDSCodeRecursion =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSCodeCases MKTDSCodeSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeEncodings
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSTreePrograms
    structure T = MKTDSTruthProgramStatements
    val (element, member_set, trees, programs) = (A.element, A.member_set, M.trees, P.programs)
    fun wrong s = raise MKTDS ("code_recursion: " ^ s)
    val h0 = M.tree [] zero
    val h1 = M.tree [] (one zero)
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    fun leaf_ h = P.leaf (element h)
  in
    (* ---- the shape of a tree, as far as the definitions show it; a path is a list of sides ---- *)
    datatype side_ = L | R
    datatype kind = Zero | One | Pair_ of expr * expr | Open          (* Open: a variable *)
    fun pair_equation c = case c of        (* |- c = (a, b) *)
        Node ("pair", _, _) => refl c
      | Node ("singleton", _, [Node ("singleton", _, [t])]) => sym (M.doubled t)
      | Node (_, [], _) => let val def = unfold (body_variables c) c in trans def (pair_equation (definiens def)) end
      | _ => wrong "pair_equation"
    val kinds = ref [] : (expr * kind) list ref
    fun kind_of c = case c of
        Var _ => Open
      | Node ("empty_class", _, _) => Zero
      | Node ("singleton", _, [Node ("empty_class", _, _)]) => One
      | Node ("pair", _, [a, b]) => Pair_ (a, b)
      | _ => (case List.find (fn (u, _) => u = c) (!kinds) of
          SOME (_, k) => k
        | NONE => let val k = case right_side (pair_equation c) of Node (_, _, [a, b]) => Pair_ (a, b) | _ => wrong "kind_of"
                  in (kinds := (c, k) :: !kinds; k) end)
    fun kind_at c [] = SOME (kind_of c)
      | kind_at c (side :: path) = (case kind_of c of Pair_ (a, b) => kind_at (if side = L then a else b) path | _ => NONE)
    fun open_parts path c = case kind_of c of
        Open => [List.rev path] | Pair_ (a, b) => open_parts (L :: path) a @ open_parts (R :: path) b | _ => []

    (* ---- which of some shapes a tree has: questions about its parts ---- *)
    datatype questions = Case of int | IsPair of side_ list * questions * questions | IsZero of side_ list * questions * questions      (* no, yes; yes, no *)
    fun questions_for [(i, _)] = Case i
      | questions_for shapes =
          let
            fun kinds_at path = List.map (fn (i, c) => (i, c, kind_at c path)) shapes
            fun is_pair (Pair_ _) = true | is_pair _ = false
            fun search [] = wrong "questions_for"
              | search (path :: paths) =
                  let
                    val ks = kinds_at path
                    val (known, others) = List.partition (fn (_, _, k) => case k of SOME Open => false | SOME _ => true | NONE => false) ks
                    fun split f = let val (yes, no) = List.partition (fn (_, _, k) => f (valOf k)) ks
                                  in (List.map (fn (i, c, _) => (i, c)) yes, List.map (fn (i, c, _) => (i, c)) no) end
                  in
                    if not (null others) then search paths else case split is_pair of
                        (yes, []) => search (paths @ [path @ [L], path @ [R]])
                      | ([], _) => (case split (fn k => k = Zero) of
                            ([], _) => search paths | (_, []) => search paths | (yes, no) => IsZero (path, questions_for yes, questions_for no))
                      | (yes, no) => IsPair (path, questions_for no, questions_for yes)
                  end
          in search [[]] end

    (* ---- a code of a tree of a known shape, opened at some paths ---- *)
    datatype view = Unknown
      (* a code of ∅: |- l in trees, |- l is its left part, |- l is a leaf, and the same for the right part *)
      | Empty of thm * thm * thm * thm * thm * thm
      | Unit of thm * thm * thm * thm * thm * thm            (* a code of {∅}: the same for the left part; the right part is (a, b) *)
      | Two of thm * (thm * thm) * thm * node * node         (* |- it is ((s1, s2), t), and |- s1, s2, t in trees *)
    withtype node = {code : thm, tree : thm, decodes : thm, view : view}
    fun under side paths = List.mapPartial (fn (s :: path) => if s = side then SOME path else NONE | [] => NONE) paths
    fun open_node facts paths (hz, d) use =
      let
        val c = case concl d of Node (_, _, [Node (_, _, [_, Node (_, _, [_, c])]), _]) => c | _ => wrong "open_node"
        val z = element hz
        fun done v = use {code = hz, tree = M.tree facts c, decodes = d, view = v}
      in
        if null paths then done Unknown else case kind_of c of
            Open => done Unknown
          | Zero => with_trees 2 (impE (allInE (MKTDSArithmeticLaws.renamed code_of_zero) hz) d) (fn hs => fn th =>
                      case (hs, parts 4 th) of ([hl, hr], [cl, ll, cr, lr]) => done (Empty (hl, cl, ll, hr, cr, lr)) | _ => wrong "zero")
          | One => with_trees 3 (impE (allInE (MKTDSArithmeticLaws.renamed code_of_one) hz) d) (fn hs => fn th =>
                      case (hs, parts 3 th) of ([hl, ha, hb], [cl, ll, cr]) => done (Unit (hl, cl, ll, ha, hb, cr)) | _ => wrong "one")
          | Pair_ (a, b) =>
              let val d' = case c of Node ("pair", _, _) => d | _ => move (decodes z) (pair_equation c) d
              in with_trees 3 (impE (at_typed code_of_pair [hz, M.tree facts a, M.tree facts b]) d') (fn hs => fn th =>
                   case (hs, parts 3 th) of
                       ([s1, s2, ht], [e, d1, d2]) =>
                         open_node facts (under L paths) (two (s1, s2), d1) (fn n1 => open_node facts (under R paths) (ht, d2) (fn n2 =>
                           done (Two (e, (s1, s2), ht, n1, n2))))
                     | _ => wrong "pair") end
      end

    (* ---- the stored values at the parts ----
       For the parameter u and a program p: |- w in trees, |- p has the result w for (u, z), and for a part that is opened |- w = (v, (w1, w2)) with v and
       the values of its two parts *)
    datatype values = Values of thm * thm * (thm * values * values) option
    fun value_of (Values (hw, _, _)) = hw
    (* hj, hp: |- the programs; law: |- isStoredRecursion(j, p) *)
    fun store_law_ law hs facts = impEs (at_typed law hs) facts
    fun stored_at (hu, n1 : node, n2 : node) (Values (w1, c1, _), Values (w2, c2, _)) = ([hu, #code n1, #code n2, w1, w2], [c1, c2])
    fun input_tree (hu, h1, h2, w1, w2) = two (two (hu, two (h1, h2)), two (w1, w2))
    fun with_values (hj, hp, law) hu paths (node as {code = hz, view, ...} : node) use =
      let fun simple () = with_total hp (two (hu, hz)) (fn (hw, c) => use (Values (hw, c, NONE)))
      in if List.all null paths then simple () else case view of
          Two (e, _, _, n1, n2) =>
            with_values (hj, hp, law) hu (under L paths) n1 (fn v1 => with_values (hj, hp, law) hu (under R paths) n2 (fn v2 =>
              with_total hj (input_tree (hu, #code n1, #code n2, value_of v1, value_of v2)) (fn (hv, cv) =>
                let val (hs, facts) = stored_at (hu, n1, n2) (v1, v2)
                    val c = store_law_ law (hs @ [hv]) (facts @ [cv])
                in use (Values (two (hv, two (value_of v1, value_of v2)), move (fn w => computes (element hp) (pair (element hu) w) (case concl c of
                          Node (_, _, [Node (_, _, [_, Node (_, _, [_, w])]), _]) => w | _ => wrong "values")) (sym e) c, SOME (hv, v1, v2))) end)))
        | _ => simple () end

    (* ---- a place in the input: the run of the code there and the run of its stored values, with what is known of both ---- *)
    type spot = {node : node option, code : run, values : values option, stored : run}
    fun view_of ({node = SOME {view, ...}, ...} : spot) = view | view_of _ = Unknown
    fun go_down hi side (spot as {code, values, stored, ...} : spot) : spot =
      let
        val program_ = if side = L then left_ else right_
        val (node', code') = case view_of spot of
            Two (e, (s1, s2), ht, n1, n2) => let val r = renamed_result e code val hs = (two (s1, s2), ht)
                                             in if side = L then (SOME n1, left hi r hs) else (SOME n2, right hi r hs) end
          | _ => (NONE, guessed hi code program_)
        val (values', stored') = case values of
            SOME (Values (_, _, SOME (hv, v1, v2))) =>
              let val hs = (value_of v1, value_of v2) val r = right hi stored (hv, two hs)
              in if side = L then (SOME v1, left hi r hs) else (SOME v2, right hi r hs) end
          | _ => (NONE, guessed hi (guessed hi stored right_) program_)
      in {node = node', code = code', values = values', stored = stored'} end
    fun follow hi path spot = List.foldl (fn (side, spot) => go_down hi side spot) spot path
    (* the answers to the questions: the run of the part that shows the answer, and its side *)
    fun pair_question hi (spot as {code, ...} : spot) = case view_of spot of
        Two (e, (s1, s2), ht, _, _) => (left hi (renamed_result e code) (two (s1, s2), ht), Pair (s1, s2))
      | Empty (hl, cl, l, _, _, _) => (after hi code (left_, hl, cl), Leaf l)
      | Unit (hl, cl, l, _, _, _) => (after hi code (left_, hl, cl), Leaf l)
      | Unknown => let val r = guessed hi code left_ in (r, Leaf (assume (leaf_ (#result r)))) end
    fun zero_question hi (spot as {code, ...} : spot) = case view_of spot of
        Empty (_, _, _, hr, cr, l) => (after hi code (right_, hr, cr), Leaf l)
      | Unit (_, _, _, ha, hb, cr) => (after hi code (right_, two (ha, hb), cr), Pair (ha, hb))
      | _ => let val r = guessed hi code right_ in (r, Leaf (assume (leaf_ (#result r)))) end
    fun question_paths qs = case qs of Case _ => [] | IsPair (p, q, r) => p :: question_paths q @ question_paths r | IsZero (p, q, r) =>
        p :: question_paths q @ question_paths r
    fun prefixes [] = [] | prefixes (side :: path) = [] :: List.map (fn p => side :: p) (prefixes path)

    (* ---- the nine symbols: a tree with this symbol, and for each of its parts if the value of the part is wanted ---- *)
    val symbols = [(A.variable vy, [false]), (T.zero_, []), (A.succ va, [true])] @ List.map (fn (_, f) => (sy f [va, vb], [true, true])) (List.take
        (T.two_symbols, 3)) @
          [(code_bot, []), (oimp va vb, [true, true]), (A.forall vb va, [false, true])]
    val shapes = ListPair.zip (List.tabulate (9, fn i => i), List.map #1 symbols)
    val questions_ = questions_for shapes
    val asked = question_paths questions_
    fun part_paths i = open_parts [] (#1 (List.nth (symbols, i)))
    val spots_wanted = asked @ List.concat (List.concat (List.tabulate (9, fn i => List.map prefixes (part_paths i))))
    (* the run for the symbol k: the parameter, and for each part its reading, perhaps with its value *)
    type reader = thm * thm                       (* |- a program, |- it gives readings *)
    (* |- the reading is a tree, |- the program gives it; the same for the value, from the stored values *)
    type part = {read : thm * thm, value : (thm * thm) option}
    fun case_run hi (hread : thm) (ru : run) spot_at i hj (known : (part list * (thm * thm)) option) =
      let
        fun item (k, (path, wants)) =
          let
            val spot = spot_at path
            val part = Option.map (fn (ps, _) => List.nth (ps, k) : part) known
            val reading_ = case part of SOME {read = (h, c), ...} => after hi (#code spot) (hread, h, c) | NONE => guessed hi (#code spot) hread
          in if not wants then reading_ else both hi reading_ (case part of
                 SOME {value = SOME (h, c), ...} => after hi (#stored spot) (left_, h, c)
               | _ => guessed hi (#stored spot) left_) end
        val items = List.map item (ListPair.zip (List.tabulate (length (part_paths i), fn k => k), ListPair.zip (part_paths i, #2 (List.nth (symbols, i)))))
        val r = tuple_run hi (ru :: items)
      in case known of SOME (_, (hv, cv)) => after hi r (hj, hv, cv) | NONE => guessed hi r hj end
    (* the whole step: known: the number of the symbol, with its parts and |- the result v for it *)
    fun step_run hread hjs (hu, h1, h2, w1, w2) root_node known =
      let
        val hi = input_tree (hu, h1, h2, w1, w2)
        val r = input hi
        val (h_ust, h_st, h_w) = (two (hu, two (h1, h2)), two (h1, h2), two (w1, w2))
        val r1 = left hi r (h_ust, h_w)
        val ru = left hi r1 (hu, h_st)
        val rx = right hi r1 (hu, h_st)
        val rw = right hi r (h_ust, h_w)
        val (n1, n2, v1, v2) = root_node
        fun top side = if side = L then {node = n1, code = left hi rx (h1, h2), values = v1, stored = left hi rw (w1, w2)}
                       else {node = n2, code = right hi rx (h1, h2), values = v2, stored = right hi rw (w1, w2)}
        (* [WHY] the root is a pair in all shapes, so no question is about the root alone, and its parts are at hand *)
        val (left_spot, right_spot) = (top L, top R)
        fun follow_ (L :: path) = follow hi path left_spot | follow_ (R :: path) = follow hi path right_spot | follow_ [] = wrong "the root"
        fun answer qs = case qs of
            Case i => case_run hi hread ru follow_ i (List.nth (hjs, i)) (case known of SOME (k, facts) => if k = i then SOME facts else NONE | NONE => NONE)
          | IsPair (path, no, yes) => let val (flag, side) = pair_question hi (follow_ path) in choose hi flag (answer no, answer yes) side end
          | IsZero (path, yes, no) => let val (flag, side) = zero_question hi (follow_ path) in choose hi flag (answer yes, answer no) side end
      in answer questions_ end

    (* ---- the recursion ---- *)
    val step_names = List.tabulate (9, V o T.step_name)
    val hjs = List.map (assume o is_program o Var) step_names
    fun node_at [] (node : node) = node
      | node_at (side :: path) ({view = Two (_, _, _, n1, n2), ...} : node) = node_at path (if side = L then n1 else n2)
      | node_at _ _ = wrong "node_at"
    fun values_at [] v = v
      | values_at (side :: path) (Values (_, _, SOME (_, v1, v2))) = values_at path (if side = L then v1 else v2)
      | values_at _ _ = wrong "values_at"
    (* |- p, from its text: for all typed variables and premises the theorems about them go to use, until the first premise, or to the end *)
    fun walk to_end q hs facts use = case q of
        Node ("AllIn", [x], [t, q]) => allInI x t (walk to_end q (hs @ [assume (mem (Var x) t)]) facts use)
      | Node ("Imp", _, [h, q]) => impI h ((if to_end then walk to_end q hs (facts @ [assume h]) else fn use => use (q, hs, facts @ [assume h])) use)
      | _ => use (q, hs, facts)
    fun defined_ q prove = let val ys = body_variables q in close_def_with ys q (prove (definiens (unfold ys q))) end
    fun some_members q [] prove = prove q
      | some_members q (h :: hs) prove = (case q of
          Node ("ExIn", [x], [_, q]) => exInI x q h (some_members (put [] (element h) x q) hs prove) | _ => wrong "some_members")
    fun conj_of facts q prove = case (facts, q) of
        ([], _) => prove q | (f :: facts, Node ("And", _, [_, q])) => andI2 f (conj_of facts q prove) | _ => wrong "conj_of"
    val formula_recursion =
      members (program_of_reading, fn (hread, read_law) =>
        let
          val read_law = MKTDSArithmeticLaws.renamed read_law
          val hV = let val hs = List.map (assume o is_tree o Var o V) ["@u", "@s", "@t", "@w1", "@w2"]
                   in #program (step_run hread hjs (case hs of [hu, h1, h2, w1, w2] => (hu, h1, h2, w1, w2) | _ => wrong "hs") (NONE, NONE, NONE,
                       NONE) NONE) end
        in members (allInE values_can_be_stored hV, fn (hR, law) =>
          let
            val law = MKTDSArithmeticLaws.renamed (open_def law) val R_ = element hR
            val hp = P.program 5 [left_, hR]
            val p_ = element hp
            (* p has the left part of the stored values as its result *)
            fun value_run (hu, hz) (Values (hw, c, _)) (hv, cv) =
              #computes (after (two (hu, hz)) {program = hR, result = hw, computes = c} (left_, hv, cv))
            fun part_facts hu node values path wants hr_fact use =
              let
                val {code = hz, tree = ha, decodes = d, ...} = node_at path node
                fun with_reading use = members (impE (at_typed read_law [hz, ha]) d, fn (hw, k) => use (move is_tree (sym (andE2 k)) hw, move (computes
                    (element hread) (element hz)) (sym (andE2 k)) (andE1 k)))
              in with_reading (fn reading_ => case (wants, hr_fact) of
                   (true, SOME (hr, cr)) =>
                     let val v as Values (hw, _, _) = values_at path values
                     in with_total left_ hw (fn (hl, cl) =>
                          let val e = unique (List.map member_set [hp, two (hu, hz), hl, hr]) (value_run (hu, hz) v (hl, cl), cr)
                          in use {read = reading_, value = SOME (hr, move (left_is (element hw)) e cl)} end) end
                 | _ => use {read = reading_, value = NONE}) end
            fun parts_facts hu node values [] use = use []
              | parts_facts hu node values ((path, wants, fact) :: more) use =
                  part_facts hu node values path wants fact (fn p => parts_facts hu node values more (fn ps => use (p :: ps)))
            (* the end of each clause: for all results of the parts, and v, ... *)
            fun last_part i hu node values q = walk true q [] [] (fn (_, hs, facts) =>
              let
                val wants = #2 (List.nth (symbols, i))
                val (hrs, hv) = (List.take (hs, length hs - 1), List.last hs)
                val (crs, cv) = (List.take (facts, length facts - 1), List.last facts)
                fun pair_up [] _ = [] | pair_up (true :: ws) (f :: fs) = SOME f :: pair_up ws fs | pair_up (_ :: ws) fs = NONE :: pair_up ws fs
                val (e, h12, n1, n2) = case #view (node : node) of Two (e, (s1, s2), ht, n1, n2) => (e, (two (s1, s2), ht), n1, n2) | _ => wrong "last_part"
                val (v1, v2) = case values of Values (_, _, SOME (_, v1, v2)) => (v1, v2) | _ => wrong "last_part"
              in parts_facts hu node values (ListPair.map (fn (p, (w, f)) => (p, w, f)) (part_paths i, ListPair.zip (wants, pair_up wants (ListPair.zip
                  (hrs, crs))))) (fn ps =>
                   let
                     val r = step_run hread hjs (hu, #1 h12, #2 h12, value_of v1, value_of v2) (SOME n1, SOME n2, SOME v1, SOME v2) (SOME (i, (ps, (hv, cv))))
                     val () = if program_of r = element hV then () else wrong "another program"
                     val (hs, facts) = stored_at (hu, n1, n2) (v1, v2)
                     val c = store_law_ law (hs @ [hv]) (facts @ [#computes r])
                     val h_w = two (value_of v1, value_of v2)
                     val c = value_run (hu, two h12) (Values (two (hv, h_w), c, NONE)) (hv, left_of (hv, h_w))
                   in move (fn w => computes p_ (pair (element hu) w) (element hv)) (sym e) c end) end)
            fun clause i q = defined_ q (fn q => walk false q [] [] (fn (q, hs, facts) =>
              let val (hu, hx) = (hd hs, List.nth (hs, 1))
              in open_node hs spots_wanted (hx, hd facts) (fn node => with_values (hV, hR, law) hu ([L] :: part_paths i) node (fn values =>
                   let val nodes = List.map (fn p => node_at p node) (part_paths i)
                       fun whole q = some_members q (List.map #code nodes) (fn q => conj_of (List.map #decodes nodes) q (last_part i hu node values))
                   in case q of Node ("isRecursionByParts", _, _) => defined_ q whole | _ => whole q end)) end))
            val facts = case T.recursion_facts (List.map Var step_names) p_ of q => conjuncts q
            val whole = T.is_recursion p_ (List.map Var step_names)
            val th = close_def_with [] whole (andIs (List.map (fn (i, q) => clause (i - 1) q) (numbered facts)))
          in exInI (V "p") (T.is_recursion (Var (V "p")) (List.map Var step_names)) hp th end) end)
    val formula_recursion = List.foldr (fn (j, th) => allInI j programs th) formula_recursion step_names
  end
end;
