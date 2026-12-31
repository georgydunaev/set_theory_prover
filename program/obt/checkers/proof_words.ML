(* program/obt/checkers/proof_words.ML: proofs as text for the checkers of this directory (format: base_checker.obt.dev.md).
   Used by the files *_proof_words.ML of the provers. Untrusted: the checkers check the proofs. *)

structure ProofWords =
struct
  exception PROOF_WORDS of string
  local
    (* A proof, a formula and a term are nodes: an instruction and the nodes that stand before it. Equal nodes have one
       number, so what occurs twice is written once. *)
    datatype node = Node of {word : string, parts : int list}
    fun hash (Node {word, parts}) =
      List.foldl (fn (i, h) => Word.fromInt i + h * 0w1000003) (CharVector.foldl (fn (c, h) => Word.fromInt (Char.ord c) + h * 0w31) 0w7 word) parts
    val buckets = 262144
    val table : (node * int) list array = Array.array (buckets, [])
    val nodes : node array ref = ref (Array.array (1024, Node {word = "", parts = []}))
    val count = ref 0
  in
    fun number word parts =
      let
        val node = Node {word = word, parts = parts}
        val b = Word.toInt (Word.mod (hash node, Word.fromInt buckets))
        val l = Array.sub (table, b)
      in
        case List.find (fn (m, _) => m = node) l of
          SOME (_, i) => i
        | NONE =>
            let
              val i = !count
              val size = Array.length (!nodes)
              val _ = if i < size then ()
                      else let val more = Array.array (2 * size, node) in Array.copy {src = !nodes, dst = more, di = 0}; nodes := more end
            in Array.update (!nodes, i, node); Array.update (table, b, (node, i) :: l); count := i + 1; i end
      end

    (* the arguments of an instruction: a name and a number *)
    fun name x =
      if x = "" orelse CharVector.exists (fn c => Char.ord c < 33) x then raise PROOF_WORDS ("a name with a blank: " ^ x)
      else number ("'" ^ x) []
    fun digits n = number (IntInf.toString n) []

    (* forget all nodes: for proofs that are written in parts *)
    fun reset () = (count := 0; nodes := Array.array (1024, Node {word = "", parts = []}); Array.modify (fn _ => []) table)

    (* the instruction of a node and the nodes that stand before it *)
    fun wordOf i = case Array.sub (!nodes, i) of Node {word, ...} => word
    fun partsOf i = case Array.sub (!nodes, i) of Node {parts, ...} => parts
    (* what f says of each node of which one of the nodes is consists, that node among them *)
    fun collect f is =
      let
        val seen = Array.array (!count, false)
        val found = ref []
        fun visit i = if Array.sub (seen, i) then () else (Array.update (seen, i, true); List.app visit (partsOf i); case f i of SOME x => found := x :: !found | NONE => ())
      in List.app visit is; List.rev (!found) end

    (* Write the entries (nodes, text): the nodes, then the text that ends the line. A node that is used more than once is kept
       under its number when it is written first. (kind w): the instructions that keep and recall what the instruction w makes. *)
    fun write out (kind : string -> string * string) (entries : (int list * string) list) =
      let
        val uses = Array.array (!count, 0)
        fun node i = case Array.sub (!nodes, i) of Node (n : {word : string, parts : int list}) => n
        fun visit i =
          let val n = Array.sub (uses, i) in Array.update (uses, i, n + 1); if n = 0 then List.app visit (#parts (node i)) else () end
        val _ = List.app (List.app visit o #1) entries
        val keys = Array.array (!count, ~1)
        val key = ref 0
        fun put w = TextIO.output (out, w ^ " ")
        fun words i =
          let val {word, parts} = node i in
            if Array.sub (keys, i) >= 0 then (put (Int.toString (Array.sub (keys, i))); put (#2 (kind word)))
            else
              (List.app words parts; put word;
               if Array.sub (uses, i) > 1 andalso not (List.null parts) then
                 (Array.update (keys, i, !key); put (Int.toString (!key)); put (#1 (kind word)); key := !key + 1)
               else ())
          end
      in
        List.app (fn (is, text) => (List.app words is; TextIO.output (out, text ^ "\n"))) entries
      end
  end
end;
