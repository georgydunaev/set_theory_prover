(**
  set_theory_prover/program/shared/libs/topological.ML
  Topological sort for dependency graph in Standard ML.
**)

val dep_libs : (string * string list) list = [
  ("des_system_lib", ["std", "synopsys", "std_cell_lib", "des_system_lib", "dw02", "dw01", "ramlib", "ieee"]),
  ("dw01",           ["ieee", "dw01", "dware", "gtech"]),
  ("dw02",           ["ieee", "dw02", "dware"]),
  ("dw03",           ["std", "synopsys", "dware", "dw03", "dw02", "dw01", "ieee", "gtech"]),
  ("dw04",           ["dw04", "ieee", "dw01", "dware", "gtech"]),
  ("dw05",           ["dw05", "ieee", "dware"]),
  ("dw06",           ["dw06", "ieee", "dware"]),
  ("dw07",           ["ieee", "dware"]),
  ("dware",          ["ieee", "dware"]),
  ("gtech",          ["ieee", "gtech"]),
  ("ramlib",         ["std", "ieee"]),
  ("std_cell_lib",   ["ieee", "std_cell_lib"]),
  ("synopsys",       [])
];

fun remove_self (lib: string, deps: string list) : (string * string list) =
  (lib, List.filter (fn d => d <> lib) deps);

val dep_libs_clean = List.map remove_self dep_libs;

fun member (x: ''a) (l: ''a list) : bool =
  List.exists (fn y => x = y) l;

fun rev_unique (l: ''a list) : ''a list =
  List.foldl (fn (x, acc) => if member x acc then acc else x :: acc) [] l;

val all_nodes =
  rev_unique (List.concat (List.map (fn (lib, deps) => lib :: deps) dep_libs_clean));

fun get_deps (lib: string) : string list =
  case List.find (fn (l, _) => l = lib) dep_libs_clean of
    SOME (_, deps) => deps
  | NONE => [];

fun toposort () : string list =
  let
    val (starts, todo_init) = List.partition (fn lib => get_deps lib = []) all_nodes
    fun aux (acc: string list) (later: string list) (todo: string list) (progress: bool) : string list =
      case (todo, later) of
        ([], []) => List.rev acc
      | ([], _) =>
          if progress then aux acc [] later false
          else raise Fail "un-orderable data (cyclic dependency)"
      | (x :: xs, _) =>
          let
            val deps = get_deps x
            val ok = List.all (fn dep => member dep acc) deps
          in
            if ok then aux (x :: acc) later xs true
            else aux acc (x :: later) xs progress
          end
  in
    aux starts [] todo_init false
  end;
