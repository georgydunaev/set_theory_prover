


(* This file just loads all libraries for the development. *)
(* the order is important *)
PolyML.use "libs/devhelpers.ML";
PolyML.use "libs/sort.ML";

PolyML.use "libs/extended_option.ML";
PolyML.use "libs/fun.ML";
PolyML.use "libs/errorhandling.ML";
PolyML.use "libs/unicodedefs.ML"; PolyML.use "libs/system_names.ML";  (* glyphs by name; no dependencies *)
PolyML.use "libs/node_memo.ML";
PolyML.use "libs/check_selection.ML";  (* OBELISK_CHECK_ONLY: selected checking *)
PolyML.use "libs/colors.ML";
PolyML.use "libs/notation.ML";     (* roles: s_derives, s_impl, ... *)
PolyML.use "libs/nat.ML";
PolyML.use "libs/main.ML";



PolyML.use "libs/topological.ML";
