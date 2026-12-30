


(* This file just loads all libraries for the development. *)
(* the order is important *)
PolyML.use "shared/libs/devhelpers.ML";
PolyML.use "shared/libs/sort.ML";

PolyML.use "shared/libs/extended_option.ML";
PolyML.use "shared/libs/fun.ML";
PolyML.use "shared/libs/errorhandling.ML";
PolyML.use "shared/libs/unicodedefs.ML"; PolyML.use "shared/libs/system_names.ML";  (* glyphs by name; no dependencies *)
PolyML.use "shared/libs/node_memo.ML";
PolyML.use "shared/libs/libraries.ML";    (* libraries that name the libraries they use *)
PolyML.use "shared/libs/check_selection.ML";  (* OBELISK_CHECK_ONLY: selected checking *)
PolyML.use "shared/libs/discouraged_usage.ML";  (* the labels "usage discouraged" *)
PolyML.use "shared/libs/entry_names.ML";  (* no rule, axiom or theorem has the name of a symbol *)
PolyML.use "shared/libs/colors.ML";
PolyML.use "shared/libs/notation.ML";     (* roles: s_derives, s_impl, ... *)
PolyML.use "shared/libs/nat.ML";



