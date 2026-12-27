(* shared/libs/system_names.ML: the names of the proof assistants and of the theories
   ZFCT, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath, written once.

   [WHY] (by #8229) The dependent-type system called MKTD2 until then became
   MKTD3, and a new strict MKTD2 (every type a predicate on classes, modelled inside MKTD1A)
   follows. SML strings join these names instead of spelling a system, so a renaming is one
   change in this file (AGENTS.md principle 7). Loaded right after shared/libs/unicodedefs.ML by every
   loader. This file has no dependencies and may be loaded more than once. *)

val nameNBGT = "NBGT";  (* finitely axiomatised NBG + Tarski, minimal (program/nbgt/) *)
val nameBASE = "BASE";  (* Morse-Kelley + Tarski, single axioms with metavariables, minimal (program/base/) *)
val nameMKTDS = "MKTDS";  (* Morse-Kelley + Tarski with schemes of axioms and theorems, no quotation (program/mktds/) *)
val nameMKTD1A = "MKTD1A";  (* Morse-Kelley + Tarski + Dunaev, sequent calculus with reflection *)
val nameMKTD1B = "MKTD1B";  (* the class theory of MKTD1A written with Type blocks, an experiment; no pedestal (program/obt/mktd1b.obt) *)
val nameMKTD2 = "MKTD2";  (* strict dependent types: every type a predicate on classes *)
val nameMKTD3 = "MKTD3";  (* liberal dependent types: large hierarchy LargeType i, Class -> Class *)
val nameZFCT = "ZFCT";  (* the set theory ZFC + Tarski; a theory without a pedestal of its own (program/obt/zfct.obt) *)
val nameROCQ = "ROCQ";  (* the type theory of the proof assistant Rocq; no pedestal here (program/obt/rocq.obt) *)
val nameLEAN3 = "LEAN3";  (* the type theory of the proof assistant Lean 3; no pedestal here (program/obt/lean3.obt) *)
val nameLEAN4 = "LEAN4";  (* the type theory of the proof assistant Lean 4; no pedestal here (program/obt/lean4.obt) *)
val nameHOTT = "HoTT";  (* homotopy type theory, as in the HoTT book; no pedestal here (program/obt/hott.obt) *)
val nameDIHOTT = "DIHoTT";  (* simplicial homotopy type theory, HoTT with a directed interval, hence DI; no pedestal here (program/obt/dihott.obt) *)
val nameANTT = "AnTT";  (* the type theory of Anthropic's proof assistant AnTT; no pedestal here (program/obt/antt.obt) *)
val nameHIOBTT = "HiObTT";  (* higher observational type theory; no pedestal here (program/obt/hiobtt.obt) *)
val nameCUAGDA = "CuAgda";  (* the cubical type theory of Cubical Agda; no pedestal here (program/obt/cuagda.obt) *)
val nameSIMPLEXTT = "SimplexTT";  (* the type theory of the simplexes, from the theory factory; no pedestal here (program/obt/simplextt.obt) *)
val nameISABELLE = "ISABELLE";  (* the logic of the proof assistant Isabelle, Pure with HOL; no pedestal here (program/obt/isabelle.obt) *)
val nameMETAMATH = "Metamath";  (* the language Metamath with the axioms of set.mm; no pedestal here (program/obt/metamath.obt) *)
