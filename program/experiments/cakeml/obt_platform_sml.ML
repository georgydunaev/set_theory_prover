(**
  set_theory_prover/program/experiments/cakeml/obt_platform_sml.ML
  What the runtime of extracted programs cannot say to Poly/ML and CakeML in the same words: declarations of
  constructors (CakeML has no `of`), the terminal, and the parts of the basis libraries that differ. The other half
  is obt_platform_cakeml.cml, with the same names. Method: cakeml.dev.md.
**)
(* the exception of both runtimes; [WHY] CakeML has no exception declared as equal to another one *)
structure ObtStuck =
struct
  exception Stuck of string
end;

structure ObtPlatform =
struct
  open ObtStuck

  (* ---- the values of the universal programs, as obt/obt_runtime.ML explains them ---- *)
  datatype V = C of string * Cell ref list | L of int * (Cell ref list -> V) | N of IntInf.int | B of int | S of string
  and Cell = Done of V | Todo of unit -> V | Once of unit -> V
  type Th = Cell ref
  datatype Rest = At of string * int | Cells of Th
  exception Other

  val newRef = ref
  fun byteAt s i = Char.ord (String.sub (s, i))
  fun stringOfBytes ks = String.implode (List.map Char.chr ks)

  (* ---- the terminal ---- *)
  fun write s = TextIO.output (TextIO.stdOut, s)
  fun flush () = TextIO.flushOut TextIO.stdOut
  fun readByte () = Option.map Char.ord (TextIO.input1 TextIO.stdIn)
  fun failed message = (flush (); TextIO.output (TextIO.stdErr, message); OS.Process.exit OS.Process.failure)
end;

(* the same for the typed programs; obt/obt_typed_runtime.ML explains the types *)
structure ObtTypedPlatform =
struct
  datatype 'a Th = Now of 'a | Later of 'a Cell ref
  and 'a Cell = Done of 'a | Todo of unit -> 'a | Once of unit -> 'a
  (* The types that the notation of theory files gives a meaning. A Nat is an unbounded integer, no machine value (decision mktd3/number-types). *)
  type Nat = IntInf.int
  datatype Bit = B0 | B1
  datatype UChar8 = B of int | Bits of Bit Th * Bit Th * Bit Th * Bit Th * Bit Th * Bit Th * Bit Th * Bit Th
  datatype 'a List = Nil | Cons of 'a Th * 'a List Th
  datatype String = S of string | Implode of UChar8 List Th
  datatype Rest = At of string * int | Cells of UChar8 List Th
end;
