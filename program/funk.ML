functor FUNK2(I : DERIVATION2) : DERIVATION2 where type t = I.t =
struct
  structure S: DERIVATION where type t = I.t = FUNK1(I)

  open S
end;

(**
PolyML.loadModule "/home/user/000/GITHUB/set_theory_prover/program/funk.ML";
Exception- Fail "File is not a Poly/ML module" raised

https://artemis.polyml.org/documentation/Reference/PolyMLSaveState.html
*)
