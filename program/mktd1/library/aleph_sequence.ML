(* The alephs as a sequence, GitLab #8253.

   isAlephSequence(A):  for every ordinal b,  A(b) = omega u U{SuccCard(A(c)) | c in b},
   written with members, so that no name for the family is needed.
   The laws are in mktd1/theories/alephs.mktd1. *)
use "mktd1/library/cardinal_powers.ML";
use "mktd1/theories/cardinal_induction_cases.mktd1";
use "mktd1/theories/ordinal_iteration.mktd1";
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit
in
  fun eAlephSequence A = predSymbol ("isAlephSequence",[A])
  val def_aleph_sequence_cert = PedestalDefinitions.new_pred_definition {
    name = "def_aleph_sequence", params = [vF], extra_bound = [vb,vz,vc],
    lhs = fn [A] => eAlephSequence A | _ => raise (excErr "isAlephSequence arity"),
    rhs = fn [A] => (fn [b,z,c] =>
        Fa b (Impl (In (EVar b) on) (Fa z (Iff (In (EVar z) (app A (EVar b)))
          (Or (In (EVar z) om) (Ex c (And (In (EVar c) (EVar b)) (In (EVar z) (CardinalKit.eSuccCard (app A (EVar c))))))))))
      | _ => raise (excErr "isAlephSequence binders"))
      | _ => raise (excErr "isAlephSequence argument") }
end;
fun aleph_sequence_def_entry_fm () = PedestalDefinitions.def_formula def_aleph_sequence_cert;
