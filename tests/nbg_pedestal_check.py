"""What the MKTD3 pedestal says about proofs of the NBG front end (program/mktd3/library/nbg_*.ML)."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools.polyml import build_nbg_load_preamble, run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402


def pedestal_verdicts(theory, proofs):
    """For each SML expression of a proof: None if the pedestal accepts it and its normal form with the same statement, else why not."""
    rows = ", ".join(f"({sml_string(p)}, fn () => {p})" for p in proofs)
    rc, out, err = run_polyml(f"""
    {build_nbg_load_preamble()}
    open ProofExpressions;
    fun verdict (name, proof) =
      let
        val prf = proof ()
        val statement = typeCheckWithTheory {theory} [] prf
        val normal = normalizeExpr prf
      in
        case ProofExpressionToPedestal.elaborateAndCheck (name, {theory}, prf) of
          SOME m => "rejected: " ^ m
        | NONE =>
            case ProofExpressionToPedestal.elaborateExpectedWith [] (name, {theory}, statement, normal) of
              (_, SOME m) => "normal form rejected: " ^ m
            | (_, NONE) =>
                if convType (statement, typeCheckWithTheory {theory} [] normal) then "accepted"
                else "the normal form proves another statement"
      end handle e => "rejected by the front end: " ^ exnMessage e;
    val _ = List.app (fn (name, proof) =>
      print ("NBG_VERDICT=" ^ name ^ "|" ^ String.toString (verdict (name, proof)) ^ "\\n")) [{rows}];
    """)
    found = dict(line.split("=", 1)[1].split("|", 1) for line in out.splitlines() if line.startswith("NBG_VERDICT="))
    if rc != 0 or set(found) != set(proofs):
        raise RuntimeError(f"the proofs were not all checked:\n{out[-3000:]}\n{err}")
    return {p: None if found[p] == "accepted" else found[p] for p in proofs}
