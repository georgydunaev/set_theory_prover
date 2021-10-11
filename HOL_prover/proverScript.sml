open preamble

val _ = new_theory "prover";

Definition myf_def:
  myf x = (x+x+1i)
End


val q = EVAL “myf 1”;

open Bool
Bool.cmp;
Bool.compare;


EVAL ‘myf 0’

val _ = export_theory ();

