Theorem t1 (A:Prop): A->A.
auto.
Defined.

Print t1.
Context (n:nat).
Check (match n with _ => n+1 end).