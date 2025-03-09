Set Printing Universes.
Axiom (U:Type).
Axiom C:forall A, ((A->U)->U).
Check C.
Check (forall A, ((A->U)->U)).
Check (Type).