%------------------------------------------------------------------------------
% Problem: Cantor's Theorem in Obelisk TPTP FOF
% Proves no surjection exists from a set X to its power set Power(X)
%------------------------------------------------------------------------------

fof(subset_def, axiom,
    ! [A, B] :
      ( subset(A, B) <=> ! [Z] : ( in(Z, A) => in(Z, B) ) ) ).

fof(cantors_theorem, conjecture,
    ! [X] :
      ( is_set(X)
     => ~ ? [F] :
            ! [S] :
              ( subset(S, X)
             => ? [A] : ( in(A, X) & eval(F, A) = S ) ) ) ).
