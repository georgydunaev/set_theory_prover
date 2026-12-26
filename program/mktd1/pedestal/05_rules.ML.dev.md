# 05_rules.ML: axioms and rules

Pedestal equality (`05_rules.ML`) uses structural comparison, never the generated
syntax modules' mutable `eq_ref` hooks. In particular, MP, Cut, OrL and quantifier
checks must not accept different formulas after a caller changes such a hook.
Slice v mutates both formula and quoted-formula comparators and checks proof
construction and replay, plus valid proofs under an always-false hook.
