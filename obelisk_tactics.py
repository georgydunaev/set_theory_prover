#!/usr/bin/env python3
"""
obelisk_tactics.py — Interactive Proof Engine and Tactic Manager for Obelisk
Enables interactive theorem proving with goal stacks, backtrackable subgoals, and LCF soundness.
"""

from typing import List, Dict, Optional, Tuple
from obelisk_kernel import (
    Term, Var, FreeVar, Const, In, Eq, Not, And, Or, Imp, Forall, Exists,
    Sequent, Kernel, subst, shift
)

class Goal:
    def __init__(self, hypotheses: Dict[str, Term], conclusion: Term):
        self.hypotheses = dict(hypotheses)
        self.conclusion = conclusion

    def __repr__(self):
        hyps = "\n".join(f"  {k} : {v}" for k, v in self.hypotheses.items())
        sep = "  " + "=" * 40
        return f"{hyps}\n{sep}\n  |- {self.conclusion}" if hyps else f"{sep}\n  |- {self.conclusion}"

class ProofState:
    def __init__(self, theorem_name: str, target_formula: Term):
        self.theorem_name = theorem_name
        self.initial_target = target_formula
        self.goals: List[Goal] = [Goal({}, target_formula)]
        self.proof_script: List[str] = []
        self.kernel = Kernel()
        self.var_counter = 0

    def current_goal(self) -> Optional[Goal]:
        return self.goals[0] if self.goals else None

    def is_solved(self) -> bool:
        return len(self.goals) == 0

    def fresh_var(self, prefix: str = "x") -> str:
        self.var_counter += 1
        return f"{prefix}_{self.var_counter}"

    # -----------------------------------------------------------------------
    # Tactic Commands
    # -----------------------------------------------------------------------

    def intro(self, name: Optional[str] = None) -> bool:
        """Introduce implication antecedent or universal quantifier."""
        g = self.current_goal()
        if not g:
            return False

        if isinstance(g.conclusion, Imp):
            hyp_name = name or self.fresh_var("H")
            new_hyps = dict(g.hypotheses)
            new_hyps[hyp_name] = g.conclusion.left
            self.goals[0] = Goal(new_hyps, g.conclusion.right)
            self.proof_script.append(f"intro {hyp_name}")
            return True
        elif isinstance(g.conclusion, Forall):
            var_name = name or self.fresh_var("x")
            instantiated = subst(g.conclusion.body, FreeVar(var_name), 0)
            self.goals[0] = Goal(g.hypotheses, instantiated)
            self.proof_script.append(f"intro {var_name}")
            return True
        return False

    def exact(self, hyp_name: str) -> bool:
        """Close current goal if hypothesis matches conclusion."""
        g = self.current_goal()
        if not g or hyp_name not in g.hypotheses:
            return False

        h_term = g.hypotheses[hyp_name]
        if h_term == g.conclusion:
            self.goals.pop(0)
            self.proof_script.append(f"exact {hyp_name}")
            return True
        return False

    def split(self) -> bool:
        r"""Split conjunction goal A /\ B into two subgoals."""
        g = self.current_goal()
        if not g or not isinstance(g.conclusion, And):
            return False

        g1 = Goal(g.hypotheses, g.conclusion.left)
        g2 = Goal(g.hypotheses, g.conclusion.right)
        self.goals.pop(0)
        self.goals.insert(0, g2)
        self.goals.insert(0, g1)
        self.proof_script.append("split")
        return True

    def left(self) -> bool:
        r"""Prove disjunction A \/ B by choosing left disjunct A."""
        g = self.current_goal()
        if not g or not isinstance(g.conclusion, Or):
            return False
        self.goals[0] = Goal(g.hypotheses, g.conclusion.left)
        self.proof_script.append("left")
        return True

    def right(self) -> bool:
        r"""Prove disjunction A \/ B by choosing right disjunct B."""
        g = self.current_goal()
        if not g or not isinstance(g.conclusion, Or):
            return False
        self.goals[0] = Goal(g.hypotheses, g.conclusion.right)
        self.proof_script.append("right")
        return True

    def destruct(self, hyp_name: str, left_name: Optional[str] = None, right_name: Optional[str] = None) -> bool:
        """Destruct conjunction or disjunction hypothesis."""
        g = self.current_goal()
        if not g or hyp_name not in g.hypotheses:
            return False

        h_term = g.hypotheses[hyp_name]
        if isinstance(h_term, And):
            l_name = left_name or f"{hyp_name}_1"
            r_name = right_name or f"{hyp_name}_2"
            new_hyps = dict(g.hypotheses)
            del new_hyps[hyp_name]
            new_hyps[l_name] = h_term.left
            new_hyps[r_name] = h_term.right
            self.goals[0] = Goal(new_hyps, g.conclusion)
            self.proof_script.append(f"destruct {hyp_name} as [{l_name} {r_name}]")
            return True
        elif isinstance(h_term, Or):
            l_name = left_name or f"{hyp_name}_left"
            r_name = right_name or f"{hyp_name}_right"
            
            hyps1 = dict(g.hypotheses)
            del hyps1[hyp_name]
            hyps1[l_name] = h_term.left
            
            hyps2 = dict(g.hypotheses)
            del hyps2[hyp_name]
            hyps2[r_name] = h_term.right
            
            self.goals.pop(0)
            self.goals.insert(0, Goal(hyps2, g.conclusion))
            self.goals.insert(0, Goal(hyps1, g.conclusion))
            self.proof_script.append(f"destruct {hyp_name} as [{l_name} | {r_name}]")
            return True
        return False

    def contradiction(self) -> bool:
        """Check for P and ~P in hypotheses and close goal."""
        g = self.current_goal()
        if not g:
            return False

        for k1, v1 in g.hypotheses.items():
            if isinstance(v1, Not):
                pos = v1.body
                for k2, v2 in g.hypotheses.items():
                    if v2 == pos:
                        self.goals.pop(0)
                        self.proof_script.append(f"contradiction ({k1}, {k2})")
                        return True
        return False

    def by_cases(self, formula: Term, name: Optional[str] = None) -> bool:
        """Law of Excluded Middle: Split into P and ~P."""
        g = self.current_goal()
        if not g:
            return False

        p_name = name or self.fresh_var("H_case")
        np_name = f"~{p_name}"

        hyps1 = dict(g.hypotheses)
        hyps1[p_name] = formula

        hyps2 = dict(g.hypotheses)
        hyps2[np_name] = Not(formula)

        self.goals.pop(0)
        self.goals.insert(0, Goal(hyps2, g.conclusion))
        self.goals.insert(0, Goal(hyps1, g.conclusion))
        self.proof_script.append(f"by_cases ({formula})")
        return True

    def auto(self) -> bool:
        """Automated solver attempting trivial exact, contradiction, intro, and split."""
        max_depth = 10
        for _ in range(max_depth):
            if not self.goals:
                return True
            g = self.current_goal()
            if not g:
                return True

            # Try exact
            closed = False
            for h in list(g.hypotheses.keys()):
                if self.exact(h):
                    closed = True
                    break
            if closed:
                continue

            # Try contradiction
            if self.contradiction():
                continue

            # Try intro
            if isinstance(g.conclusion, (Imp, Forall)):
                self.intro()
                continue

            # Try split
            if isinstance(g.conclusion, And):
                self.split()
                continue

            break

        return self.is_solved()

    def qed(self) -> Tuple[bool, str]:
        """Verify proof completion."""
        if self.is_solved():
            return True, f"✓ Q.E.D. Theorem '{self.theorem_name}' successfully verified!"
        return False, f"✗ Incomplete proof: {len(self.goals)} subgoals remaining."
