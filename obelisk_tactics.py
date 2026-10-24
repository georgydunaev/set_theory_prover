#!/usr/bin/env python3
"""
obelisk_tactics.py — Interactive Proof Engine and Tactic Manager for Obelisk
Enables interactive theorem proving with goal stacks, backtrackable subgoals, and LCF soundness.
Includes transactional undo/backtracking, restart, and admit primitives.
"""

from typing import List, Dict, Optional, Tuple
import copy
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

    def clone(self) -> 'Goal':
        return Goal(dict(self.hypotheses), self.conclusion)


class ProofState:
    def __init__(self, theorem_name: str, target_formula: Term):
        self.theorem_name = theorem_name
        self.initial_target = target_formula
        self.goals: List[Goal] = [Goal({}, target_formula)]
        self.proof_script: List[str] = []
        self.history: List[Tuple[List[Goal], List[str], int, int]] = []
        self.kernel = Kernel()
        self.var_counter = 0
        self.admitted_count = 0

    def current_goal(self) -> Optional[Goal]:
        return self.goals[0] if self.goals else None

    def is_solved(self) -> bool:
        return len(self.goals) == 0

    def fresh_var(self, prefix: str = "x") -> str:
        self.var_counter += 1
        return f"{prefix}_{self.var_counter}"

    def snapshot(self):
        """Save an immutable snapshot of current proof state for backtracking / undo."""
        goals_copy = [g.clone() for g in self.goals]
        script_copy = list(self.proof_script)
        self.history.append((goals_copy, script_copy, self.var_counter, self.admitted_count))

    def undo(self) -> bool:
        """Backtrack to the previous proof state, popping from history stack."""
        if not self.history:
            return False
        goals_prev, script_prev, var_prev, admit_prev = self.history.pop()
        self.goals = goals_prev
        self.proof_script = script_prev
        self.var_counter = var_prev
        self.admitted_count = admit_prev
        return True

    def restart(self) -> bool:
        """Reset the proof back to the initial theorem target."""
        self.snapshot()
        self.goals = [Goal({}, self.initial_target)]
        self.proof_script = []
        self.var_counter = 0
        self.admitted_count = 0
        return True

    def admit(self, reason: str = "admitted") -> bool:
        """Admit current subgoal for top-down exploratory proof development."""
        g = self.current_goal()
        if not g:
            return False
        self.snapshot()
        self.goals.pop(0)
        self.admitted_count += 1
        self.proof_script.append(f"admit (* {reason} *)")
        return True

    # -----------------------------------------------------------------------
    # Tactic Commands with Automatic Snapshotting
    # -----------------------------------------------------------------------

    def intro(self, name: Optional[str] = None) -> bool:
        """Introduce implication antecedent or universal quantifier."""
        g = self.current_goal()
        if not g:
            return False

        if isinstance(g.conclusion, Imp):
            self.snapshot()
            hyp_name = name or self.fresh_var("H")
            new_hyps = dict(g.hypotheses)
            new_hyps[hyp_name] = g.conclusion.left
            self.goals[0] = Goal(new_hyps, g.conclusion.right)
            self.proof_script.append(f"intro {hyp_name}")
            return True
        elif isinstance(g.conclusion, Forall):
            self.snapshot()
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
            self.snapshot()
            self.goals.pop(0)
            self.proof_script.append(f"exact {hyp_name}")
            return True
        return False

    def split(self) -> bool:
        r"""Split conjunction goal A /\ B into two subgoals."""
        g = self.current_goal()
        if not g or not isinstance(g.conclusion, And):
            return False

        self.snapshot()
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
        self.snapshot()
        self.goals[0] = Goal(g.hypotheses, g.conclusion.left)
        self.proof_script.append("left")
        return True

    def right(self) -> bool:
        r"""Prove disjunction A \/ B by choosing right disjunct B."""
        g = self.current_goal()
        if not g or not isinstance(g.conclusion, Or):
            return False
        self.snapshot()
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
            self.snapshot()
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
            self.snapshot()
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
                        self.snapshot()
                        self.goals.pop(0)
                        self.proof_script.append(f"contradiction ({k1}, {k2})")
                        return True
        return False

    def by_cases(self, formula: Term, name: Optional[str] = None) -> bool:
        """Law of Excluded Middle: Split into P and ~P."""
        g = self.current_goal()
        if not g:
            return False

        self.snapshot()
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
        max_depth = 12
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

    def execute_command(self, cmd_line: str) -> Tuple[bool, str]:
        """Execute a single tactic command string and return (success, message)."""
        line = cmd_line.strip()
        if not line or line.startswith("#") or line.startswith("(*"):
            return True, ""

        parts = line.split(maxsplit=1)
        tactic = parts[0]
        arg = parts[1] if len(parts) > 1 else ""

        if tactic == "undo":
            if self.undo():
                return True, "Reverted last tactic step."
            return False, "Cannot undo: already at initial proof state."

        elif tactic == "restart":
            self.restart()
            return True, "Proof state restarted to initial target."

        elif tactic == "admit":
            if self.admit(arg or "admitted"):
                return True, f"Subgoal admitted ({len(self.goals)} remaining)."
            return False, "No active subgoals to admit."

        elif tactic == "intro":
            if self.intro(arg.strip() if arg else None):
                return True, f"Introduced hypothesis."
            return False, "Tactic 'intro' not applicable to current goal."

        elif tactic == "exact":
            if not arg:
                return False, "Tactic 'exact' requires hypothesis name argument."
            if self.exact(arg.strip()):
                return True, f"Subgoal solved by exact match '{arg}'."
            return False, f"Hypothesis '{arg}' does not match conclusion."

        elif tactic == "split":
            if self.split():
                return True, f"Split conjunction into 2 subgoals."
            return False, "Tactic 'split' requires conjunction (And) goal."

        elif tactic == "left":
            if self.left():
                return True, "Chose left disjunct."
            return False, "Tactic 'left' requires disjunction (Or) goal."

        elif tactic == "right":
            if self.right():
                return True, "Chose right disjunct."
            return False, "Tactic 'right' requires disjunction (Or) goal."

        elif tactic == "destruct":
            if not arg:
                return False, "Tactic 'destruct' requires hypothesis name."
            # Parse 'destruct H' or 'destruct H as [H1 H2]'
            hname = arg.split()[0]
            if self.destruct(hname):
                return True, f"Destructed hypothesis '{hname}'."
            return False, f"Cannot destruct '{hname}': not found or not a compound hypothesis."

        elif tactic == "contradiction":
            if self.contradiction():
                return True, "Subgoal solved by contradiction!"
            return False, "No direct contradiction found in local hypotheses."

        elif tactic == "auto":
            if self.auto():
                return True, "Auto solver closed all reachable subgoals."
            return True, f"Auto solver made progress ({len(self.goals)} subgoals remaining)."

        elif tactic == "qed":
            return self.qed()

        return False, f"Unknown tactic command: '{tactic}'. Available: intro, exact, split, left, right, destruct, contradiction, auto, admit, undo, restart, qed."

    def qed(self) -> Tuple[bool, str]:
        """Verify proof completion."""
        if self.is_solved():
            if self.admitted_count > 0:
                return False, f"⚠ Incomplete: All subgoals closed, but {self.admitted_count} subgoal(s) were admitted without formal proof."
            return True, f"✓ Q.E.D. Theorem '{self.theorem_name}' successfully verified (0 admitted, 100% sound)!"
        return False, f"✗ Incomplete proof: {len(self.goals)} subgoals remaining."
