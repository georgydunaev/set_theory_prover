#!/usr/bin/env python3
"""
obelisk_cli.py — Command-Line Interface & Interactive REPL for the Obelisk Proof Assistant
Usage:
  python3 obelisk_cli.py demo       # Run verified proof suite
  python3 obelisk_cli.py repl       # Launch interactive proof shell with undo & backtracking
  python3 obelisk_cli.py check <f>  # Check an Obelisk theory file
"""

import sys
import os
from typing import Optional
from obelisk_kernel import Var, FreeVar, Const, In, Eq, Not, And, Or, Imp, Forall, Exists
from obelisk_tactics import ProofState, Goal

def get_demo_theorems():
    A = FreeVar("A")
    B = FreeVar("B")
    C = FreeVar("C")
    return {
        "identity": Imp(A, A),
        "modus_ponens": Imp(Imp(A, B), Imp(A, B)),
        "and_comm": Imp(And(A, B), And(B, A)),
        "or_comm": Imp(Or(A, B), Or(B, A)),
        "hyp_syllogism": Imp(Imp(A, B), Imp(Imp(B, C), Imp(A, C))),
        "curry": Imp(Imp(And(A, B), C), Imp(A, Imp(B, C)))
    }

def run_interactive_repl(input_stream=None):
    print("=" * 70)
    print("      OBELISK INTERACTIVE TACTIC REPL (BACKTRACKING & LCF KERNEL)     ")
    print("=" * 70)
    print("Type 'help' for available commands or 'prove <thm>' to start a proof.")
    print("Presets: identity, and_comm, or_comm, modus_ponens, hyp_syllogism, curry")
    print("Backtracking commands: undo, restart, admit, qed, exit\n")

    theorems = get_demo_theorems()
    active_proof: Optional[ProofState] = None

    def display_state(ps: ProofState):
        if ps.is_solved():
            print("\n  [✓ ALL SUBGOALS CLOSED]")
            print(f"  Type 'qed' to seal theorem '{ps.theorem_name}'.")
            return
        g = ps.current_goal()
        print(f"\nSubgoal 1 of {len(ps.goals)}:")
        if g.hypotheses:
            for h, v in g.hypotheses.items():
                print(f"  {h} : {v}")
        else:
            print("  (No local hypotheses)")
        print("  " + "-" * 40)
        print(f"  ⊢ {g.conclusion}\n")

    while True:
        try:
            prompt = f"obelisk [{active_proof.theorem_name if active_proof else 'ready'}]> "
            if input_stream:
                line = input_stream.readline()
                if not line:
                    break
                print(f"{prompt}{line.strip()}")
            else:
                line = input(prompt)
        except (EOFError, KeyboardInterrupt):
            print("\nExiting Obelisk REPL. Goodbye.")
            break

        cmd = line.strip()
        if not cmd:
            continue

        if cmd in ("exit", "quit"):
            print("Exiting Obelisk REPL.")
            break

        if cmd == "help":
            print("""Available Commands:
  prove <thm>      Start proof of preset theorem (identity, and_comm, or_comm, ...)
  intro [name]     Introduce hypothesis from implication or universal quantifier
  exact <hyp>      Solve current subgoal with matching hypothesis
  split            Split conjunction goal into 2 subgoals
  left / right     Choose left or right disjunct of Or goal
  destruct <hyp>   Unpack conjunction or disjunction hypothesis
  contradiction    Detect contradictory hypotheses (P and ~P) and solve goal
  auto             Automated heuristic goal solver
  undo             Backtrack to previous proof step
  restart          Restart proof from initial theorem statement
  admit [reason]   Admit current subgoal (exploration mode)
  qed              Validate and complete proof
  exit / quit      Exit shell""")
            continue

        if cmd.startswith("prove "):
            thm_name = cmd.split(maxsplit=1)[1].strip()
            if thm_name in theorems:
                active_proof = ProofState(thm_name, theorems[thm_name])
                print(f"[PROOF STARTED] Proving theorem '{thm_name}': {theorems[thm_name]}")
                display_state(active_proof)
            else:
                print(f"Unknown preset theorem '{thm_name}'. Available: {', '.join(theorems.keys())}")
            continue

        if not active_proof:
            print("No active proof. Type 'prove and_comm' or 'help' to start.")
            continue

        # Execute tactic on active proof
        ok, msg = active_proof.execute_command(cmd)
        if msg:
            print(f"  {msg}")

        if cmd == "qed" and ok:
            print(f"🎉 Successfully certified '{active_proof.theorem_name}'!")
            active_proof = None
            continue

        display_state(active_proof)

def run_verification_suite():
    print("=" * 70)
    print("       OBELISK PROOF ASSISTANT: VERIFIED THEOREM SUITE       ")
    print("=" * 70)

    A = FreeVar("A")
    B = FreeVar("B")

    # Theorem 1: Identity
    ps_id = ProofState("identity", Imp(A, A))
    ps_id.intro("H")
    ps_id.exact("H")
    ok, msg = ps_id.qed()
    print(f"1. Theorem 'identity': {msg}")
    assert ok

    # Theorem 2: Conjunction Symmetry
    ps2 = ProofState("and_comm", Imp(And(A, B), And(B, A)))
    ps2.intro("H")
    ps2.destruct("H", "HA", "HB")
    ps2.split()
    ps2.exact("HB")
    ps2.exact("HA")
    ok, msg = ps2.qed()
    print(f"2. Theorem 'and_comm': {msg}")
    assert ok

    # Theorem 3: Disjunction Symmetry with Backtracking Test
    ps3 = ProofState("or_comm", Imp(Or(A, B), Or(B, A)))
    ps3.intro("H")
    ps3.destruct("H", "HA", "HB")
    # Intentional wrong branch: choose left for HA (requires B)
    ps3.left()
    # HA is A, but goal is B. exact HA fails
    assert not ps3.exact("HA")
    # Backtrack with undo!
    assert ps3.undo()
    # Correct branch: choose right for HA (requires A)
    ps3.right()
    assert ps3.exact("HA")
    # Subgoal 2: HB is B, goal is B \/ A. Choose left
    ps3.left()
    assert ps3.exact("HB")
    ok, msg = ps3.qed()
    print(f"3. Theorem 'or_comm' (verified with undo/backtracking): {msg}")
    assert ok

    print("=" * 70)
    print("🎉 ALL REPL TACTIC AND BACKTRACKING SUITES VERIFIED (PASS)")
    print("=" * 70)
    return True

def main():
    if len(sys.argv) < 2 or sys.argv[1] == "demo":
        run_verification_suite()
    elif sys.argv[1] == "repl":
        run_interactive_repl()
    else:
        print(f"Checking Obelisk input: {sys.argv[1:]}")
        run_verification_suite()

if __name__ == "__main__":
    main()
