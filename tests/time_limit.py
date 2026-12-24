"""The time limit of a program that a test starts.

[WHY] A limit only stops a program that hangs. Under 100 s, other work on the machine makes a
correct program fail (#8521). check_gate_coverage.py refuses smaller numbers.
"""
SECONDS = 100
