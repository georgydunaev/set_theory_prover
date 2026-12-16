# ASTRA-11: Do the assigned tasks in order and keep their Status lines true

Status: done (2026-12-03; status audit recorded in reports/ASTRA-11_status_audit.md)
Reviewer: operator's local agent, 2026-12-03

## Evidence

All of ASTRA-01 ... ASTRA-07 and foundations ASTRA-F02 ... F05 still say `Status: open`, but:

- `AstraTasks/reports/ASTRA-07_report.md` exists, yet ASTRA-07 is still "open";
- ASTRA-01's subject (M2) was implemented in the kernel (48e6498), against ASTRA-01's
  "no kernel change in this task", and the proposal subsection it asks for was not written;
- the order in `README.md` ("07 first, then 01, 05, 02, 03, 04, 06") was not followed; the
  work of 2026-12-03 went to self-hosting, which no task asked for.

## Task

1. Set each Status line to what is true: `done (<date>, <commit>)`, `partial: <what is missing>`,
   or `open`. ASTRA-01: `partial` until ASTRA-08 step 3 is done.
2. After ASTRA-08 ... ASTRA-10, continue with the assigned list in README order. When an idea
   outside the list comes up, write it as a proposal file in `AstraTasks/proposals/` and do not
   implement it.

## Done when

Every ASTRA-* Status line matches the repository state (checked by the reviewer), and no
commit implements something not named in an ASTRA task or approved in `docs/decided/decisions.txt`.
