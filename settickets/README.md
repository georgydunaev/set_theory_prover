# Settickets (offline fallback)

GitLab on bot0008 (http://host.docker.internal:8929) was unreachable
(HTTP 000000 / connection refused) at the time of this work, so the
project could not be registered there and no MRs/issues could be created
through the server.

Per instructions, tickets are tracked the old-fashioned way: one `.txt`
file per ticket in this `settickets/` folder.

Working branch: `bot0001` (created from `main`, has NOT been pushed to
any remote). `main` was NOT touched.

Source of truth for tickets: `grep -rin todo/fixme/wip` over the active
(`program/`, non-DEPRECATED) source. DEPRECATED/ items were deliberately
excluded.

Related: `uncertain_bugs/` contains bugs I found but am NOT sure about
— review before touching. `run_afterwards.sh` is a script for you to
run later (it tries to push `bot0001` to GitLab when the server comes
back).
