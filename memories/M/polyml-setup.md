---
name: Poly/ML setup and check baseline
description: How to install Poly/ML in the cloud container and what the gate reports on main
---
- Install (worked 2026-12-28, Ubuntu 24.04, root): `apt-get update && apt-get install -y polyml libpolyml-dev` gives Poly/ML 5.7.1. libpolyml-dev is needed: without it `polyc` fails to link (cannot find -lpolyml).
- 5.7.1 is enough: the full MKTD1A library (step 6 of --full) loads and passes in about 80 s here.
- Since PR 66 (merged 2026-12-28, main 983d53c) `bash tools/verify_pedestals.sh` can end in ALL PASSED here (71 of 71 steps on the PR's commit, about 14 min). Any failure is new: investigate it.
- Branches without PR 66 still fail steps 0b (document paths) and 5j (only test_publish_pages); merge main to get the fix.
- The 21 slow tests of --full succeed on c157b9a (Rocq and CakeML tests are skipped: compilers not installed). First baseline: /mnt/project-files/baseline/checks-baseline-2026-12-28.md
- 2026-12-28: Morty approved a setup script for the cloud environment that installs both packages. Not yet seen working in a fresh session; if `poly` is missing, run the install command.
