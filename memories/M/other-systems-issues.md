---
name: "#60 and #64 for the other systems (finished)"
description: State of labels and variable names outside MKTD1A; what is left of #60
---
- Finished 2026-12-28 on main: PR 79, 88 (repair of main, labels on the MKTD2 and MKTDS pages) and 90 (names like \Gamma_1 in the term language of .mktd3 files). #64 is closed.
- #60 is open only for more MKTD1A labels (its point 4), after #38 and #7.
- Decided by Claude: the proof expressions of .mktd3 files do not take such names, because a backslash begins a sign there (\Pi is forall). See systems/display-names in decisions.txt.
- MinimalSystemPages.publish_labelled takes a list of labels. Printers mark names with MarkedNames.mark, the pages replace them (DisplayedNames).
