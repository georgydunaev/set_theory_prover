---
name: Article texts (issues #17, #18, #15, #95)
description: State and method of the work in texts/; read before continuing it
---
- State 2026-12-29 18:20 UTC. Closed: #17, #93, #94, #95.
- FIRST look at main and the newest branches: another project of the same GitHub account works on #15, #18, #19 too, and has done parts twice in parallel with us.
- #15 open. Merged by us: maximal atlas, tangent vectors, vector fields, integral curves (PR 178, 181, 193), geodesics and exponential map in a chart, normal coordinates (PR 197). Main also has, from the other project: parallel transport in a chart and on a manifold, geodesics on a manifold, constant speed, law of the Christoffel symbols. Seen as left at 12:18 UTC, check again: derivations, tangent bundle, Lie bracket, examples of 1.2, exponential map on a manifold, later chapters.
- #18 open. Merged by us: PR 179, 181, 196. The other project added more (Baire, power series of the resolvent and others). Compare the issue with main before choosing a part.
- Unmerged: branch claude/project-thread-pj78xn, commit 393b0868, one file, smooth_family.obt in texts/analysis (47 blocks, 0 problems, the folder check and tests not run). DO NOT merge the branch: main has another file with the same name and nearly the same content. Possibly new is only its last section (back_map, transport_inverse, tame_transport): the transport map of linear_transport.obt is linear and has an inverse. Next step if wanted: put that section, which needs only linear_transport.obt and AllUniqueChoice, in a new file, such as transport_inverse.obt in texts/analysis, on a branch from main. Otherwise drop the branch.
- The lecture notes could not be opened while these texts were written, so the newer statements carry no numbers of the notes; they still have to be compared. New files get a row in docs/reference/formalised.tsv.
- Next in the group: #19, #20 (see [issue-groups.md](issue-groups.md)).
- Generator scripts (shorthand -> .obt, ring and vector identities, clash.py for double names) and all sources: /mnt/project-files/texts-tools/ (src/ inside). Not in the repository.
- Method: when the checker "gives up after 100000 steps", add small named `refl` lemmas for one unfolding each and chain them, state steps for abstract spaces and single numbers, unpack bundled premises with projection lemmas, and compare function with function (both `fn`). For structures built by recursion, put the data in one pair and compare it once (hilbert_coordinates.obt, next_data). A family passed as an argument must be written `(a. (F K a))`. Two files used together must not declare the same name.
- Differential equations are stated by estimates for all s <= t with |X(t)-X(s)-(t-s)A(s)| <= C(t-s)^2, not by derivatives; path_derivative.obt translates.
- C^k is stated on a set W (open where needed). A smooth map between manifolds is stated by local total maps, because partial maps need not extend without choice.
- Check: `python3 tools/check_texts.py <folder>` (seconds), and tests/test_file_syntaxes.py, test_prose_quotation.py, test_type_sections.py. verify_pedestals.sh does not check texts/.
