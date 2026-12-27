"""The parts of the site's sections, in display order: mathematics, then ZFCT, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3, BASE, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, Metamath.
The same list is `parts` in program/mktd1/site/glossary_page.ML.

A document belongs to exactly one part (docs/want/PRESENTATION_RULES.md, "One document, one part").
The key is the name of the folder docs/explain/papers/<key>/, of the pages glossary/<key>.html and
decisions/<key>.html, and of the tag in docs/reference/glossary.txt and docs/decided/decisions.txt."""

MATH = "math"
SECTIONS = [(MATH, "Mathematics"), ("zfct", "ZFCT"), ("nbgt", "NBGT"),
            ("mktds", "MKTDS"), ("mktd1", "MKTD1A"), ("mktd2", "MKTD2"), ("mktd3", "MKTD3"), ("base", "BASE"),
            ("rocq", "ROCQ"), ("lean3", "LEAN3"), ("lean4", "LEAN4"), ("hott", "HoTT"), ("dihott", "DIHoTT"), ("antt", "AnTT"), ("hiobtt", "HiObTT"), ("cuagda", "CuAgda"), ("simplextt", "SimplexTT"),
            ("isabelle", "ISABELLE"),
            ("metamath", "Metamath")]
TITLE = dict(SECTIONS)
# The decisions have one part more, decisions/systems.html: what holds for several systems (`decision_parts` there).
DECISION_SECTIONS = [SECTIONS[0], ("systems", "All systems"), *SECTIONS[1:]]

# The LaTeX macro of each system (docs/explain/papers/common.tex). ZFCT, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath, theories
# without a pedestal, are not among them: a paper of a system may compare the system with them. \MKT is the name of a theory, not of a system.
MACRO = {"nbgt": r"\NBGT", "base": r"\BASE", "mktds": r"\MKTDS", "mktd1": r"\MKTDone", "mktd2": r"\MKTDtwo",
         "mktd3": r"\MKTDthree"}
