"""The parts of the site's sections: mathematics, the five systems, and the theories ZFCT, ROCQ and LEAN, in display order.

A document belongs to exactly one part (docs/want/PRESENTATION_RULES.md, "One document, one part").
The key is the name of the folder docs/explain/papers/<key>/, of the pages glossary/<key>.html and
decisions/<key>.html, and of the tag in docs/reference/glossary.txt and docs/decided/decisions.txt."""

MATH = "math"
SECTIONS = [(MATH, "Mathematics"), ("nbgt", "NBGT"), ("base", "BASE"),
            ("mktd1", "MKTD1"), ("mktd2", "MKTD2"), ("mktd3", "MKTD3"), ("zfct", "ZFCT"),
            ("rocq", "ROCQ"), ("lean", "LEAN")]
TITLE = dict(SECTIONS)

# The LaTeX macro of each system (docs/explain/papers/common.tex). ZFCT, ROCQ and LEAN, theories
# without a kernel, are not among them: a paper of a system may compare the system with them. \MKT is the name of a theory, not of a system.
MACRO = {"nbgt": r"\NBGT", "base": r"\BASE", "mktd1": r"\MKTDone", "mktd2": r"\MKTDtwo",
         "mktd3": r"\MKTDthree"}
