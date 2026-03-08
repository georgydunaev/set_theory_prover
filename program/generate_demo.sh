#!/bin/bash
ddaatt=$(date '+%Y-%m-%d')
# %H:%M:%S
QWSAQ="Proof Assistant Demo(Georgy Dunaev, ${ddaatt})"
rlwrap polyc newchecker.ML
./a.out | aha --black --title "Demo" -w > htmloutput.html
wkhtmltopdf htmloutput.html "pdfoutput.pdf"
# wkhtmltopdf output.html "${QWSAQ}.pdf"
# NO cp htmloutput.html ../../georgydunaev.github.io/htmloutput.html
# NO cp pdfoutput.pdf ../../georgydunaev.github.io/pdfoutput.pdf
# NO cp output.html ../../georgydunaev.github.io/index000.html
