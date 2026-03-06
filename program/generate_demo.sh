#!/bin/bash
ddaatt=$(date '+%Y-%m-%d')
# %H:%M:%S
QWSAQ="Proof Assistant Demo(Georgy Dunaev, ${ddaatt})"
rlwrap polyc newchecker.ML
./a.out | aha --black --title "Demo" -w > htmloutput.html
wkhtmltopdf htmloutput.html "pdfoutput.pdf"
# wkhtmltopdf output.html "${QWSAQ}.pdf"
cp htmloutput.html ../../georgydunaev.github.io/htmloutput.html
#cp output.html ../../georgydunaev.github.io/index000.html
