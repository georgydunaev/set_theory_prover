#!/bin/bash
ddaatt=$(date '+%Y-%m-%d')
# %H:%M:%S
QWSAQ="Proof Assistant Demo(Georgy Dunaev, ${ddaatt})"
rlwrap polyc newchecker.ML
./a.out | aha --black --title "Demo" -w > output.html
wkhtmltopdf output.html "${QWSAQ}.pdf"
