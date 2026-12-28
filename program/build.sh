#!/bin/bash
# Run the page generators of MKTD1A and MKTD2 without the pedestal-pass gate (development; MKTD3 is printed in two stages: bash tools/export_site.sh --only MKTD3; the site export is tools/export_site.sh).
set -e
poly -q --use mktd1/site/MKTD1A_html_generator.ML </dev/null
poly -q --use mktd2/site/MKTD2_html_generator.ML </dev/null
