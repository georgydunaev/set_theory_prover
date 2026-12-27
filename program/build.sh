#!/bin/bash
# Run the three page generators without the pedestal-pass gate (development; the site export is tools/export_site.sh).
set -e
poly -q --use mktd1/site/MKTD1A_html_generator.ML </dev/null
poly -q --use mktd3/site/MKTD3_html_generator.ML </dev/null
poly -q --use mktd2/site/MKTD2_html_generator.ML </dev/null
