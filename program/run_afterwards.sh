#!/bin/bash
# Run the three page generators without the kernel-pass gate (development; the site export is tools/export_site.sh).
set -e
poly -q --use site/MKTD1_html_generator.ML </dev/null
poly -q --use site/MKTD3_html_generator.ML </dev/null
poly -q --use site/MKTD2_html_generator.ML </dev/null
