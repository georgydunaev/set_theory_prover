#!/bin/bash
# Run the three page generators without the kernel-pass gate (development; the site export is tools/export_site.sh).
set -e
poly -q --use MKTD1_html_generator.ML </dev/null
poly -q --use MKTD3_html_generator.ML </dev/null
poly -q --use MKTD2_html_generator.ML </dev/null
