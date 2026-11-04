#!/bin/bash
set -e
mkdir -p ../../obeliskproofassistant.github.io/generated/sections
poly -q --use html_generator.ML
poly -q --use nbg_html_generator.ML
