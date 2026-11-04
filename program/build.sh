#!/bin/bash
set -e
mkdir -p ../../obeliskproofassistant.github.io/generated
poly -q --use html_generator.ML
