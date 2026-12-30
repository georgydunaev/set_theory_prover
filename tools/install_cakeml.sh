#!/usr/bin/env bash
# Installs the CakeML compiler that the tests and program/experiments/cakeml use: the prebuilt release, checked against
# the sum below, linked with gcc.
#   bash tools/install_cakeml.sh        (another place than the default: CAKEML_DIR=DIRECTORY, for the tests too)
# What the release is and what it is trusted for: program/experiments/cakeml/cakeml.dev.md.
set -euo pipefail
VERSION=v3757
SHA256=df51c96c5e09bcb1d5940339565926a26dee82a182a31f59c2804c76eced92fa
URL="https://github.com/CakeML/cakeml/releases/download/${VERSION}/cake-x64.tar.gz"
DIR="${CAKEML_DIR:-/botworkspace/installed/cakeml/${VERSION}/cake-x64}"

if [ -x "${DIR}/cake" ]; then echo "installed already: ${DIR}/cake"; exit 0; fi
if [ -e "${DIR}" ]; then echo "${DIR} exists, without the program cake: remove it first" >&2; exit 1; fi
mkdir -p "$(dirname "${DIR}")"
work="$(mktemp -d "$(dirname "${DIR}")/install.XXXXXX")"
trap 'rm -rf "${work}"' EXIT
curl -fsSL --retry 3 -o "${work}/cake.tar.gz" "${URL}"
echo "${SHA256}  ${work}/cake.tar.gz" | sha256sum -c - >/dev/null || { echo "wrong checksum: ${URL}" >&2; exit 1; }
tar -xzf "${work}/cake.tar.gz" -C "${work}"
# -DEVAL as in the Makefile of the release
gcc -O2 "${work}/cake-x64/cake.S" "${work}/cake-x64/basis_ffi.c" -DEVAL -o "${work}/cake-x64/cake" -lm
printf '%s\n' "${URL}" "sha256 ${SHA256}" > "${work}/cake-x64/ORIGIN.txt"
mv "${work}/cake-x64" "${DIR}"
"${DIR}/cake" --version
echo "installed: ${DIR}/cake"
