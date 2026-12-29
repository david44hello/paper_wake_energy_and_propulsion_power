#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then
  exec python3 -B scripts/audit.py --test
fi
python3 -B scripts/audit.py --scan
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  if [[ -L .lake/packages ]]; then
    echo 'The linked dependency pool is missing Mathlib.olean' >&2
    exit 1
  fi
  lake exe cache get
fi
lake --no-cache build
python3 -B scripts/audit.py
