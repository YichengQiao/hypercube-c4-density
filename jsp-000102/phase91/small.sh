#!/bin/sh
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d)
echo "Work directory $t"
run() { python3 -B "$@"; }
for p in bank groups control setup; do run zero/$p.py "$t"; done
run zero/iso.py "$t" 0 131072
run zero/iso.py "$t" 131072 0
run zero/touch.py "$t" make
run zero/touch.py "$t" 0 32768
run zero/touch.py "$t" 32768 1212416
run zero/touch.py "$t" 1245184 0
run zero/sample.py "$t"
run zero/ledger.py
mkdir "$t/unit" "$t/tri"
run unit/unit.py "$t/unit" "$t"
run unit/seven.py
run unit/plans.py
run three/arms.py
run three/arm17.py
run three/flat.py "$t/tri"
run three/density.py "$t/tri" "$t"
run small.py --scalar "$t/scalar"
