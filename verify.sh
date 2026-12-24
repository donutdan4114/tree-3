#!/bin/sh
set -eu
cd "$(dirname "$0")"
. ./env.sh
mkdir -p work
lean --version
lake build TreeThree > work/build-verified.log 2>&1 || {
  tail -60 work/build-verified.log >&2
  exit 1
}
tail -1 work/build-verified.log
lake env lean Check.lean > work/audit.log 2>&1 || {
  cat work/audit.log
  exit 1
}
cat work/audit.log
python3 - <<'PY'
from pathlib import Path
import re
log = Path('work/audit.log').read_text()
names = re.findall(r"^#print axioms (\S+)$", Path('Check.lean').read_text(), re.M)
if not names or len(set(names)) != len(names):
    raise SystemExit('Check.lean needs a nonempty list of distinct axiom checks')
for name in names:
    # Lean uses a distinct sentence when the dependency set is empty.
    prefix = re.escape("'" + name + "' ")
    reports = re.findall("^" + prefix +
        r"(does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", log, re.M)
    if len(reports) != 1:
        raise SystemExit(f'Expected exactly one axiom report for {name}')
    sentence, labels = reports[0]
    if sentence == 'does not depend on any axioms':
        continue
    if {x.strip() for x in labels.split(',')} - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(f'Unexpected or missing axiom report for {name}')
print(f'Passed {len(names)} axiom checks.')
PY
lake env lean CheckWeak.lean > work/weak-review.log 2>&1 || {
  cat work/weak-review.log
  exit 1
}
cat work/weak-review.log
for name in exactWeakThree adjacentSizes; do
  grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" work/weak-review.log
done
python3 check_opening.py
python3 check_spine.py
python3 check_band.py
