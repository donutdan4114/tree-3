#!/bin/sh
# Run after the main build. An existing pinned ZIP can be passed as argument.
set -eu
cd "$(dirname "$0")/.."
root=$PWD
. ./env.sh
mkdir -p work
zipfile=${1:-"$root/work/TREE3-Lean-Verification.zip"}
if [ "$#" -eq 0 ] && [ ! -f "$zipfile" ]; then
  curl -fLsS 'https://tree3-bounds.ryansim92.chatgpt.site/downloads/TREE3-Lean-Verification.zip' -o "$zipfile"
fi
scratch=$(mktemp -d "$root/work/treebounds.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
python3 - "$zipfile" "$scratch" <<'PY'
from hashlib import sha256
import json, pathlib, sys, zipfile
archive = pathlib.Path(sys.argv[1])
dest = pathlib.Path(sys.argv[2])
want = 'aef2b30e91d6dee0c271a6255770892e3c36225a5a72841b2ae7f3345ec137a3'
if sha256(archive.read_bytes()).hexdigest() != want:
    sys.exit('Archive changed. Supply the pinned 20 December 2026 ZIP as argument.')
print('TreeBounds SHA-256', want)
with zipfile.ZipFile(archive) as z:
    z.extractall(dest)
def revisions(folder):
    return {p['name']:p['rev'] for p in json.loads((folder/'lake-manifest.json').read_text())['packages']}
if revisions(pathlib.Path('.')) != revisions(dest/'TREE3Lean'):
    sys.exit('Package revisions differ. Review before sharing built libraries.')
PY
lake build TreeThree.ScoreRun TreeThree.VectorWidth TreeThree.NestWidth TreeThree.TaxLeapFinal TreeThree.ShiftTax > "$scratch/local-build.log" 2>&1 || {
  tail -40 "$scratch/local-build.log" >&2
  exit 1
}
cd "$scratch/TREE3Lean"
mkdir -p .lake
ln -s "$root/.lake/packages" .lake/packages
lake build TreeBounds > "$scratch/library-build.log" 2>&1 || {
  tail -40 "$scratch/library-build.log" >&2
  exit 1
}
lean --version
export LEAN_PATH="$PWD:$root/.lake/build/lib/lean:${LEAN_PATH:-}"
for name in Fourth Surplus Ladder Cascade Compare Transfer Reverse Linked Carrier Sharper CombClock NestedClock Diagonal Fusion Direct ScoreCost Compact Square Refined Normalize Trim TrimSeed CubeLine CubeIndex CubeCost CubeBuild CubeEngine Fresh Iteration Prefix GraftClock VectorClock RapidSeed ShiftClock NestClock; do
  cp "$root/comparison/$name.lean" .
  lake env lean -o "$name.olean" "$name.lean" >> "$scratch/check.log" 2>&1 || {
    cat "$scratch/check.log" >&2
    exit 1
  }
done
cat "$scratch/check.log"
python3 - "$scratch/check.log" <<'PY'
from pathlib import Path
import sys
s = Path(sys.argv[1]).read_text()
if 'warning:' in s or 'error:' in s:
    sys.exit('Unexpected Lean diagnostic.')
names = {'NestClock':'funds pos oldCap possible improves early previous lower lowerGap interval separation',
         'RapidSeed':'seed turnPos turnGap strictLimit strictCut tight universal reduction strict',
         'ShiftClock':'combine gap interval separation',
         'VectorClock':'funds pos oldCap possible improves early lower lowerGap interval separation',
         'GraftClock':'funds pos oldCap possible compact improves early lower lowerGap interval separation',
         'Prefix':'funds oldCap possible early lower lowerGap interval separation',
         'Iteration':'cover uniform paper fixed',
         'Trim':'turnGap strictLimit strictCut tight universal reduction',
         'TrimSeed':'barrier sharp reach seed turnGap strictLimit strictCut tight universal reduction twice strictCeiling',
         'Cube':'read decode entry faster input warm cover build cube pay strict successor',
         'Fresh':'possible early lowerGap full uniform paper paid paidAgain bounds ceilingGap upperGap three interval separation',
         'Normalize':'blockChoice squareChoice finite lower upper before squeeze after agrees agreesSquare reversal crossings',
         'Fourth':'opening large affordable', 'Ladder':'opening large',
         'Surplus':'strong bound', 'Cascade':'strong half outruns',
         'Compare':'comparison atInput', 'Reverse':'le', 'Transfer':'reflect legal le',
         'Linked':'colours oneColour weakThree rowCount interval direct',
         'LocalCarrier':'map',
         'Sharper':'prepaid family short comparison upper spread',
         'CombClock':'block linear doubleOmega strict_gain',
         'Diagonal':'Engine.simulation stepBound gap strict simulation pay',
         'Fusion':'cost possible gap early improves lift bound drop indices comparison interval',
         'Direct':'shift atInput manuscript extra',
         'NestedClock':'square strict_gain',
         'ScoreCost':'ackCost diagonal',
         'Compact':'family strictCut gap comparison available tight universal',
         'Square':'strict successor pay input',
         'Refined':'possible early lowerGap full uniform paper paid bounds ceilingGap upperGap interval separation'}
for group, theorems in names.items():
    for theorem in theorems.split():
        line = f"'TreeBounds.{group}.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if s.splitlines().count(line) != 1:
            sys.exit('Missing or unexpected axiom report for '+group+'.'+theorem)
print('Passed',sum(len(t.split()) for t in names.values()),'comparison axiom checks.')
PY
