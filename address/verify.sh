#!/bin/sh
# Optional verification of a statement used by Phyrion1343/TREE3-Lean.
set -eu
cd "$(dirname "$0")/.."
root=$PWD
. ./env.sh
mkdir -p work
scratch=$(mktemp -d "$root/work/address.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/Phi"
spec="$scratch/Phi/WeakSpec.lean"
if [ "$#" -gt 0 ]; then
  cp "$1" "$spec"
else
  curl -fsSL 'https://raw.githubusercontent.com/Phyrion1343/TREE3-Lean/a7ca91738961e9eb0fc6a7e4c9f0a513d912c039/Phi/WeakSpec.lean' -o "$spec"
fi
python3 - "$spec" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
digest = sha256(Path(sys.argv[1]).read_bytes()).hexdigest()
if digest != 'd81bacf21ceeb44fed04b7795d2835b111db3c05d1d425fb531f0f7661c60d9f':
    sys.exit('Unexpected WeakSpec.lean. Use the pinned version.')
print('Phi.WeakSpec SHA-256', digest)
PY
lake build TreeThree.WeakIndexed Mathlib.Data.List.NodupEquivFin > "$scratch/build.log" 2>&1 || {
  tail -30 "$scratch/build.log" >&2
  exit 1
}
export LEAN_PATH="$scratch:$root/.lake/build/lib/lean:${LEAN_PATH:-}"
lean --version
(cd "$scratch" && lake env lean -o Phi/WeakSpec.olean Phi/WeakSpec.lean)
lake env lean address/Bridge.lean > "$scratch/check.log" 2>&1 || {
  cat "$scratch/check.log" >&2
  exit 1
}
cat "$scratch/check.log"
grep -Fqx "'TreeThree.Address.upper' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/check.log"
if grep -Eq 'warning:|error:' "$scratch/check.log"; then exit 1; fi
echo 'Passed the address-tree upper bound check.'
