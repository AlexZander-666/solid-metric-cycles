#!/usr/bin/env bash
set -euo pipefail
export GIT_OPTIONAL_LOCKS=0 LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
deps=${1:-.lake/packages}
python3 -IB - "$deps" <<'PY'
import json,subprocess,sys,pathlib
for entry in json.load(open("lake-manifest.json"))["packages"]:
    directory=pathlib.Path(sys.argv[1])/entry["name"]
    def git(*a):
        return subprocess.check_output(["git","-C",directory,*a],text=True).strip()
    if git("rev-parse","HEAD")!=entry["rev"] or git("status","--porcelain","--untracked-files=no"):
        raise SystemExit("dependency mismatch: "+entry["name"])
    print(entry["name"],entry["rev"])
PY
export LEAN_PATH="$PWD"
for d in "$deps"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$(realpath "$d")"; done
lean --version
test -z "$(find . -maxdepth 1 -name '*.olean' -print -quit)"
for m in Core48 Coords Arc Radii Intervals Greedy Assembly Solid CycleFormula Contract; do
    echo "lean -j1 -o $m.olean $m.lean"
    lean -j1 -o "$m.olean" "$m.lean"
    echo "leanchecker -v $m"
    leanchecker -v "$m"
    echo "PASS $m"
done
lean -j1 -o Audit48.olean Audit48.lean > types.txt
leanchecker -v Audit48
echo "PASS Audit48"
python3 -IB audit.py types.txt
