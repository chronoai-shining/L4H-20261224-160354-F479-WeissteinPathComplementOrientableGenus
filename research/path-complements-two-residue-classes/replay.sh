#!/bin/sh
set -e
cd "$(dirname "$0")"
work=$(mktemp -d)
python3 fetch_sources.py "$work"
export LEAN_PATH="$work:$LEAN_PATH"
lean --trust=0 -DwarningAsError=true --root=../../lean/targets/proposition -o "$work/Target.olean" ../../lean/targets/proposition/Target.lean
for file in Neighbours ArcBound FaceBound EulerBound OrbitSign ArcPerm ExactArcs EulerIntegrality \
    CycleTarget CycleGeometry CycleBound CycleWitness TenModel TriangularRotation DartRotationBridge; do
    lean --trust=0 -DwarningAsError=true --root="$work" -o "$work/$file.olean" "$work/$file.lean"
done
for file in InsertAfter ClosingEdge FaceTransfer PathTriangularClasses; do
    lean --trust=0 -DwarningAsError=true -o "$work/$file.olean" "$file.lean"
done
leanchecker PathTriangularClasses
