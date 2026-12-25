#!/bin/sh
set -e

origin=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
previous="$origin/../path-complements-two-residue-classes"
work=$(mktemp -d)
printf 'Lean replay directory %s\n' "$work"

python3 "$previous/fetch_sources.py" "$work" "$origin/cofacial-inputs.json"
cp "$origin"/ClosingEdgeCorners.lean "$origin"/FaceTransferCorners.lean "$origin"/PathFromCofacial.lean "$work/"
cp "$previous"/InsertAfter.lean "$previous"/ClosingEdge.lean "$previous"/FaceTransfer.lean "$previous"/PathTriangularClasses.lean "$work/"
cp "$origin/../../lean/targets/proposition/Target.lean" "$work/"

cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
for file in Target Neighbours ArcBound FaceBound EulerBound OrbitSign ArcPerm ExactArcs EulerIntegrality \
    CycleTarget CycleGeometry CycleBound CycleWitness TenModel TriangularRotation DartRotationBridge \
    InsertAfter ClosingEdge FaceTransfer PathTriangularClasses ClosingEdgeCorners FaceTransferCorners \
    PathFromCofacial Cyclic FaceCount; do
    lean -j1 --trust=0 -DwarningAsError=true -o "$file.olean" "$file.lean"
done
leanchecker -v PathFromCofacial

if [ "$#" -eq 0 ]; then
    set -- 44 56 68 80
fi
python3 "$origin/cofacial_witness.py" "$@"
python3 "$origin/certifyOrders.py" "$@"
for order do
    lean -j1 --trust=0 -DwarningAsError=true -o "Order$order.olean" "Order$order.lean"
    leanchecker -v "Order$order"
done
