from itertools import pairwise
from pathlib import Path
import sys

for n in map(int, sys.argv[1:]):
    face_lists = []
    for line in Path(f"cycle{n}.txt").read_text().splitlines()[1:]:
        if not line.strip():
            continue
        walk = list(map(int, line.split()))
        assert walk[0] == walk[-1]
        face_lists.append(walk[:-1])
    available = (
        (u, (u + 1) % n, face)
        for face in face_lists if len(face) > 3
        for u in face if (u + 1) % n in face
    )
    try:
        end, start, shared_face = next(available)
    except StopIteration:
        print(f"{n}: no missing cycle edge lies on one face")
        continue
    def rename(vertex):
        return (vertex - start) % n

    turns = [dict() for _ in range(n)]
    directed_edges = {(v, w) for v in range(n) for w in range(n)
                      if v != w and (v - w) % n not in (1, n-1)}
    visited = set()
    for face in face_lists:
        face = [rename(x) for x in face]
        for index, v in enumerate(face):
            u, w = face[index - 1], face[(index + 1) % len(face)]
            assert (u, v) in directed_edges and (u, v) not in visited
            turns[v][u] = w
            visited.add((u, v))
    assert visited == directed_edges

    left = rename(shared_face[shared_face.index(start)-1])
    right = rename(shared_face[shared_face.index(end)-1])
    turns[0][n-1], turns[0][left] = turns[0][left], n-1
    turns[n-1][0], turns[n-1][right] = turns[n-1][right], 0

    rotations = []
    for row in turns:
        assert set(row) == set(row.values())
        first = curr = min(row)
        values = []
        while not values or curr != first:
            assert curr not in values
            values.append(curr)
            curr = row[curr]
        assert len(values) == len(row)
        rotations.append(values)
    Path(f"rot{n}.txt").write_text("".join(" ".join(map(str, row)) + "\n" for row in rotations))
    print(f"{n}: closed missing edge ({end}, {start}) across face {shared_face}")
