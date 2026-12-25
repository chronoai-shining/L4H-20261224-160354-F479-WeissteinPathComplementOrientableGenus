from pathlib import Path as P
import sys
def vec(xs):return '!['+','.join(map(str,xs))+']'
def matrix(rows):return vec([vec(row) for row in rows])
for n in map(int,sys.argv[1:]):
 a=[list(map(int,l.split())) for l in open(f'rot{n}.txt')]
 v=range(n)
 E={(u,w) for u in v for w in v if abs(u-w)>1}
 assert len(a)==n and all(sorted(a[u])==[w for w in v if (u,w) in E] for u in v)
 s=[list(v) for _ in v];inv=[list(v) for _ in v]
 for j,xs in enumerate(a):
  for i,u in enumerate(xs):
   s[j][u]=xs[(i+1)%len(xs)]
   inv[j][u]=xs[i-1]
 rem=set(E);roots=[];rank=[[0]*n for _ in v];labels=[[0]*n for _ in v]
 while rem:
  root=min(rem);u,w=root;face=[]
  while (u,w) in rem:
   rem.remove((u,w));face.append((u,w));u,w=w,s[w][u]
  assert (u,w)==root
  for j,(u,w) in enumerate(face):
   labels[u][w]=len(roots);rank[u][w]=(-j)%len(face)
  roots.append(root)
 k=len(roots);g=3 if n==10 else (n*n-9*n+25)//12
 assert 2*n-len(E)+2*k==4-4*g
 distance=[[0]*n for _ in v]
 for i,xs in enumerate(a):
  for j,x in enumerate(xs):distance[i][x]=(-j)%len(xs)
 P(f'Order{n}.lean').write_text(f'''import EulerBound
import Cyclic
import FaceCount
import Mathlib.Data.Fin.VecNotation
namespace PathComplement.Order{n}
set_option maxHeartbeats 3000000
{("set_option maxRecDepth 4096" + chr(10)) if n>=30 else ""}abbrev Point := Fin {n}
local instance decEdge (u v : Point) : Decidable (pathCoEdge u v) := by
  unfold pathCoEdge
  infer_instance

def next : Point → Point → Point := {matrix(s)}
def prev : Point → Point → Point := {matrix(inv)}
def lab : Point → Point → Fin {k} := {matrix(labels)}
def rank : Point → Point → ℕ := {matrix(rank)}
def root : Fin {k} → Point × Point := {vec(roots)}

def perm (v : Point) : Equiv.Perm Point :=
  ⟨next v,prev v,(show ∀ i j, prev i (next i j) = j by decide +kernel) v,
    (show ∀ i j, next i (prev i j) = j by decide +kernel) v⟩
def first : Point → Point := {vec([xs[0] for xs in a])}
def dist : Point → Point → ℕ := {matrix(distance)}
theorem rot : pathCoRotation {n} perm := by
  apply rotationOfRank perm first dist <;> decide +kernel
theorem faces : pathCoFaces {n} perm = {k} := by
  apply computeFaces (by decide) rot lab rank root <;> decide +kernel
theorem size : Nat.card (pathCoArc {n}) = {len(E)} := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem minimum : pathCoMinimum {n} {g} := by
  constructor
  · refine ⟨perm,rot,?_⟩
    rw [connected (by decide),faces,size]
    decide
  intro h real
  have e := lower (by decide) real
  have c : pathCoEuler {n} = {g} := by decide +kernel
  omega
#print axioms minimum
end PathComplement.Order{n}
''')
 print(n,k,g)
