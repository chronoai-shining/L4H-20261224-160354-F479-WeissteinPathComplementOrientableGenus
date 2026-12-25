import FaceTransferCorners
import PathTriangularClasses

namespace PathFromCycle.Corners

open Equiv

private theorem arc_card_step {n : ℕ} (large : 9 ≤ n) :
    Nat.card (pathCoArc n) = Nat.card (cycleCoArc n) + 2 := by
  rw [cycle_arc_card (by omega : 5 ≤ n)]
  have arcs := PathComplement.exactArcs n
  have prod : n*(n-3) = n*n - n*3 := Nat.mul_sub_left_distrib n n 3
  rw [prod, Nat.mul_comm n 3]
  have le := Nat.mul_le_mul_right n (by omega : 3 ≤ n)
  omega

theorem cofacial_face_gain {n : ℕ} (large : 9 ≤ n)
    {s : Fin n → Perm (Fin n)} (hs : cycleCoRotation n s)
    {uL uR : Fin n} (hL : cycleCoEdge (leftEnd large) uL)
    (hR : cycleCoEdge (rightEnd large) uR)
    (same : oldClass s (leftCorner large uL hL) = oldClass s (rightCorner large uR hR))
    (euler : 4 ∣ 4 - 2 * (n : ℤ) + (Nat.card (cycleCoArc n) : ℤ) -
      2 * (cycleCoFaces n s : ℤ)) :
    cycleCoFaces n s + 1 ≤ pathCoFaces n (extended large uL uR s) := by
  have faces := faces_nondecreasing_of_same_face large uL uR hL hR hs same
  have valid := extension_valid large uL uR hL hR hs
  have newEuler := PathComplement.integral (by omega : 8 ≤ n) valid
  rcases euler with ⟨oldGenus,oldEq⟩
  rcases newEuler with ⟨newGenus,newEq⟩
  rw [arc_card_step large, Nat.cast_add, Nat.cast_ofNat] at newEq
  have ne : pathCoFaces n (extended large uL uR s) ≠ cycleCoFaces n s := by
    intro he
    rw [he] at newEq
    omega
  omega

/-- A cycle-complement rotation attaining the Euler bound transfers when the
two endpoints of the added edge have corners on a common face. -/
theorem minimum_from_cofacial_endpoints {n : ℕ} (large : 9 ≤ n)
    {s : Fin n → Perm (Fin n)} (hs : cycleCoRotation n s)
    {uL uR : Fin n} (hL : cycleCoEdge (leftEnd large) uL)
    (hR : cycleCoEdge (rightEnd large) uR)
    (same : oldClass s (leftCorner large uL hL) = oldClass s (rightCorner large uR hR))
    (euler : 4 ∣ 4 - 2 * (n : ℤ) + (Nat.card (cycleCoArc n) : ℤ) -
      2 * (cycleCoFaces n s : ℤ))
    (excess : Nat.card (cycleCoArc n) < 3 * cycleCoFaces n s + 6) :
    ∃ g : ℕ, pathCoMinimum n g ∧ (g : ℤ) = pathCoEuler n := by
  have faces := cofacial_face_gain large hs hL hR same euler
  have valid := extension_valid large uL uR hL hR hs
  apply minimum_of_small_excess (by omega) valid
  rw [arc_card_step large]
  omega

end PathFromCycle.Corners

#print axioms PathFromCycle.Corners.cofacial_face_gain
#print axioms PathFromCycle.Corners.minimum_from_cofacial_endpoints
