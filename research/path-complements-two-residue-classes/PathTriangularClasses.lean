import TriangularRotation
import DartRotationBridge
import EulerBound
import EulerIntegrality
import FaceTransfer

namespace PathFromCycle

open Equiv
open OMA.S_oeis_a394083

/-- Euler's bound is attained when the number of arcs exceeds three times
    the face count by at most five. -/
theorem minimum_of_small_excess {n : ℕ} (large : 8 ≤ n)
    {s : Fin n → Equiv.Perm (Fin n)} (valid : pathCoRotation n s)
    (high : Nat.card (pathCoArc n) < 3 * pathCoFaces n s + 6) :
    ∃ g : ℕ, pathCoMinimum n g ∧ (g : ℤ) = pathCoEuler n := by
  obtain ⟨g,geq⟩ := PathComplement.integral large valid
  have a := congrArg (fun x : ℕ => (x : ℤ)) (PathComplement.exactArcs n)
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at a
  have low := PathComplement.faceBound large valid
  have lower_poly : (0 : ℤ) ≤ (n:ℤ)^2 - 9*n + 14 := by
    have hn : (8 : ℤ) ≤ n := by exact_mod_cast large
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ n-2 by omega) (show (0 : ℤ) ≤ n-7 by omega)]
  have arc_eq : (Nat.card (pathCoArc n) : ℤ) = (n:ℤ)^2 - 3*n+2 := by
    rw [pow_two]
    omega
  have castLow : 3 * (pathCoFaces n s : ℤ) ≤ (Nat.card (pathCoArc n) : ℤ) := by
    exact_mod_cast low
  have gBound : (n:ℤ)^2 - 9*n + 14 ≤ 12*g := by omega
  have pos : 0 ≤ g := by omega
  have gNat : (g.toNat : ℤ) = g := Int.toNat_of_nonneg pos
  have real : pathCoRealizes n g.toNat := by
    refine ⟨s,valid,?_⟩
    rw [PathComplement.connected large, gNat]
    push_cast
    omega
  have hi : (Nat.card (pathCoArc n) : ℤ) < 3 * (pathCoFaces n s : ℤ) + 6 := by
    exact_mod_cast high
  have upInt : 12 * (g-1) < (n:ℤ)^2-9*n+14 := by omega
  have up : g ≤ pathCoEuler n := by
    unfold pathCoEuler
    apply Int.le_ceil_iff.mpr
    apply (lt_div_iff₀ (by norm_num : (0 : ℚ) < 12)).mpr
    rw [mul_comm _ (12 : ℚ)]
    exact_mod_cast upInt
  have down := PathComplement.lower large real
  rw [gNat] at down
  refine ⟨g.toNat, ⟨real,?_⟩, gNat.trans (le_antisymm up down)⟩
  intro h hh
  have le := up.trans (PathComplement.lower large hh)
  have cast : (g.toNat : ℤ) ≤ h := by simpa [gNat] using le
  exact_mod_cast cast

theorem triangular_residue_classes {n : ℕ} (large : 9 ≤ n)
    (classes : n % 12 = 0 ∨ n % 12 = 9) :
    ∃ g : ℕ, pathCoMinimum n g ∧ (g : ℤ) = pathCoEuler n := by
  obtain ⟨rotation, hrotation, triangular⟩ := triangular_dart_rotation n large classes
  let s := vertexRotations rotation hrotation
  let t := extended large s
  have hs : cycleCoRotation n s := vertex_rotations_valid hrotation
  have ht : pathCoRotation n t := extension_valid large hs
  have tri : (faceStep s hs)^3 = 1 := by
    rw [vertex_rotation_faceStep hrotation]
    exact Equiv.ext triangular
  have old := face_card_exact_if_triangular (by omega : 5 ≤ n) hs tri
  have faces := closingEdge_preserves_faces large hs tri
  have arcs := PathComplement.exactArcs n
  have arc_step : Nat.card (pathCoArc n) = n*(n-3)+2 := by
    have m : n*(n-3) = n*n- n*3 := Nat.mul_sub_left_distrib n n 3
    rw [m,Nat.mul_comm _ 3]
    have limit : 3*n≤n*n := Nat.mul_le_mul_right n (by omega)
    omega
  apply minimum_of_small_excess (by omega) ht
  change Nat.card (pathCoArc n) < 3 * pathCoFaces n (extended large s) + 6
  rw [arc_step, ← old]
  omega

#print axioms triangular_residue_classes

end PathFromCycle
