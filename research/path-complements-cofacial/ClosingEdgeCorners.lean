import ClosingEdge

namespace PathFromCycle.Corners

open Equiv Equiv.Perm

variable {n : ℕ} (large : 9 ≤ n) (uL uR : Fin n)

def extended (s : Fin n → Perm (Fin n)) (v : Fin n) :=
  if v = leftEnd large then RotationInsertion.insertAfter (s v) uL (rightEnd large)
  else if v = rightEnd large then RotationInsertion.insertAfter (s v) uR (leftEnd large)
  else s v

theorem extend_left (s : Fin n → Perm (Fin n)) :
    extended large uL uR s (leftEnd large) =
      RotationInsertion.insertAfter (s (leftEnd large)) uL (rightEnd large) := by
  simp [extended]

theorem extend_right (s : Fin n → Perm (Fin n)) :
    extended large uL uR s (rightEnd large) =
      RotationInsertion.insertAfter (s (rightEnd large)) uR (leftEnd large) := by
  simp [extended, (ends_ne large).symm]

theorem extend_other (s : Fin n → Perm (Fin n)) {v : Fin n}
    (left : v ≠ leftEnd large) (right : v ≠ rightEnd large) : extended large uL uR s v = s v := by
  simp [extended,left,right]

theorem extension_valid (hL : cycleCoEdge (leftEnd large) uL)
    (hR : cycleCoEdge (rightEnd large) uR) {s : Fin n → Perm (Fin n)} (hs : cycleCoRotation n s) :
    pathCoRotation n (extended large uL uR s) := by
  have fixL := hs.1 (leftEnd large) (rightEnd large) (old_not_ends large)
  have fixR := hs.1 (rightEnd large) (leftEnd large) (fun e => old_not_ends large (old_symm e))
  have pathL (u : Fin n) : pathCoEdge (leftEnd large) u ↔
      cycleCoEdge (leftEnd large) u ∨ u = rightEnd large := by
    rw [edge_iff large]
    simp [ends_ne large]
  have pathR (u : Fin n) : pathCoEdge (rightEnd large) u ↔
      cycleCoEdge (rightEnd large) u ∨ u = leftEnd large := by
    rw [edge_iff large]
    simp [(ends_ne large).symm]
  constructor
  · intro v u h
    by_cases lv : v = leftEnd large
    · subst v
      rw [extend_left, RotationInsertion.insert_else]
      · exact hs.1 _ _ (fun p => h (oldPath large p))
      · exact fun e => h ((pathL u).mpr (Or.inl (e.symm ▸ hL)))
      · exact fun e => h ((pathL u).mpr (Or.inr e))
    · by_cases rv : v = rightEnd large
      · subst v
        rw [extend_right, RotationInsertion.insert_else]
        · exact hs.1 _ _ (fun p => h (oldPath large p))
        · exact fun e => h ((pathR u).mpr (Or.inl (e.symm ▸ hR)))
        · exact fun e => h ((pathR u).mpr (Or.inr e))
      · rw [extend_other large uL uR s lv rv]
        exact hs.1 _ _ (fun p => h (oldPath large p))
  · intro v u w hu hw
    by_cases lv : v = leftEnd large
    · subst v
      rw [extend_left]
      exact RotationInsertion.insert_cycle_on _ _ (hL) (old_not_ends large)
        fixL (hs.2 _) _ _ ((pathL u).mp hu) ((pathL w).mp hw)
    · by_cases rv : v = rightEnd large
      · subst v
        rw [extend_right]
        exact RotationInsertion.insert_cycle_on _ _ (hR)
          (fun e => old_not_ends large (old_symm e)) fixR (hs.2 _) _ _
          ((pathR u).mp hu) ((pathR w).mp hw)
      · rw [extend_other large uL uR s lv rv]
        have pair (i : Fin n) (h : pathCoEdge v i) : cycleCoEdge v i := by
          simpa [edge_iff large v i, lv, rv] using h
        exact hs.2 _ _ _ (pair u hu) (pair w hw)

end PathFromCycle.Corners
