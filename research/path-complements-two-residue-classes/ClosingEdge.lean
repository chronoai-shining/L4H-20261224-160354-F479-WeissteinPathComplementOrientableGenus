import Target
import CycleTarget
import InsertAfter
import Mathlib

namespace PathFromCycle

open Equiv Equiv.Perm

variable {n : ℕ} (large : 9 ≤ n)
def leftEnd : Fin n := ⟨0, by omega⟩
def rightEnd : Fin n := ⟨n-1, by omega⟩
def pivot : Fin n := ⟨2, by omega⟩

theorem ends_ne : leftEnd large ≠ rightEnd large := by
  intro h
  have := congrArg Fin.val h
  simp [leftEnd,rightEnd] at this
  omega

private theorem mod_succ (i : Fin n) :
    (i.val+1)%n = if i.val+1=n then 0 else i.val+1 := by
  split
  · rename_i e
    rw [e, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

theorem edge_iff (i j : Fin n) : pathCoEdge i j ↔
    cycleCoEdge i j ∨ (i = leftEnd large ∧ j = rightEnd large) ∨
    (i = rightEnd large ∧ j = leftEnd large) := by
  unfold pathCoEdge cycleCoEdge
  rw [mod_succ, mod_succ]
  simp only [leftEnd,rightEnd,Fin.ext_iff]
  have h₁ := i.isLt
  have h₂ := j.isLt
  split_ifs <;> omega

theorem oldPath (large : 9 ≤ n) {i j : Fin n} (h : cycleCoEdge i j) : pathCoEdge i j :=
  (edge_iff large _ _).mpr (Or.inl h)

theorem pivot_left : cycleCoEdge (leftEnd large) (pivot large) := by
  refine ⟨?_,?_,?_⟩
  · intro e
    have v := congrArg Fin.val e
    change 0 = 2 at v
    omega
  · change 1%n ≠ 2
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  · change 3%n ≠ 0
    rw [Nat.mod_eq_of_lt (by omega)]
    decide

theorem pivot_right : cycleCoEdge (rightEnd large) (pivot large) := by
  refine ⟨?_,?_,?_⟩
  · intro e
    have v := congrArg Fin.val e
    change n-1 = 2 at v
    omega
  · change (n-1+1)%n ≠ 2
    rw [show n-1+1=n by omega, Nat.mod_self]
    decide
  · change 3%n ≠ n-1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem old_symm {a b : Fin n} (h : cycleCoEdge a b) : cycleCoEdge b a :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem old_not_ends : ¬ cycleCoEdge (leftEnd large) (rightEnd large) := by
  intro h
  have c := h.2.2
  unfold leftEnd rightEnd at c
  simp only at c
  rw [show n - 1 + 1 = n by omega, Nat.mod_self] at c
  exact c rfl

theorem path_ends : pathCoEdge (leftEnd large) (rightEnd large) :=
  (edge_iff large _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))

def extended (s : Fin n → Perm (Fin n)) (v : Fin n) :=
  if v = leftEnd large then RotationInsertion.insertAfter (s v) (pivot large) (rightEnd large)
  else if v = rightEnd large then RotationInsertion.insertAfter (s v) (pivot large) (leftEnd large)
  else s v

theorem extend_left (s : Fin n → Perm (Fin n)) :
    extended large s (leftEnd large) =
      RotationInsertion.insertAfter (s (leftEnd large)) (pivot large) (rightEnd large) := by
  simp [extended]

theorem extend_right (s : Fin n → Perm (Fin n)) :
    extended large s (rightEnd large) =
      RotationInsertion.insertAfter (s (rightEnd large)) (pivot large) (leftEnd large) := by
  simp [extended, (ends_ne large).symm]

theorem extend_other (s : Fin n → Perm (Fin n)) {v : Fin n}
    (left : v ≠ leftEnd large) (right : v ≠ rightEnd large) : extended large s v = s v := by
  simp [extended,left,right]

theorem extension_valid {s : Fin n → Perm (Fin n)} (hs : cycleCoRotation n s) :
    pathCoRotation n (extended large s) := by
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
      · exact fun e => h ((pathL u).mpr (Or.inl (e.symm ▸ pivot_left large)))
      · exact fun e => h ((pathL u).mpr (Or.inr e))
    · by_cases rv : v = rightEnd large
      · subst v
        rw [extend_right, RotationInsertion.insert_else]
        · exact hs.1 _ _ (fun p => h (oldPath large p))
        · exact fun e => h ((pathR u).mpr (Or.inl (e.symm ▸ pivot_right large)))
        · exact fun e => h ((pathR u).mpr (Or.inr e))
      · rw [extend_other large s lv rv]
        exact hs.1 _ _ (fun p => h (oldPath large p))
  · intro v u w hu hw
    by_cases lv : v = leftEnd large
    · subst v
      rw [extend_left]
      exact RotationInsertion.insert_cycle_on _ _ (pivot_left large) (old_not_ends large)
        fixL (hs.2 _) _ _ ((pathL u).mp hu) ((pathL w).mp hw)
    · by_cases rv : v = rightEnd large
      · subst v
        rw [extend_right]
        exact RotationInsertion.insert_cycle_on _ _ (pivot_right large)
          (fun e => old_not_ends large (old_symm e)) fixR (hs.2 _) _ _
          ((pathR u).mp hu) ((pathR w).mp hw)
      · rw [extend_other large s lv rv]
        have pair (i : Fin n) (h : pathCoEdge v i) : cycleCoEdge v i := by
          simpa [edge_iff large v i, lv, rv] using h
        exact hs.2 _ _ _ (pair u hu) (pair w hw)

end PathFromCycle
