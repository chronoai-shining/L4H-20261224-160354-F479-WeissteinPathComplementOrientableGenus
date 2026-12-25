import Mathlib

namespace RotationInsertion

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

def insertAfter (p : Perm α) (a b : α) : Perm α := p * Equiv.swap a b

@[simp] theorem insert_at_new (p : Perm α) (a b : α) :
    insertAfter p a b b = p a := by simp [insertAfter]

theorem insert_at_old (p : Perm α) {a b : α} (fix : p b = b) :
    insertAfter p a b a = b := by simp [insertAfter, fix]

theorem insert_else (p : Perm α) {a b x : α} (xa : x ≠ a) (xb : x ≠ b) :
    insertAfter p a b x = p x := by simp [insertAfter, swap_apply_of_ne_of_ne xa xb]

theorem insert_step (p : Perm α) {a b x : α} (fix : p b = b) (xb : x ≠ b) :
    (insertAfter p a b).SameCycle x (p x) := by
  let q := insertAfter p a b
  by_cases e : x = a
  · subst x
    have c : q a = b := insert_at_old p fix
    have d : q b = p a := insert_at_new p a b
    exact ((SameCycle.refl q a).apply_right.trans (c ▸ (SameCycle.refl q b).apply_right)) |> fun h =>
      d ▸ h
  · exact insert_else p e xb ▸ (SameCycle.refl q x).apply_right

theorem insert_preserves_cycle [Finite α] (p : Perm α) {a b x y : α}
    (fix : p b = b) (xb : x ≠ b) (xy : p.SameCycle x y) :
    (insertAfter p a b).SameCycle x y := by
  obtain ⟨k, rfl⟩ := xy.exists_nat_pow_eq
  clear xy
  have fixed (i : ℕ) : (p ^ i) b = b := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', mul_apply, ih, fix]
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ', mul_apply]
    have nonfix : (p ^ k) x ≠ b := by
      intro h
      exact xb ((p ^ k).injective (h.trans (fixed k).symm))
    exact ih.trans (insert_step p fix nonfix)

end RotationInsertion

namespace RotationInsertion

open Equiv Equiv.Perm

theorem insert_cycle_on {α : Type*} [DecidableEq α] [Finite α] (p : Perm α)
    (P : α → Prop) {a b : α} (ha : P a) (hb : ¬ P b) (fix : p b = b)
    (one : ∀ x y, P x → P y → p.SameCycle x y) :
    ∀ x y, (P x ∨ x = b) → (P y ∨ y = b) → (insertAfter p a b).SameCycle x y := by
  have join := (SameCycle.refl (insertAfter p a b) a).apply_right
  have new_eq : insertAfter p a b a = b := insert_at_old p fix
  rw [new_eq] at join
  intro x y h₁ h₂
  rcases h₁ with hx | rfl <;> rcases h₂ with hy | rfl
  · exact insert_preserves_cycle p fix (fun e => hb (e ▸ hx)) (one x y hx hy)
  · exact (insert_preserves_cycle p fix (fun e => hb (e ▸ hx)) (one x a hx ha)).trans join
  · exact join.symm.trans (insert_preserves_cycle p fix (fun e => hb (e ▸ ha)) (one a y ha hy))
  · exact SameCycle.refl _ _

end RotationInsertion
