import ClosingEdgeCorners
import CycleBound
import FaceBound

namespace PathFromCycle.Corners

open Equiv Equiv.Perm

variable {n : ℕ} (large : 9 ≤ n) (uL uR : Fin n)
  (hL : cycleCoEdge (leftEnd large) uL) (hR : cycleCoEdge (rightEnd large) uR)
  {s : Fin n → Perm (Fin n)}

abbrev OldFace (s : Fin n → Perm (Fin n)) :=
  Quot (fun d e : cycleCoArc n => e.val = (d.val.2, s d.val.2 d.val.1))

def oldClass (s : Fin n → Perm (Fin n)) (d : cycleCoArc n) : OldFace s :=
  Quot.mk _ d

def leftCorner : cycleCoArc n :=
  ⟨(uL, leftEnd large), old_symm hL⟩

def rightCorner : cycleCoArc n :=
  ⟨(uR, rightEnd large), old_symm hR⟩

private noncomputable def color (d : pathCoArc n) : OldFace s := by
  classical
  exact if old : cycleCoEdge d.val.1 d.val.2 then oldClass s ⟨d.val,old⟩
    else oldClass s (leftCorner large uL hL)

private theorem color_old (d : pathCoArc n) (old : cycleCoEdge d.val.1 d.val.2) :
    color (s := s) large uL hL d = oldClass s ⟨d.val,old⟩ := by
  simp [color,old]

private theorem color_new (d : pathCoArc n) (fresh : ¬ cycleCoEdge d.val.1 d.val.2) :
    color (s := s) large uL hL d = oldClass s (leftCorner large uL hL) := by
  simp [color,fresh]

private theorem old_step (hs : cycleCoRotation n s)
    {d e : pathCoArc n} (old : cycleCoEdge d.val.1 d.val.2)
    (move : e.val = (d.val.2,s d.val.2 d.val.1)) :
    color (s := s) large uL hL d = color (s := s) large uL hL e := by
  let D : cycleCoArc n := ⟨d.val,old⟩
  have newOld : cycleCoEdge e.val.1 e.val.2 := by
    rw [move]
    exact (faceStep s hs D).property
  rw [color_old large uL hL d old, color_old large uL hL e newOld]
  exact Quot.sound move

private theorem image_corner (hs : cycleCoRotation n s) {e : pathCoArc n}
    (which : cycleCoArc n) (tag : oldClass s which = oldClass s (leftCorner large uL hL))
    (edgeVal : e.val = (faceStep s hs which).val) :
    color (s := s) large uL hL e = oldClass s (leftCorner large uL hL) := by
  have old : cycleCoEdge e.val.1 e.val.2 := edgeVal.symm ▸ (faceStep s hs which).property
  rw [color_old large uL hL e old, ← tag]
  unfold oldClass
  symm
  apply Quot.sound
  exact edgeVal

private theorem colors_respect (hs : cycleCoRotation n s)
    (same : oldClass s (leftCorner large uL hL) = oldClass s (rightCorner large uR hR))
    (d e : pathCoArc n) (move : PathComplement.faceRel (extended large uL uR s) d e) :
    color (s := s) large uL hL d = color (s := s) large uL hL e := by
  change e.val = (d.val.2, extended large uL uR s d.val.2 d.val.1) at move
  rcases d with ⟨⟨u,v⟩, hv⟩
  change e.val = (v, extended large uL uR s v u) at move
  by_cases old : cycleCoEdge u v
  · by_cases left : v = leftEnd large
    · subst v
      rw [extend_left] at move
      by_cases pivotEq : u = uL
      · subst u
        rw [RotationInsertion.insert_at_old _ (hs.1 _ _ (old_not_ends large))] at move
        have fresh : ¬ cycleCoEdge e.val.1 e.val.2 := by rw [move]; exact old_not_ends large
        rw [color_old large uL hL _ old, color_new large uL hL _ fresh]
        rfl
      · have notNew : u ≠ rightEnd large := by
          intro r
          exact old_not_ends large (r ▸ old_symm old)
        rw [RotationInsertion.insert_else _ pivotEq notNew] at move
        exact old_step large uL hL hs old move
    · by_cases right : v = rightEnd large
      · subst v
        rw [extend_right] at move
        by_cases pivotEq : u = uR
        · subst u
          have missing : ¬ cycleCoEdge (rightEnd large) (leftEnd large) :=
            fun h => old_not_ends large (old_symm h)
          rw [RotationInsertion.insert_at_old _ (hs.1 _ _ missing)] at move
          have fresh : ¬ cycleCoEdge e.val.1 e.val.2 := by rw [move]; exact missing
          rw [color_old large uL hL _ old, color_new large uL hL _ fresh]
          exact same.symm
        · have notNew : u ≠ leftEnd large := by
            intro r
            exact old_not_ends large (r ▸ old)
          rw [RotationInsertion.insert_else _ pivotEq notNew] at move
          exact old_step large uL hL hs old move
      · rw [extend_other large uL uR s left right] at move
        exact old_step large uL hL hs old move
  · rw [color_new large uL hL _ old]
    rcases (edge_iff large u v).mp hv with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (old h).elim
    · rw [extend_right, RotationInsertion.insert_at_new] at move
      exact (image_corner large uL hL hs (rightCorner large uR hR) same.symm move).symm
    · rw [extend_left, RotationInsertion.insert_at_new] at move
      exact (image_corner large uL hL hs (leftCorner large uL hL) rfl move).symm

theorem faces_nondecreasing_of_same_face (hs : cycleCoRotation n s)
    (same : oldClass s (leftCorner large uL hL) = oldClass s (rightCorner large uR hR)) :
    cycleCoFaces n s ≤ pathCoFaces n (extended large uL uR s) := by
  let F := Quot (PathComplement.faceRel (extended large uL uR s))
  let labeling : F → OldFace s :=
    Quot.lift (color large uL hL) (colors_respect large uL uR hL hR hs same)
  have surj : Function.Surjective labeling := by
    intro old
    induction old using Quot.inductionOn with
    | _ d =>
      let p : pathCoArc n := ⟨d.val,oldPath large d.property⟩
      exact ⟨Quot.mk _ p, color_old large uL hL p d.property⟩
  have eq : cycleCoFaces n s = Nat.card (OldFace s) := by
    rw [cycle_face_count (by omega : 5 ≤ n) hs, Nat.card_congr (faceClassEquiv hs)]
  rw [eq]
  exact (Nat.card_le_card_of_surjective labeling surj).trans (Nat.le_add_right _ _)

end PathFromCycle.Corners
