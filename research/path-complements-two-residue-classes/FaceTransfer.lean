import ClosingEdge
import CycleBound
import FaceBound

namespace PathFromCycle

open Equiv Equiv.Perm

variable {n : ℕ} (large : 9 ≤ n) {s : Fin n → Perm (Fin n)}

abbrev OldFace (s : Fin n → Perm (Fin n)) :=
  Quot (fun d e : cycleCoArc n => e.val = (d.val.2, s d.val.2 d.val.1))

def oldClass (s : Fin n → Perm (Fin n)) (d : cycleCoArc n) : OldFace s :=
  Quot.mk _ d

def leftCorner : cycleCoArc n :=
  ⟨(pivot large, leftEnd large), old_symm (pivot_left large)⟩

def rightCorner : cycleCoArc n :=
  ⟨(pivot large, rightEnd large), old_symm (pivot_right large)⟩

private theorem corners_distinct (hs : cycleCoRotation n s)
    (triangle : (faceStep s hs)^3 = 1) :
    oldClass s (leftCorner large) ≠ oldClass s (rightCorner large) := by
  intro eq
  let p := faceStep s hs
  have cy := (sameFace_iff hs (leftCorner large) (rightCorner large)).mp eq
  obtain ⟨j, hit⟩ := cy.exists_nat_pow_eq
  change (p^j) (leftCorner large) = rightCorner large at hit
  have pow : p^j = p^(j%3) := by
    calc
      p^j = p^(j%3+3*(j/3)) := congrArg (fun k => p^k) (Nat.mod_add_div j 3).symm
      _ = p^(j%3) := by rw [pow_add,pow_mul,show p^3=1 from triangle,one_pow,mul_one]
  rw [pow] at hit
  have choice : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
  rcases choice with e | e | e
  · rw [e, pow_zero] at hit
    exact ends_ne large (congrArg (fun d : cycleCoArc n => d.val.2) hit)
  · rw [e, pow_one] at hit
    have w := congrArg (fun d : cycleCoArc n => d.val.1.val) hit
    change 0 = 2 at w
    omega
  · rw [e] at hit
    have step : ((p : Perm (cycleCoArc n))^3) (leftCorner large) = p (rightCorner large) := by
      rw [pow_succ',mul_apply,hit]
    rw [show p^3=1 from triangle] at step
    have e := congrArg (fun d : cycleCoArc n => d.val.1.val) step
    change 2 = n-1 at e
    omega

private noncomputable def collapse {Q : Type*} (a b : Q) (ab : a ≠ b) (x : Q) : {u : Q // u ≠ b} := by
  classical
  exact if e : x = b then ⟨a,ab⟩ else ⟨x,e⟩

private theorem collapse_left {Q : Type*} (a b : Q) (ab : a ≠ b) :
    collapse a b ab a = ⟨a,ab⟩ := by
  classical
  simp [collapse,ab]

private theorem collapse_right {Q : Type*} (a b : Q) (ab : a ≠ b) :
    collapse a b ab b = ⟨a,ab⟩ := by
  classical
  simp [collapse]

variable (ab : oldClass s (leftCorner large) ≠ oldClass s (rightCorner large))

private noncomputable def color (d : pathCoArc n) :
    {x : OldFace s // x ≠ oldClass s (rightCorner large)} := by
  classical
  exact if old : cycleCoEdge d.val.1 d.val.2 then
    collapse _ _ ab (oldClass s ⟨d.val, old⟩)
  else ⟨oldClass s (leftCorner large), ab⟩

private theorem color_old (d : pathCoArc n) (old : cycleCoEdge d.val.1 d.val.2) :
    color large ab d = collapse _ _ ab (oldClass s ⟨d.val,old⟩) := by
  classical
  simp [color,old]

private theorem color_new (d : pathCoArc n) (fresh : ¬ cycleCoEdge d.val.1 d.val.2) :
    color large ab d = ⟨oldClass s (leftCorner large),ab⟩ := by
  classical
  simp [color,fresh]

private theorem old_step (hs : cycleCoRotation n s)
    {d e : pathCoArc n} (old : cycleCoEdge d.val.1 d.val.2)
    (move : e.val = (d.val.2,s d.val.2 d.val.1)) :
    color large ab d = color large ab e := by
  let D : cycleCoArc n := ⟨d.val,old⟩
  have newOld : cycleCoEdge e.val.1 e.val.2 := by
    rw [move]
    exact (faceStep s hs D).property
  rw [color_old large ab d old, color_old large ab e newOld]
  exact congrArg (collapse _ _ ab) (Quot.sound move)

private theorem image_corner (hs : cycleCoRotation n s) {e : pathCoArc n}
    (which : cycleCoArc n)
    (tag : oldClass s which = oldClass s (leftCorner large) ∨
      oldClass s which = oldClass s (rightCorner large))
    (edgeVal : e.val = (faceStep s hs which).val) :
    color large ab e = ⟨oldClass s (leftCorner large),ab⟩ := by
  have old : cycleCoEdge e.val.1 e.val.2 := edgeVal.symm ▸ (faceStep s hs which).property
  rw [color_old large ab e old]
  have eq : oldClass s (⟨e.val,old⟩ : cycleCoArc n) = oldClass s which := by
    rw [show (⟨e.val,old⟩ : cycleCoArc n) = faceStep s hs which from Subtype.ext edgeVal]
    symm
    unfold oldClass
    apply Quot.sound
    rfl
  rw [eq]
  rcases tag with h | h
  · rw [h, collapse_left]
  · rw [h, collapse_right]

private theorem colors_respect (hs : cycleCoRotation n s)
    (d e : pathCoArc n) (move : PathComplement.faceRel (extended large s) d e) :
    color large ab d = color large ab e := by
  change e.val = (d.val.2, extended large s d.val.2 d.val.1) at move
  rcases d with ⟨⟨u,v⟩, hv⟩
  change e.val = (v, extended large s v u) at move
  by_cases old : cycleCoEdge u v
  · by_cases left : v = leftEnd large
    · subst v
      rw [extend_left] at move
      by_cases pivotEq : u = pivot large
      · subst u
        rw [RotationInsertion.insert_at_old _ (hs.1 _ _ (old_not_ends large))] at move
        have fresh : ¬ cycleCoEdge e.val.1 e.val.2 := by rw [move]; exact old_not_ends large
        rw [color_old large ab _ old, color_new large ab _ fresh]
        exact collapse_left _ _ _
      · have notNew : u ≠ rightEnd large := by
          intro r
          exact old_not_ends large (r ▸ old_symm old)
        rw [RotationInsertion.insert_else _ pivotEq notNew] at move
        exact old_step large ab hs old move
    · by_cases right : v = rightEnd large
      · subst v
        rw [extend_right] at move
        by_cases pivotEq : u = pivot large
        · subst u
          have missing : ¬ cycleCoEdge (rightEnd large) (leftEnd large) :=
            fun h => old_not_ends large (old_symm h)
          rw [RotationInsertion.insert_at_old _ (hs.1 _ _ missing)] at move
          have fresh : ¬ cycleCoEdge e.val.1 e.val.2 := by rw [move]; exact missing
          rw [color_old large ab _ old, color_new large ab _ fresh]
          exact collapse_right _ _ _
        · have notNew : u ≠ leftEnd large := by
            intro r
            exact old_not_ends large (r ▸ old)
          rw [RotationInsertion.insert_else _ pivotEq notNew] at move
          exact old_step large ab hs old move
      · rw [extend_other large s left right] at move
        exact old_step large ab hs old move
  · rw [color_new large ab _ old]
    rcases (edge_iff large u v).mp hv with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (old h).elim
    · rw [extend_right, RotationInsertion.insert_at_new] at move
      exact (image_corner large ab hs (rightCorner large) (Or.inr rfl) move).symm
    · rw [extend_left, RotationInsertion.insert_at_new] at move
      exact (image_corner large ab hs (leftCorner large) (Or.inl rfl) move).symm

theorem closingEdge_preserves_faces (hs : cycleCoRotation n s)
    (triangle : (faceStep s hs)^3 = 1) :
    cycleCoFaces n s ≤ pathCoFaces n (extended large s) + 1 := by
  classical
  let ab := corners_distinct large hs triangle
  let Q := {x : OldFace s // x ≠ oldClass s (rightCorner large)}
  let F := Quot (PathComplement.faceRel (extended large s))
  let labeling : F → Q := Quot.lift (color large ab) (colors_respect large ab hs)
  have surj : Function.Surjective labeling := by
    rintro ⟨x,hx⟩
    induction x using Quot.inductionOn with | _ d =>
    let p : pathCoArc n := ⟨d.val,oldPath large d.property⟩
    refine ⟨Quot.mk _ p, ?_⟩
    change color large ab p = _
    rw [color_old large ab _ d.property]
    change collapse _ _ ab (oldClass s d) = ⟨oldClass s d,hx⟩
    unfold collapse
    have neq : oldClass s d ≠ oldClass s (rightCorner large) := hx
    rw [dite_eq_right neq]
  let : Finite (OldFace s) := Finite.of_surjective (oldClass s) Quot.mk_surjective
  let : Fintype Q := Fintype.ofFinite Q
  have bound := Nat.card_le_card_of_surjective labeling surj
  have cut : Nat.card (OldFace s) = Nat.card Q + 1 := by
    rw [← Nat.card_congr (Equiv.optionSubtypeNe (oldClass s (rightCorner large))),
      Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  have eq : cycleCoFaces n s = Nat.card (OldFace s) := by
    rw [cycle_face_count (by omega : 5 ≤ n) hs, Nat.card_congr (faceClassEquiv hs)]
  have bound' : Nat.card F ≤ pathCoFaces n (extended large s) :=
    Nat.le_add_right _ _
  omega

end PathFromCycle
