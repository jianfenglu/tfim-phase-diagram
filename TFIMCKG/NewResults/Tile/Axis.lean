module

public import TFIMCKG.NewResults.Walls.Forward

/-!
# Antidiagonal reflection of the tile mesh

Appendix J.6.1, pp. 129–130, L5167–5180 and J.8.1, pp. 134–135,
L5283. The square has side `a + b + a`, including two arms of length
`a` and a central interval of width `b`. Coordinates start at zero.
Reversing both spatial directions exchanges the two kinds of spatial
edge and reverses their endpoints. Time edges keep their orientation.
-/

@[expose] public noncomputable section
namespace TFIMCKG

private theorem finRotate_rev_finRotate {n : ℕ} (i : Fin n) :
    finRotate n (finRotate n i).rev = i.rev := by
  have := i.neZero
  rw [finRotate_apply, finRotate_apply, Fin.rev_add, sub_add_cancel]

variable (a b M : ℕ)

/-- Reflection in the antidiagonal of the square of rods. -/
def plusReflectSite : Equiv.Perm (CylinderVertex (a+b+a) (a+b+a)) :=
  Function.Involutive.toPerm (fun v => (v.2.rev, v.1.rev)) (by
    rintro ⟨i, j⟩
    simp only [Fin.rev_rev])

theorem plusReflectSite_apply (v : CylinderVertex (a+b+a) (a+b+a)) :
    plusReflectSite a b v = (v.2.rev, v.1.rev) := rfl

/-- A spatial edge starts at the image of its original destination.
The wrap labels are also permuted, even when their coupling is zero. -/
def plusReflectSpatialEdge : Equiv.Perm (CylinderEdge (a+b+a) (a+b+a)) :=
  let f : CylinderEdge (a+b+a) (a+b+a) → CylinderEdge (a+b+a) (a+b+a)
    | .inl (i, j) => .inr (j.rev, (finRotate (a+b+a) i).rev)
    | .inr (i, j) => .inl ((finRotate (a+b+a) j).rev, i.rev)
  Function.Involutive.toPerm f (by
    rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp only [f, finRotate_rev_finRotate, Fin.rev_rev])

theorem plusReflectSpatialEdge_src (e : CylinderEdge (a+b+a) (a+b+a)) :
    cylinderSrc (plusReflectSpatialEdge a b e) = plusReflectSite a b (cylinderDst e) := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

theorem plusReflectSpatialEdge_dst (e : CylinderEdge (a+b+a) (a+b+a)) :
    cylinderDst (plusReflectSpatialEdge a b e) = plusReflectSite a b (cylinderSrc e) := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · change (j.rev, finRotate (a+b+a) (finRotate (a+b+a) i).rev) = (j.rev, i.rev)
    rw [finRotate_rev_finRotate]
  · change (finRotate (a+b+a) (finRotate (a+b+a) j).rev, i.rev) = (j.rev, i.rev)
    rw [finRotate_rev_finRotate]

/-- Reflect the rod, preserving the time level. -/
def plusReflect : Equiv.Perm (GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M) :=
  Equiv.prodCongr (plusReflectSite a b) (Equiv.refl _)

theorem plusReflect_apply (v : GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M) :
    plusReflect a b M v = ((v.1.2.rev, v.1.1.rev), v.2) := rfl

theorem plusReflect_involutive : Function.Involutive (plusReflect a b M) :=
  (plusReflect a b M).symm_apply_apply

/-- The strict half opposite the bottom and left ports. -/
def plusFar (v : GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M) : Prop :=
  a+b+a < v.1.1.val + v.1.2.val + 1

theorem plusFar_reflect (v : GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M) :
    plusFar a b M (plusReflect a b M v) ↔ ¬ plusFar a b M v ∧ plusReflect a b M v ≠ v := by
  rcases v with ⟨⟨i, j⟩, t⟩
  simp only [plusFar, plusReflect_apply, ne_eq, Prod.mk.injEq, and_true, Fin.ext_iff, Fin.val_rev]
  omega

/-- The edge permutation includes every temporal bond on every rod. -/
def plusReflectEdge :
    Equiv.Perm (GraphFKEdge (CylinderVertex (a+b+a) (a+b+a)) (CylinderEdge (a+b+a) (a+b+a)) M) :=
  Equiv.sumCongr (Equiv.prodCongr (plusReflectSpatialEdge a b) (Equiv.refl _))
    (plusReflect a b M)

theorem plusReflect_endpoints
    (e : GraphFKEdge (CylinderVertex (a+b+a) (a+b+a)) (CylinderEdge (a+b+a) (a+b+a)) M) :
    (graphFKSrc cylinderSrc (plusReflectEdge a b M e) =
        plusReflect a b M (graphFKSrc cylinderSrc e) ∧
      graphFKDst cylinderDst (plusReflectEdge a b M e) =
        plusReflect a b M (graphFKDst cylinderDst e)) ∨
    (graphFKSrc cylinderSrc (plusReflectEdge a b M e) =
        plusReflect a b M (graphFKDst cylinderDst e) ∧
      graphFKDst cylinderDst (plusReflectEdge a b M e) =
        plusReflect a b M (graphFKSrc cylinderSrc e)) := by
  rcases e with ⟨e, t⟩ | ⟨x, t⟩
  · exact Or.inr ⟨congrArg (·, t) (plusReflectSpatialEdge_src a b e),
      congrArg (·, t) (plusReflectSpatialEdge_dst a b e)⟩
  · exact Or.inl ⟨rfl, rfl⟩

end TFIMCKG
