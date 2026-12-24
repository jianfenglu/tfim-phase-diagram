module
public import TFIMCKG.OrderedAnnulusBottomSupportedStraight

/-! Clock-preserving physical square quarter-turn. Vertical spatial
bonds reverse their chosen orientation; temporal bonds do not. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedSquareQuarterSites (L : ℕ) : OrderedRectSite L L ≃ OrderedRectSite L L where
  toFun u := (u.2.rev,u.1)
  invFun u := (u.2,u.1.rev)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

def orderedSquareQuarterBonds (L : ℕ) : OrderedRectBond L L ≃ OrderedRectBond L L where
  toFun
    | .inl (x,y) => .inr (y.rev,x)
    | .inr (x,y) => .inl (y.rev,x)
  invFun
    | .inl (x,y) => .inr (y,x.rev)
    | .inr (x,y) => .inl (y,x.rev)
  left_inv := by rintro (⟨x,y⟩|⟨x,y⟩) <;> simp
  right_inv := by rintro (⟨x,y⟩|⟨x,y⟩) <;> simp

def orderedSquareQuarterMeshSites (L M : ℕ) :
    OrderedAnnulusRectVertex L L M ≃ OrderedAnnulusRectVertex L L M :=
  Equiv.prodCongr (orderedSquareQuarterSites L) (Equiv.refl _)

def orderedSquareQuarterMeshBonds (L M : ℕ) :
    OrderedAnnulusRectEdge L L M ≃ OrderedAnnulusRectEdge L L M :=
  Equiv.sumCongr (Equiv.prodCongr (orderedSquareQuarterBonds L) (Equiv.refl _))
    (orderedSquareQuarterMeshSites L M)

theorem orderedSquareQuarterMesh_incidence (L M : ℕ) (i : OrderedAnnulusRectEdge L L M) :
    let e := orderedSquareQuarterMeshBonds L M
    let v := orderedSquareQuarterMeshSites L M
    (v (graphFKSrc orderedRectBondSrc i) = graphFKSrc orderedRectBondSrc (e i) ∧
      v (graphFKDst orderedRectBondDst i) = graphFKDst orderedRectBondDst (e i)) ∨
    (v (graphFKSrc orderedRectBondSrc i) = graphFKDst orderedRectBondDst (e i) ∧
      v (graphFKDst orderedRectBondDst i) = graphFKSrc orderedRectBondSrc (e i)) := by
  rcases i with ⟨(⟨x,y⟩|⟨x,y⟩),t⟩|⟨⟨x,y⟩,t⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · apply Or.inr
    constructor
    · change ((y.castSucc.rev,x),t) = ((y.rev.succ,x),t)
      rw [Fin.rev_castSucc]
    · change ((y.succ.rev,x),t) = ((y.rev.castSucc,x),t)
      rw [Fin.rev_succ]
  · exact Or.inl ⟨rfl,rfl⟩

theorem orderedSquareQuarterMesh_coordinates (j M : ℕ) (u : OrderedSquareMeshVertex j M) :
    let z := orderedSquareQuarterMeshSites (2*j) M u
    (z.1.1.val,z.1.2.val) = orderedAnnulusTurn j (u.1.1.val,u.1.2.val) ∧ z.2 = u.2 := by
  obtain ⟨⟨x,y⟩,t⟩ := u
  refine ⟨?_,rfl⟩
  change (y.rev.val,x.val) = (2*j-y.val,x.val)
  simp [Fin.val_rev]

end TFIMCKG
