module
public import TFIMCKG.OrderedFKAmbientTagGeometry

/-! The ambient tagged coordinates exhaust actual lattice sites and
nearest-neighbor bonds, rather than just an abstract countable carrier. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem centeredBothStrict (x y : ℤ) :
    ∃ R : ℕ, -(R:ℤ)<x ∧ x<(R:ℤ) ∧ -(R:ℤ)<y ∧ y<(R:ℤ) := by
  obtain ⟨R,hR⟩ := exists_nat_ge (|x|+|y|+2)
  refine ⟨R, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg x, abs_nonneg y, le_abs_self x, le_abs_self y,
      neg_abs_le x, neg_abs_le y]

private def centeredStrictCoord (R : ℕ) (z : ℤ)
    (hl : -(R:ℤ)<z) (hu : z<(R:ℤ)) : Fin (2*R) :=
  ⟨(z+(R:ℤ)).toNat, by omega⟩

private theorem centeredStrictCoord_value (R : ℕ) (z : ℤ)
    (hl : -(R:ℤ)<z) (hu : z<(R:ℤ)) :
    ((centeredStrictCoord R z hl hu).val:ℤ)-(R:ℤ)=z := by
  change (((z+(R:ℤ)).toNat:ℕ):ℤ)-(R:ℤ)=z
  rw [Int.toNat_of_nonneg (by omega : 0≤z+(R:ℤ))]
  omega

theorem orderedFKAmbient_lattice_site (x y : ℤ) :
    ∃ z : OrderedFKAmbientTag, z.val=Sum.inr (x,y) := by
  obtain ⟨R,hx,ux,hy,uy⟩ := centeredBothStrict x y
  let i := centeredStrictCoord R x hx ux
  let j := centeredStrictCoord R y hy uy
  refine ⟨orderedFKCenteredTag R (.inr (i.castSucc,j.castSucc)),?_⟩
  change Sum.inr (orderedCenteredPhysicalSite R (i.castSucc,j.castSucc)) = Sum.inr (x,y)
  apply congrArg Sum.inr
  exact Prod.ext (centeredStrictCoord_value R x hx ux) (centeredStrictCoord_value R y hy uy)

theorem orderedFKAmbient_lattice_horizontal_bond (x y : ℤ) :
    ∃ z : OrderedFKAmbientTag, z.val=Sum.inl s((x,y),(x+1,y)) := by
  obtain ⟨R,hx,ux,hy,uy⟩ := centeredBothStrict x y
  let i := centeredStrictCoord R x hx ux
  let j := centeredStrictCoord R y hy uy
  refine ⟨orderedFKCenteredTag R (.inl (.inl (i,j.castSucc))),?_⟩
  change Sum.inl s(orderedCenteredPhysicalSite R (i.castSucc,j.castSucc),
      orderedCenteredPhysicalSite R (i.succ,j.castSucc)) = Sum.inl s((x,y),(x+1,y))
  apply congrArg Sum.inl
  apply Sym2.eq_iff.mpr
  have hi : (i.val:ℤ)-(R:ℤ)=x := centeredStrictCoord_value R x hx ux
  have hj : (j.val:ℤ)-(R:ℤ)=y := centeredStrictCoord_value R y hy uy
  refine .inl ⟨Prod.ext hi hj, Prod.ext ?_ hj⟩
  change ((i.val+1:ℕ):ℤ)-(R:ℤ)=x+1
  omega

theorem orderedFKAmbient_lattice_vertical_bond (x y : ℤ) :
    ∃ z : OrderedFKAmbientTag, z.val=Sum.inl s((x,y),(x,y+1)) := by
  obtain ⟨R,hx,ux,hy,uy⟩ := centeredBothStrict x y
  let i := centeredStrictCoord R x hx ux
  let j := centeredStrictCoord R y hy uy
  refine ⟨orderedFKCenteredTag R (.inl (.inr (i.castSucc,j))),?_⟩
  change Sum.inl s(orderedCenteredPhysicalSite R (i.castSucc,j.castSucc),
      orderedCenteredPhysicalSite R (i.castSucc,j.succ)) = Sum.inl s((x,y),(x,y+1))
  apply congrArg Sum.inl
  apply Sym2.eq_iff.mpr
  have hi : (i.val:ℤ)-(R:ℤ)=x := centeredStrictCoord_value R x hx ux
  have hj : (j.val:ℤ)-(R:ℤ)=y := centeredStrictCoord_value R y hy uy
  refine .inl ⟨Prod.ext hi hj, Prod.ext hi ?_⟩
  change ((j.val+1:ℕ):ℤ)-(R:ℤ)=y+1
  omega

end TFIMCKG
