module

public import TFIMCKG.NewResults.Lift.PeriodGrid
public import TFIMCKG.NewResults.Lift.Projection

/-!
# Excluding class (1,0) on a rectangular projection

Appendix J.10.1, p. 144, L5476–5482. The vertical period counts
the same signed crossings on the two sides of a face over the integers.
The obstruction applies both to spatial cycles and to a mesh labeling
constant along each spatial rod.
-/

public section
namespace TFIMCKG

namespace SpatialGrid

theorem rectangle_intFlat (w h : ℕ) : (rectangle w h).IntFlat rectangleP := by
  rintro ⟨i,j⟩
  simp only [rectangle_X, rectangleP, Bool.toNat_false, Nat.cast_zero,
    zero_add, add_zero]

/-- Every even subgraph of a spatially flat support with zero horizontal
charge has zero half-winding along the vertical axis. -/
theorem rectangle_spatial_liftBit_eq_zero {w h : ℕ} [NeZero w] [NeZero h]
    {P U : CylinderEdge w h → Bool}
    (hU : ∀ D, binaryIncidence cylinderSrc cylinderDst (binaryBit ∘ D) = 0 →
      D ≤ U → seamCharge D rectangleP = 0)
    (hP : binaryIncidence cylinderSrc cylinderDst (binaryBit ∘ P) = 0) (hu : P ≤ U)
    (hq : seamCharge P rectangleQ = 0) :
    liftBit cylinderSrc cylinderDst rectangleP P U = 0 := by
  have H := (rectangle_periods w h).spatial_liftBit_eq_zero (rectangle_intFlat w h)
    (P := P) (U := U)
  rw [rectangle_dst] at H
  exact H hU hP hu hq

end SpatialGrid

open SpatialGrid

/-- On a physical mesh the same conclusion holds when a consistent
sheet labeling depends only on the two spatial coordinates. -/
theorem liftBit_transverseSwap_eq_zero {w h M : ℕ} [NeZero w] [NeZero h]
    {Q : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool}
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0)
    (hq : seamCharge Q (horizontalSwap w h M) = 0) {x : CylinderVertex w h → Bool}
    (hx : fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w h M) Q (fun v => x v.1)) :
    liftBit (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (transverseSwap w h M) Q Q = 0 := by
  have H := (rectangle_periods w h).liftBit_eq_zero (rectangle_intFlat w h) (P := Q) (c := x)
  rw [rectangle_dst, spatialSeam_rectangleP, spatialSeam_rectangleQ] at H
  exact H hQ hq hx

end TFIMCKG
