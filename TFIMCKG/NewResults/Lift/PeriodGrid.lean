module

public import TFIMCKG.NewResults.Lift.Torus
public import TFIMCKG.NewResults.Currents.Contact
public import TFIMCKG.NewResults.Currents.Period

/-!
# The two spatial periods of a rectangular torus

Appendix J.10.1, p. 144, L5476–5482. The longitudinal direction in
the lift is the second cylinder coordinate. Its seam is the first
period test, and the first cylinder coordinate supplies the other test.
-/

@[expose] public section
namespace TFIMCKG.SpatialGrid

variable {w h : ℕ}

/-- The two positive cyclic steps on a rectangular spatial grid. -/
def rectangle (w h : ℕ) : SpatialGrid (CylinderVertex w h) where
  X := Equiv.prodCongr (finRotate w) (Equiv.refl _)
  Y := Equiv.prodCongr (Equiv.refl _) (finRotate h)
  commute _ := rfl
  connected := by
    rintro f hx hy ⟨i,j⟩ ⟨k,l⟩
    exact ((square w).connected (fun r => f (r.1,j))
      (fun r => hx (r.1,j)) (fun _ => rfl) (i,i) (k,k)).trans
        ((square h).connected (fun r => f (k,r.2))
          (fun _ => rfl) (fun r => hy (k,r.2)) (j,j) (l,l))

@[simp] theorem rectangle_X (i : Fin w) (j : Fin h) :
    (rectangle w h).X (i,j) = (finRotate w i,j) := rfl

@[simp] theorem rectangle_Y (i : Fin w) (j : Fin h) :
    (rectangle w h).Y (i,j) = (i,finRotate h j) := rfl

theorem rectangle_dst (w h : ℕ) : (rectangle w h).dst = cylinderDst := by
  funext e
  cases e <;> rfl

/-- The vertical seam, along the axis whose period is doubled. -/
def rectangleP : CylinderEdge w h → Bool
  | .inl _ => false
  | .inr (_,j) => wrap j

/-- The horizontal seam, pulled back to both sheets. -/
def rectangleQ : CylinderEdge w h → Bool
  | .inl (i,_) => wrap i
  | .inr _ => false

theorem spatialSeam_rectangleP (w h M : ℕ) :
    spatialSeam (R := CylinderVertex w h) rectangleP = transverseSwap w h M := by
  funext e
  rcases e with ⟨u | v, t⟩ | v <;> rfl

theorem spatialSeam_rectangleQ (w h M : ℕ) :
    spatialSeam (R := CylinderVertex w h) rectangleQ = horizontalSwap w h M := by
  funext e
  rcases e with ⟨u | v, t⟩ | v <;> rfl

/-- The two seams have no self-pairing and intersect once. -/
theorem rectangle_periods (w h : ℕ) [NeZero w] [NeZero h] :
    (rectangle w h).Periods rectangleP rectangleQ := by
  have total (n : ℕ) [NeZero n] : ∑ i : Fin n, binaryBit (wrap i) = 1 := by
    simp only [binaryBit, wrap_eq_true_iff, Fintype.sum_ite_eq']
  constructor
  · rintro ⟨i,j⟩
    simp only [Function.comp_apply, rectangle_X, rectangle_Y, rectangleP, binaryBit_false,
      zero_add, ZModModule.add_self]
  · rintro ⟨i,j⟩
    simp only [Function.comp_apply, rectangle_X, rectangle_Y, rectangleQ, binaryBit_false,
      add_zero, ZModModule.add_self]
  all_goals
    simp only [cup, Fintype.sum_prod_type, Function.comp_apply, rectangle_X, rectangle_Y,
      rectangleP, rectangleQ, binaryBit_false, mul_zero, zero_mul, add_zero, zero_add,
      Finset.sum_const_zero, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul, mul_one]

end TFIMCKG.SpatialGrid
