module

public import TFIMCKG.NewResults.Lift.Chart

/-!
# The winding cut from the face at a common rod

Appendix J.9.4, p. 141, L5400–5409. Label each face by its lower
left corner. The positive horizontal dual step crosses the vertical
primal edge at the next column, so the radial cut is open on the
left and closed on the right in cyclic coordinates.
-/

@[expose] public section
namespace TFIMCKG

variable {w n : ℕ}

/-- Mark the primal edges crossed by the first `w / 2` positive dual
steps from face `z`. Temporal copies are marked using `spatialSeam`. -/
def radialCut (z : CylinderVertex w n) : CylinderEdge w n → Bool
  | .inl _ => false
  | .inr (x,y) => decide (y = z.2 ∧ 1 ≤ (x - z.1).val ∧ (x - z.1).val ≤ w / 2)

variable [NeZero w]

/-- The column of the last face of the radial cut. -/
def cutColumn (z : CylinderVertex w n) : Fin w := cutLevel (z.2,z.1)

theorem ne_cutColumn (hw : 2 ≤ w) (z : CylinderVertex w n) : z.1 ≠ cutColumn z :=
  ne_cutLevel hw (z.2,z.1)

/-- A confined shell avoids the opposite column and the three rows
at or adjacent to the opposite level of the chart. -/
def OuterFree [NeZero n] (z a : CylinderVertex w n) : Prop :=
  a.1 ≠ cutColumn z ∧ a.2 ≠ cutLevel z ∧
  finRotate n a.2 ≠ cutLevel z ∧ finRotate n (cutLevel z) ≠ a.2

end TFIMCKG
