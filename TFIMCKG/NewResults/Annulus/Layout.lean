module

public import TFIMCKG.NewResults.Tile.Elbow
public import TFIMCKG.NewResults.Local.Shell

/-!
# Physical support of the four elbows

Appendix J.6.2, p. 130, L5184, and J.8.1, pp. 134–135, L5283.
Keep the full set of labels for the ring, but use only the plus sites,
the internal free bonds and the joints for physical placement. The
center is the face with lower-left corner `z`.
-/

@[expose] public noncomputable section
namespace TFIMCKG

abbrev ElbowEdge (a b M : ℕ) :=
  FourEdges (CylinderMeshEdge (a+b+a) (a+b+a) M) (Fin b × Fin (M+1))

/-- A supported edge of the elbow ring, including every joint bond. -/
def elbowActive (a b M : ℕ) : ElbowEdge a b M → Prop
  | .inl (_, .inl (e, _)) => plusSpatialCoupling a b 1 e ≠ 0
  | .inl (_, .inr (v, _)) => plusSite a b v
  | .inr _ => True

/-- In each direction the offsets run from `1-r` through `r` when
`r > 0`. At radius zero this set consists of `z` alone. -/
def centeredBox {w n : ℕ} (z : CylinderVertex w n) (r : ℕ) : Set (CylinderVertex w n) :=
  {v | ((v.1 - z.1).val ≤ r ∨ w < (v.1 - z.1).val + r) ∧
       ((v.2 - z.2).val ≤ r ∨ n < (v.2 - z.2).val + r)}

end TFIMCKG
