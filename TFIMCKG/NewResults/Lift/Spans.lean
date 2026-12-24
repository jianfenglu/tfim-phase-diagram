module

public import TFIMCKG.NewResults.Lift.Long

/-!
# A root in a component spanning a periodic direction

Appendix J.10.2–3, pp. 144–145, L5488–5504. Record the reach of
the component in the first graph before sampling the donor.
-/

@[expose] public section
namespace TFIMCKG

variable {w n M : ℕ}

/-- The component of `u` visits every level of at least one spatial coordinate. -/
def SpansLevel (P : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool)
    (u : GraphFKVertex (CylinderVertex w n) M) : Prop :=
  (∀ i : Fin w, ∃ y, y.1.1 = i ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P y =
    oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u) ∨
  (∀ i : Fin n, ∃ y, y.1.2 = i ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P y =
    oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u)

theorem carriesLift.spansLevel
    {P : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool}
    {u : GraphFKVertex (CylinderVertex w n) M}
    {x : SpinConfig (GraphFKVertex (CylinderVertex w n) M)}
    (hu : carriesLift (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w n M) (horizontalSwap w n M) P x
      (oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u))
    (hP : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ P) = 0)
    (hx : fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w n M) P x) : SpansLevel P u :=
  carriesLift_visits_levels hP hx hu

end TFIMCKG
