module
public import TFIMCKG.OrderedFiniteWavePeierls
public import TFIMCKG.OrderedFKSeparatedWaveCost

/-! The separated closed-edge event is evaluated on the actual
time-zero seam of the same joint bond-spin system. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedFKMeasuredJoint_eq_actual_wave {I : Type*}
    (L M : ℕ) (b : Boundary) (K g : ℝ) (blocks : I→Bool→Finset (Site L)) (S : Finset I) :
    orderedFKNormalizedJointClosed (@fkTrotterSrc L M b) fkTrotterDst
      (fkTrotterCoupling K g) blocks (fun x=>(x,0)) S =
    orderedFiniteWaveEventMass L b K g M
      (fun z=>∀ i∈S,¬∃ k : Bool,∀ t,orderedBlockSpinLabels (blocks i) z t=some k) := by
  unfold orderedFKNormalizedJointClosed orderedFiniteWaveEventMass fkJointSpinAverage
  apply congrArg₂ (·/·)
  · unfold orderedFKClusterBadSpinMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro ω _
    unfold orderedFKMeasuredEdgeClosed fkTrotterSeam
    split <;> simp_all
  · unfold fkFreePartition fkFreeBondMarginal
    exact Finset.sum_comm

end TFIMCKG
