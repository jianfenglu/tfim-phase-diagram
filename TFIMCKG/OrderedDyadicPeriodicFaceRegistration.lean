module
public import TFIMCKG.OrderedDyadicPeriodicFaceGeometry
public import TFIMCKG.OrderedFKPosteriorSeparatedArms

/-! The registered face comparison pays the actual outward-arm
deficit under an arbitrary exterior condition in the same graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

abbrev orderedDyadicRefSrc (A s M : ℕ) : OrderedDyadicRefEdge A s M→OrderedDyadicRefVertex A s M :=
  graphFKSrc orderedRectBondSrc
abbrev orderedDyadicRefDst (A s M : ℕ) : OrderedDyadicRefEdge A s M→OrderedDyadicRefVertex A s M :=
  graphFKDst orderedRectBondDst

def orderedDyadicRefJ (A s M : ℕ) (K g : ℝ) : OrderedDyadicRefEdge A s M→ℝ :=
  graphFKCoupling M (fun _=>K) g

def orderedDyadicPeriodicRegisteredSlice {L : ℕ} [NeZero L] (A s M : ℕ)
    (h : 2*orderedDyadicFaceDepth A s+3≤L) (x : Site L) (K g : ℝ) :
    OrderedFKRegisteredSlice (@fkTrotterSrc L M .periodic) fkTrotterDst (fkTrotterCoupling K g)
      (orderedDyadicRefSrc A s M) (orderedDyadicRefDst A s M) (orderedDyadicRefJ A s M K g) where
  v := orderedDyadicPeriodicV A s M h x
  e := orderedDyadicPeriodicE A s M h x
  weight := by
    let e := orderedDyadicPeriodicE A s M h x
    let v := orderedDyadicPeriodicV A s M h x
    let J := fkTrotterCoupling (L:=L) (M:=M) (b:=.periodic) K g
    rw [orderedFKCompareWeight_of_chart e v fkTrotterSrc fkTrotterDst _ _ J
      (orderedDyadicPeriodic_incidence A s M h x)]
    unfold orderedExteriorDomainWeight
    congr 1
    funext b
    rcases b with b|b
    · exact orderedDyadicPeriodic_coupling A s M h x K g b
    · rfl

theorem orderedDyadicPeriodicEdge_supported {L : ℕ} [NeZero L] (A s M : ℕ)
    (h : 2*orderedDyadicFaceDepth A s+3≤L) (x : Site L) (R : Set (FKTrotterVertex L M))
    (hFit : ∀ z,orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) z≤orderedDyadicFaceDepth A s→ z∈R) :
    Set.range (orderedDyadicPeriodicE A s M h x)⊆orderedFKRegionBonds fkTrotterSrc fkTrotterDst R := by
  rintro _ ⟨f,rfl⟩
  let v := orderedDyadicPeriodicV A s M h x
  have hV (u : OrderedDyadicRefVertex A s M) : v u∈R := by
    apply hFit
    apply (orderedCenteredSup_chart_range h M (x,(0 : Fin (M+1))) (v u)).mp
    exact ⟨orderedDyadicFaceToSquareV A s M u,rfl⟩
  rcases orderedDyadicPeriodic_incidence A s M h x f with ⟨hs,hd⟩|⟨hs,hd⟩
  · exact ⟨(show v (orderedDyadicRefSrc A s M f)=fkTrotterSrc (orderedDyadicPeriodicE A s M h x f) from hs) ▸ hV _,
      (show v (orderedDyadicRefDst A s M f)=fkTrotterDst (orderedDyadicPeriodicE A s M h x f) from hd) ▸ hV _⟩
  · exact ⟨(show v (orderedDyadicRefDst A s M f)=fkTrotterSrc (orderedDyadicPeriodicE A s M h x f) from hd) ▸ hV _,
      (show v (orderedDyadicRefSrc A s M f)=fkTrotterDst (orderedDyadicPeriodicE A s M h x f) from hs) ▸ hV _⟩

end TFIMCKG
