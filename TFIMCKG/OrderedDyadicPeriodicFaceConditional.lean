module
public import TFIMCKG.OrderedDyadicPeriodicFaceRegistration
public import TFIMCKG.OrderedPeriodicThinTerm
public import TFIMCKG.OrderedFKFaceWireSupplier
public import TFIMCKG.OrderedFKPosteriorSeparatedArms

/-! The registered face comparison pays the actual outward-arm
deficit under an arbitrary exterior condition in the same graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

def orderedPeriodicLongFaceMissing {L M : ℕ} (x : Site L) (R : Set (FKTrotterVertex L M))
    (s : ℕ) (w : OrderedPeriodicBits L M) : Prop :=
  ¬orderedFKRadialLongFace fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))))
    (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈R) w) s

theorem orderedDyadicPeriodic_face_failure_conditional
    {L : ℕ} [NeZero L] (A s M : ℕ) (h : 2*orderedDyadicFaceDepth A s+3≤L)
    (x : Site L) (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (R : Set (FKTrotterVertex L M)) (P : OrderedPeriodicBits L M→Prop)
    (hFit : ∀ z,orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) z≤orderedDyadicFaceDepth A s→ z∈R)
    (hP : OrderedFKReadsOn (orderedFKRegionBonds fkTrotterSrc fkTrotterDst R)ᶜ P)
    (hFree : orderedMeshFaceArmFailure orderedRectBondSrc orderedRectBondDst
      (fun _=>K) g (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) M≤δ)
    (hPos : OrderedPeriodicOutsidePositive K g P) :
    OrderedPeriodicCondCeiling K g P (orderedPeriodicLongFaceMissing x R s) δ := by
  let S := orderedDyadicPeriodicRegisteredSlice A s M h x K g
  let F := fun a : OrderedDyadicRefEdge A s M→Bool =>
    ¬orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst
      (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) a
  have hRead : OrderedFKReadsOn (Set.range S.e)ᶜ P :=
    orderedFKReadsOn_mono (Set.compl_subset_compl.mpr (orderedDyadicPeriodicEdge_supported A s M h x R hFit)) hP
  let N := orderedDyadicFaceWidth A s
  let H := orderedDyadicFaceDepth A s
  let I : MeasurableSpace (OrderedRectBond N H ⊕ OrderedRectSite N H) := ⊤
  letI : MeasurableSpace (OrderedRectBond N H ⊕ OrderedRectSite N H) := I
  let Sg : MeasurableSingletonClass (OrderedRectBond N H ⊕ OrderedRectSite N H) := ⟨fun _=>trivial⟩
  letI : MeasurableSingletonClass (OrderedRectBond N H ⊕ OrderedRectSite N H) := Sg
  let u := orderedDyadicRefSrc A s M
  let v := orderedDyadicRefDst A s M
  let j := orderedDyadicRefJ A s M K g
  have hRef := orderedFK_faceWire_bound_of_free orderedRectBondSrc orderedRectBondDst
    (fun _=>K) (fun _=>hK) g hg (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) M δ hFree
  have hWire : OrderedUniformWireUpper u v j (orderedRegisteredIndicator F) δ := by
    have he : (orderedRegisteredIndicator F) =
        orderedMeshFaceFailureIndicator orderedRectBondSrc orderedRectBondDst
          (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) := by
      funext a
      by_cases ha : orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst
        (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) a <;>
        simp [orderedRegisteredIndicator,orderedMeshFaceFailureIndicator,F,ha]
    rw [he]
    exact hRef
  refine orderedPeriodic_condTest_of_wire_and_sub L M K g hK hg u v j S P _ F δ hRead hPos hWire ?_
  intro w hw hFace
  exact hw (orderedDyadicPeriodic_face_to_actual A s M h x R w hFit hFace)

end TFIMCKG
