module
public import TFIMCKG.OrderedDyadicOpenFaceRegistration
public import TFIMCKG.OrderedOpenThinTerm
public import TFIMCKG.OrderedFKFaceWireSupplier
public import TFIMCKG.OrderedFKPosteriorSeparatedArms

/-! The registered face comparison pays the actual outward-arm
deficit under an arbitrary exterior condition in the same graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

def orderedOpenNativeLongFaceMissing {L M : ℕ} (x : Site L) (R : Set (FKTrotterVertex L M))
    (s : ℕ) (w : OrderedOpenNativeBits L M) : Prop :=
  ¬orderedFKRadialLongFace fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .free (x,(0 : Fin (M+1))))
    (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈R) w) s

theorem orderedDyadicOpen_face_failure_conditional
    {L : ℕ} (A s M : ℕ) (x : Site L) (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s)) (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (R : Set (FKTrotterVertex L M)) (P : OrderedOpenNativeBits L M→Prop)
    (hFit : ∀ z,orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) z≤orderedDyadicFaceDepth A s→ z∈R)
    (hP : OrderedFKReadsOn (orderedFKRegionBonds fkTrotterSrc fkTrotterDst R)ᶜ P)
    (hFree : orderedMeshFaceArmFailure orderedRectBondSrc orderedRectBondDst
      (fun _=>K) g (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) M≤δ)
    (hPos : OrderedOpenNativeOutsidePositive K g P) :
    OrderedOpenNativeCondCeiling K g P (orderedOpenNativeLongFaceMissing x R s) δ := by
  let S := orderedDyadicOpenRegisteredSlice A s M x h K g
  let F := fun a : OrderedDyadicRefEdge A s M→Bool =>
    ¬orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst
      (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) a
  have hRead : OrderedFKReadsOn (Set.range S.e)ᶜ P :=
    orderedFKReadsOn_mono (Set.compl_subset_compl.mpr (orderedDyadicOpenEdge_supported A s M x h R hFit)) hP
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
  refine orderedOpenNative_condTest_of_wire_and_sub L M K g hK hg u v j S P _ F δ hRead hPos hWire ?_
  intro w hw hFace
  exact hw (orderedDyadicOpen_face_to_actual A s M x h R w hFit hFace)

end TFIMCKG
