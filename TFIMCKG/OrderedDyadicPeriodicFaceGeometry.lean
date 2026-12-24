module
public import TFIMCKG.OrderedDyadicPeriodicFacePatch
public import TFIMCKG.OrderedCenteredTrotterSupRange
public import TFIMCKG.OrderedAnnulusReferencePhysicalRadial
public import TFIMCKG.OrderedFKRegisteredOutgoing

/-! The literal outgoing rectangle labels the intended short and
long radial endpoints in the original periodic metric. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedDyadicPeriodic_source_radius {L : ℕ} [NeZero L] (A s M : ℕ)
    (h : 2*orderedDyadicFaceDepth A s+3≤L) (x : Site L)
    (u : OrderedRectSite (orderedDyadicFaceWidth A s) (orderedDyadicFaceDepth A s))
    (hu : orderedDyadicFaceSource A s u) :
    orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) (orderedDyadicPeriodicV A s M h x (u,0))≤s/4 := by
  let H := orderedDyadicFaceDepth A s
  let z := orderedDyadicFaceToSquareV A s M (u,0)
  have he := orderedTorusCenterChart_metric_at_center h M (x,(0 : Fin (M+1))) z
  change orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) (orderedDyadicPeriodicV A s M h x (u,0)) =
    orderedTrotterSupMetric .free (criticalBoxCenter H,0) z at he
  rw [he,←orderedAnnulusRadius_eq_free_sup H M z 0]
  obtain ⟨hY,hX,hX'⟩ := orderedDyadicFaceSource_coord A s u hu
  change max (max (0+u.1.val-H) (H-(0+u.1.val))) (max ((H+u.2.val)-H) (H-(H+u.2.val)))≤s/4
  omega

theorem orderedDyadicPeriodic_target_radius {L : ℕ} [NeZero L] (A s M : ℕ)
    (h : 2*orderedDyadicFaceDepth A s+3≤L) (x : Site L)
    (u : OrderedDyadicRefVertex A s M) (hu : orderedDyadicFaceTarget A s u.1) :
    2*s≤orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) (orderedDyadicPeriodicV A s M h x u) := by
  let H := orderedDyadicFaceDepth A s
  let z := orderedDyadicFaceToSquareV A s M u
  have he := orderedTorusCenterChart_metric_at_center h M (x,(0 : Fin (M+1))) z
  change orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) (orderedDyadicPeriodicV A s M h x u) =
    orderedTrotterSupMetric .free (criticalBoxCenter H,0) z at he
  rw [he,←orderedAnnulusRadius_eq_free_sup H M z 0]
  have hY : u.1.2.val=2*s := (Finset.mem_filter.mp hu).2.1
  exact (show 2*s≤(H+u.1.2.val)-H by omega).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem orderedDyadicPeriodic_face_to_actual {L : ℕ} [NeZero L] (A s M : ℕ)
    (h : 2*orderedDyadicFaceDepth A s+3≤L) (x : Site L)
    (R : Set (FKTrotterVertex L M)) (w : FKTrotterEdge L M .periodic→Bool)
    (hFit : ∀ z,orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) z≤orderedDyadicFaceDepth A s→ z∈R)
    (hFace : orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst
      (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) (w∘orderedDyadicPeriodicE A s M h x)) :
    orderedFKRadialLongFace fkTrotterSrc fkTrotterDst
      (orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))))
      (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈R) w) s := by
  let v := orderedDyadicPeriodicV A s M h x
  let e := orderedDyadicPeriodicE A s M h x
  have hE := orderedDyadicPeriodic_incidence A s M h x
  have hV (u : OrderedDyadicRefVertex A s M) : v u∈R := by
    apply hFit
    apply (orderedCenteredSup_chart_range h M (x,(0 : Fin (M+1))) (v u)).mp
    exact ⟨orderedDyadicFaceToSquareV A s M u,rfl⟩
  have hR (f : OrderedDyadicRefEdge A s M) : fkTrotterSrc (e f)∈R∧fkTrotterDst (e f)∈R := by
    rcases hE f with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact ⟨(show v (graphFKSrc orderedRectBondSrc f)=fkTrotterSrc (e f) from hs) ▸ hV _,
        (show v (graphFKDst orderedRectBondDst f)=fkTrotterDst (e f) from hd) ▸ hV _⟩
    · exact ⟨(show v (graphFKDst orderedRectBondDst f)=fkTrotterSrc (e f) from hd) ▸ hV _,
        (show v (graphFKSrc orderedRectBondSrc f)=fkTrotterDst (e f) from hs) ▸ hV _⟩
  exact orderedFKRegisteredFace_implies_longFace M orderedRectBondSrc orderedRectBondDst fkTrotterSrc
    fkTrotterDst (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) v e R _ s w hE hR
    (orderedDyadicPeriodic_source_radius A s M h x) (orderedDyadicPeriodic_target_radius A s M h x) hFace

end TFIMCKG
