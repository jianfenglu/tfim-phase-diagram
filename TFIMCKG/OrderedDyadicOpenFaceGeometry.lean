module
public import TFIMCKG.OrderedCenteredOpenSupChart
public import TFIMCKG.OrderedDyadicPeriodicFaceRegistration

/-! Use only the prior reference rectangle-to-open-square map.
Its ambient placement here is in the genuine open mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedDyadicOpenV {L : ℕ} (A s M : ℕ) (x : Site L)
    (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s)) :
    OrderedDyadicRefVertex A s M↪FKTrotterVertex L M :=
  (orderedDyadicFaceToSquareV A s M).trans (orderedOpenCenterVertex h M)

def orderedDyadicOpenE {L : ℕ} (A s M : ℕ) (x : Site L)
    (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s)) :
    OrderedDyadicRefEdge A s M↪FKTrotterEdge L M .free :=
  (orderedDyadicFaceToSquareE A s M).trans (orderedOpenCenterEdge h M)

theorem orderedDyadicOpen_incidence {L : ℕ} (A s M : ℕ) (x : Site L)
    (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s)) :
    OrderedFKSameUndirected (orderedDyadicOpenV A s M x h∘graphFKSrc orderedRectBondSrc)
      (orderedDyadicOpenV A s M x h∘graphFKDst orderedRectBondDst)
      (fkTrotterSrc∘orderedDyadicOpenE A s M x h) (fkTrotterDst∘orderedDyadicOpenE A s M x h) := by
  intro a
  let v := orderedOpenCenterVertex h M
  have h₀ := orderedDyadicFaceToSquare_incidence A s M a
  have h₁ := orderedOpenBoxMesh_incidence _ _ h.fitX h.fitY M (orderedDyadicFaceToSquareE A s M a)
  rcases h₀ with ⟨hs,hd⟩|⟨hs,hd⟩ <;> rcases h₁ with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Or.inl ⟨(congrArg v hs).trans hu,(congrArg v hd).trans hv⟩
  · exact Or.inr ⟨(congrArg v hs).trans hu,(congrArg v hd).trans hv⟩
  · exact Or.inr ⟨(congrArg v hs).trans hv,(congrArg v hd).trans hu⟩
  · exact Or.inl ⟨(congrArg v hs).trans hv,(congrArg v hd).trans hu⟩

theorem orderedDyadicOpen_coupling {L : ℕ} (A s M : ℕ) (x : Site L)
    (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s)) (K g : ℝ)
    (a : OrderedDyadicRefEdge A s M) :
    fkTrotterCoupling K g (orderedDyadicOpenE A s M x h a)=graphFKCoupling M (fun _=>K) g a := by
  rcases a with a|a <;> rfl

theorem orderedDyadicOpen_source_radius {L : ℕ} (A s M : ℕ)
    (x : Site L) (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s))
    (u : OrderedRectSite (orderedDyadicFaceWidth A s) (orderedDyadicFaceDepth A s))
    (hu : orderedDyadicFaceSource A s u) :
    orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) (orderedDyadicOpenV A s M x h (u,0))≤s/4 := by
  let H := orderedDyadicFaceDepth A s
  let z := orderedDyadicFaceToSquareV A s M (u,0)
  have he := orderedOpenCenter_chart_metric h M (0 : Fin (M+1)) z
  change orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) (orderedDyadicOpenV A s M x h (u,0)) =
    orderedTrotterSupMetric .free (criticalBoxCenter H,0) z at he
  rw [he,←orderedAnnulusRadius_eq_free_sup H M z 0]
  obtain ⟨hY,hX,hX'⟩ := orderedDyadicFaceSource_coord A s u hu
  change max (max (0+u.1.val-H) (H-(0+u.1.val))) (max ((H+u.2.val)-H) (H-(H+u.2.val)))≤s/4
  omega

theorem orderedDyadicOpen_target_radius {L : ℕ} (A s M : ℕ)
    (x : Site L) (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s))
    (u : OrderedDyadicRefVertex A s M) (hu : orderedDyadicFaceTarget A s u.1) :
    2*s≤orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) (orderedDyadicOpenV A s M x h u) := by
  let H := orderedDyadicFaceDepth A s
  let z := orderedDyadicFaceToSquareV A s M u
  have he := orderedOpenCenter_chart_metric h M (0 : Fin (M+1)) z
  change orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) (orderedDyadicOpenV A s M x h u) =
    orderedTrotterSupMetric .free (criticalBoxCenter H,0) z at he
  rw [he,←orderedAnnulusRadius_eq_free_sup H M z 0]
  have hY : u.1.2.val=2*s := (Finset.mem_filter.mp hu).2.1
  exact (show 2*s≤(H+u.1.2.val)-H by omega).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem orderedDyadicOpen_face_to_actual {L : ℕ} (A s M : ℕ)
    (x : Site L) (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s))
    (R : Set (FKTrotterVertex L M)) (w : FKTrotterEdge L M .free→Bool)
    (hFit : ∀ z,orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) z≤orderedDyadicFaceDepth A s→ z∈R)
    (hFace : orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst
      (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) (w∘orderedDyadicOpenE A s M x h)) :
    orderedFKRadialLongFace fkTrotterSrc fkTrotterDst
      (orderedTrotterSupMetric .free (x,(0 : Fin (M+1))))
      (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈R) w) s := by
  let v := orderedDyadicOpenV A s M x h
  let e := orderedDyadicOpenE A s M x h
  have hE := orderedDyadicOpen_incidence A s M x h
  have hV (u : OrderedDyadicRefVertex A s M) : v u∈R := by
    apply hFit
    apply (orderedOpenCenter_chart_range h M (0 : Fin (M+1)) (v u)).mp
    exact ⟨orderedDyadicFaceToSquareV A s M u,rfl⟩
  have hR (f : OrderedDyadicRefEdge A s M) : fkTrotterSrc (e f)∈R∧fkTrotterDst (e f)∈R := by
    rcases hE f with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact ⟨(show v (graphFKSrc orderedRectBondSrc f)=fkTrotterSrc (e f) from hs) ▸ hV _,
        (show v (graphFKDst orderedRectBondDst f)=fkTrotterDst (e f) from hd) ▸ hV _⟩
    · exact ⟨(show v (graphFKDst orderedRectBondDst f)=fkTrotterSrc (e f) from hd) ▸ hV _,
        (show v (graphFKSrc orderedRectBondSrc f)=fkTrotterDst (e f) from hs) ▸ hV _⟩
  exact orderedFKRegisteredFace_implies_longFace M orderedRectBondSrc orderedRectBondDst fkTrotterSrc
    fkTrotterDst (orderedDyadicFaceSource A s) (orderedDyadicFaceTarget A s) v e R _ s w hE hR
    (orderedDyadicOpen_source_radius A s M x h) (orderedDyadicOpen_target_radius A s M x h) hFace

end TFIMCKG
