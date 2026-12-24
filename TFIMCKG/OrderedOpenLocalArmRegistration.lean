module
public import TFIMCKG.OrderedFKOpenCenteredSeed
public import TFIMCKG.OrderedAnnulusOpenRegistered
public import TFIMCKG.OrderedDyadicOpenFaceConditional
public import TFIMCKG.OrderedPeriodicLocalArmRegistration
public import TFIMCKG.OrderedBlockResidueColors

/-! Exact posterior support in a literal open comparison chart. The
only reused periodic-lane theorem is the boundary-abstract deletion
of a redundant outer mask where the entire short ball fits. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedFKOpen_parent_collar_supported
    {L B : ℕ} (M : ℕ) (x : Site L) (h : OrderedOpenCenterFits x B)
    (S : Set (FKTrotterVertex L M))
    (hFit : ∀ z,orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) z≤B→ z∈S) :
    Set.range (orderedOpenCenterEdge h M)⊆
      orderedFKRegionBonds fkTrotterSrc fkTrotterDst S := by
  intro e he
  obtain ⟨hs,hd⟩ := (orderedOpenBoxMesh_range _ _ h.fitX h.fitY M e).mp he
  exact ⟨hFit _ ((orderedOpenCenter_chart_range h M (0 : Fin (M+1)) _).mp hs),
    hFit _ ((orderedOpenCenter_chart_range h M (0 : Fin (M+1)) _).mp hd)⟩

theorem orderedFKOpen_registered_unique_bound
    {L n : ℕ} (collar : ℕ→ℕ) (hn : n≤collar n) (M : ℕ) (x : Site L)
    (h : OrderedOpenCenterFits x (collar n))
    (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (S : Set (FKTrotterVertex L M)) (P : (FKTrotterEdge L M .free→Bool)→Prop)
    (hFit : ∀ y,orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) y≤collar n→ y∈S)
    (hP : OrderedFKReadsOn (orderedFKRegionBonds fkTrotterSrc fkTrotterDst S)ᶜ P)
    (hLocal : OrderedUniformWireUpper (orderedAnnulusSquareS (collar n) M) (orderedAnnulusSquareD (collar n) M)
      (orderedAnnulusSquareK (collar n) M K g) (orderedAnnulusSquareFailureIndicator (collar n) M n) δ)
    (hPos : OrderedOpenNativeOutsidePositive K g P) :
    let q := (x,(0 : Fin (M+1)))
    OrderedOpenNativeCondCeiling K g P
      (orderedFKRegUniqueFailure fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .free) S
        q collar n) δ := by
  intro q
  have hRead := orderedFKReadsOn_mono
    (Set.compl_subset_compl.mpr (orderedFKOpen_parent_collar_supported M x h S hFit)) hP
  have hRef := orderedAnnulusOpen_conditional_of_mesh hn M x h K g δ hK hg P hLocal hRead hPos
  refine orderedOpenNative_condTest_imp L M K g hK hg P _ _ δ hPos ?_ hRef
  intro w hBad
  have hMask :
      orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst
        (fun z=>orderedTrotterSupMetric .free q z≤collar n)
        (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈S) w) =
      orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst
        (fun z=>orderedTrotterSupMetric .free q z≤collar n) w := by
    funext e
    by_cases h : orderedTrotterSupMetric .free q (fkTrotterSrc e)≤collar n ∧
      orderedTrotterSupMetric .free q (fkTrotterDst e)≤collar n
    · have h' := And.intro (hFit _ h.1) (hFit _ h.2)
      simp [orderedAnnulusRegionMask,h,h']
    · simp [orderedAnnulusRegionMask,h]
  unfold orderedFKRegUniqueFailure at hBad
  rwa [hMask] at hBad

theorem orderedFKOpen_local_short_conditional_of_seed
    {L R r : ℕ} (hr : r≤R) (M : ℕ) (x : Site L) (h : OrderedOpenCenterFits x R)
    (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (S : Set (FKTrotterVertex L M)) (P : (FKTrotterEdge L M .free→Bool)→Prop)
    (hFit : ∀ y,orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) y≤r→ y∈S)
    (hRead : OrderedFKReadsOn (Set.range (orderedOpenCenterEdge h M))ᶜ P)
    (hSeed : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r (0 : Fin (M+1)))≤δ)
    (hPos : OrderedOpenNativeOutsidePositive K g P) :
    let q := fun z : Site L=>(z,(0 : Fin (M+1)))
    OrderedOpenNativeCondCeiling K g P (fun w=>¬orderedFKBlockLocalArm fkTrotterSrc fkTrotterDst
      (orderedTrotterSupMetric .free) w S q r x) δ := by
  intro q
  have hRef := orderedFKOpen_short_conditional_of_seed hr M (q x) h K g hK hg P δ hSeed hRead hPos
  refine orderedOpenNative_condTest_imp L M K g hK hg P _ _ δ hPos ?_ hRef
  intro w hw
  exact (not_congr (orderedFKLocalArm_full_of_fit fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .free) w S q r x hFit)).mp hw

end TFIMCKG
