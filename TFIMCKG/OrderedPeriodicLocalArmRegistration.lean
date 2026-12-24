module
public import TFIMCKG.OrderedFKTorusCenteredSeed
public import TFIMCKG.OrderedAnnulusPeriodicRegistered
public import TFIMCKG.OrderedDyadicPeriodicFaceConditional
public import TFIMCKG.OrderedNeighborRegisteredTests

/-! Actual localization of the three per-site FK events to their
registered box; their common exterior posterior is not changed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedFKLocalArm_full_of_fit {V E X : Type*}
    (s d : E→V) (dist : V→V→ℕ) (w : E→Bool) (R : Set V) (query : X→V) (r : ℕ) (x : X)
    (hR : ∀ y,dist (query x) y≤r→ y∈R) :
    orderedFKBlockLocalArm s d dist w R query r x↔orderedFKRadialArm s d (dist (query x)) w (query x) r := by
  have hEq :
      orderedAnnulusRegionMask s d (fun y=>dist (query x) y≤r)
        (orderedAnnulusRegionMask s d (·∈R) w) =
      orderedAnnulusRegionMask s d (fun y=>dist (query x) y≤r) w := by
    funext e
    by_cases h : dist (query x) (s e)≤r ∧ dist (query x) (d e)≤r
    · have h' : s e∈R∧d e∈R := ⟨hR _ h.1,hR _ h.2⟩
      simp [orderedAnnulusRegionMask,h,h']
    · simp [orderedAnnulusRegionMask,h]
  unfold orderedFKBlockLocalArm orderedFKRadialArm
  rw [hEq]

theorem orderedFKPeriodic_seed_missing_reads
    {L R r : ℕ} [NeZero L] (h : 2*R+3≤L) (hr : r≤R) (M : ℕ) (x : Site L)
    (S : Set (FKTrotterVertex L M))
    (hFit : ∀ y,orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) y≤r→ y∈S) :
    let q := (x,(0 : Fin (M+1)))
    let e := orderedTorusCompareEdge h M (orderedTorusCenterOffset h x)
    OrderedFKReadsOn (Set.range e) (fun w=>¬orderedFKBlockLocalArm fkTrotterSrc fkTrotterDst
      (orderedTrotterSupMetric .periodic) w S (fun z : Site L=>(z,q.2)) r x) := by
  intro q e w w' he
  have heq : w∘e=w'∘e := funext (fun a=>he (e a) ⟨a,rfl⟩)
  have h1 := orderedCenteredSup_radialArm_eq h hr M q w
  have h2 := orderedCenteredSup_radialArm_eq h hr M q w'
  dsimp only at h1 h2
  change _ ↔ orderedFKRadialArm fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .periodic q) w q r at h1
  change _ ↔ orderedFKRadialArm fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .periodic q) w' q r at h2
  rw [show w∘(orderedCenteredSup_radialChart h M q).edge =
    w'∘(orderedCenteredSup_radialChart h M q).edge from heq] at h1
  have hL := orderedFKLocalArm_full_of_fit fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .periodic) w S (fun z : Site L=>(z,q.2)) r x hFit
  have hR := orderedFKLocalArm_full_of_fit fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .periodic) w' S (fun z : Site L=>(z,q.2)) r x hFit
  exact not_congr (hL.trans (h1.symm.trans (h2.trans hR.symm)))

theorem orderedFKPeriodic_parent_collar_supported
    {L B : ℕ} [NeZero L] (h : 2*B+3≤L) (M : ℕ) (x : Site L)
    (S : Set (FKTrotterVertex L M))
    (hFit : ∀ z,orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) z≤B→ z∈S) :
    Set.range (orderedTorusCompareEdge h M (orderedTorusCenterOffset h x))⊆
      orderedFKRegionBonds fkTrotterSrc fkTrotterDst S := by
  intro e he
  obtain ⟨hs,hd⟩ := (orderedTorusCompareEdge_range h M (orderedTorusCenterOffset h x) e).mp he
  exact ⟨hFit _ ((orderedCenteredSup_chart_range h M (x,(0 : Fin (M+1))) _).mp hs),
    hFit _ ((orderedCenteredSup_chart_range h M (x,(0 : Fin (M+1))) _).mp hd)⟩

theorem orderedFKPeriodic_registered_unique_bound
    {L n : ℕ} [NeZero L] (collar : ℕ→ℕ) (h : 2*collar n+3≤L) (hn : n≤collar n) (M : ℕ) (x : Site L)
    (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (S : Set (FKTrotterVertex L M)) (P : (FKTrotterEdge L M .periodic→Bool)→Prop)
    (hFit : ∀ y,orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) y≤collar n→ y∈S)
    (hP : OrderedFKReadsOn (orderedFKRegionBonds fkTrotterSrc fkTrotterDst S)ᶜ P)
    (hLocal : OrderedUniformWireUpper (orderedAnnulusSquareS (collar n) M) (orderedAnnulusSquareD (collar n) M)
      (orderedAnnulusSquareK (collar n) M K g) (orderedAnnulusSquareFailureIndicator (collar n) M n) δ)
    (hPos : OrderedPeriodicOutsidePositive K g P) :
    let q := (x,(0 : Fin (M+1)))
    OrderedPeriodicCondCeiling K g P
      (orderedFKRegUniqueFailure fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .periodic) S
        q collar n) δ := by
  intro q
  have hRead := orderedFKReadsOn_mono
    (Set.compl_subset_compl.mpr (orderedFKPeriodic_parent_collar_supported h M x S hFit)) hP
  have hRef := orderedAnnulusPeriodic_conditional_of_mesh h hn M x K g δ hK hg P hLocal hRead hPos
  refine orderedPeriodic_condTest_imp L M K g hK hg P _ _ δ hPos ?_ hRef
  intro w hBad
  have hMask :
      orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst
        (fun z=>orderedTrotterSupMetric .periodic q z≤collar n)
        (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈S) w) =
      orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst
        (fun z=>orderedTrotterSupMetric .periodic q z≤collar n) w := by
    funext e
    by_cases h : orderedTrotterSupMetric .periodic q (fkTrotterSrc e)≤collar n ∧
      orderedTrotterSupMetric .periodic q (fkTrotterDst e)≤collar n
    · have h' := And.intro (hFit _ h.1) (hFit _ h.2)
      simp [orderedAnnulusRegionMask,h,h']
    · simp [orderedAnnulusRegionMask,h]
  unfold orderedFKRegUniqueFailure at hBad
  rwa [hMask] at hBad

end TFIMCKG
