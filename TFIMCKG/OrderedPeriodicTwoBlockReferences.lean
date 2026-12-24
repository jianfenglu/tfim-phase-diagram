module
public import TFIMCKG.OrderedPeriodicLocalShortConditional
public import TFIMCKG.OrderedNeighborRegisteredTests

/-! Finished registration of every site-level test for one measured
core in the actual periodic Trotter graph. The only probabilistic
data are the centered free seed, wired annulus estimates, and
unwired free-face crossing estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

abbrev orderedTorusBondLaw := orderedPeriodicGeometryLaw

abbrev orderedTorusSeamPoint (L M : ℕ) (x : Site L) : FKTrotterVertex L M := (x,0)

structure OrderedPeriodicBlockReference (L M : ℕ) [NeZero L]
    (K g m U C c : ℝ) (S : Set (FKTrotterVertex L M)) (block : Finset (Site L))
    (r T R Uscale Fscale : ℕ) : Prop where
  seed_radius : r≤R
  seed_fits : 2*R+3≤L
  seed_inset : ∀ x∈block,R≤x.1.val∧R≤x.2.val∧x.1.val+R<L∧x.2.val+R<L
  seed_region : ∀ x∈block,∀ z,orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) z≤R→ z∈S
  seed_probability : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
    (orderedReferenceCenteredShortMissing R M r (0 : Fin (M+1)))≤1-3*m/4
  collar_scale : 1≤Uscale
  collar_fits : ∀ j,r≤j→ j<T→ 2*(Uscale*j)+3≤L
  collar_region : ∀ x∈block,∀ j,r≤j→ j<T→∀ z,
    orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) z≤Uscale*j→ z∈S
  collar_probability : ∀ j,r≤j→ j<T→
    OrderedUniformWireUpper (orderedAnnulusSquareS (Uscale*j) M) (orderedAnnulusSquareD (Uscale*j) M)
      (orderedAnnulusSquareK (Uscale*j) M K g) (orderedAnnulusSquareFailureIndicator (Uscale*j) M j)
      (U/(j:ℝ)^3)
  face_fits : ∀ j,r≤j→ j<T→ 2*orderedDyadicFaceDepth Fscale j+3≤L
  face_region : ∀ x∈block,∀ j,r≤j→ j<T→∀ z,
    orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) z≤orderedDyadicFaceDepth Fscale j→ z∈S
  face_probability : ∀ j,r≤j→ j<T→
    orderedMeshFaceArmFailure orderedRectBondSrc orderedRectBondDst (fun _=>K) g
      (orderedDyadicFaceSource Fscale j) (orderedDyadicFaceTarget Fscale j) M≤C*Real.exp (-c*(j:ℝ))

theorem orderedPeriodicBlockReference_registered
    {L M : ℕ} [NeZero L] (K g m U C c : ℝ) (hK : 0≤K) (hg : 0<g)
    (S : Set (FKTrotterVertex L M)) (block : Finset (Site L))
    (r T R Uscale Fscale : ℕ) (P : (FKTrotterEdge L M .periodic→Bool)→Prop)
    (hP : OrderedFKReadsOn (orderedFKRegionBonds fkTrotterSrc fkTrotterDst S)ᶜ P)
    (hPos : OrderedPeriodicOutsidePositive K g P)
    (h : OrderedPeriodicBlockReference L M K g m U C c S block r T R Uscale Fscale) :
    let color := fun x : Site L=>orderedBlockResidueColor (2*R+1) (by omega) (x.1.val,x.2.val)
    let trial := fun x : Site L => Set.range (orderedTorusCompareEdge h.seed_fits M (orderedTorusCenterOffset h.seed_fits x))
    OrderedRegisteredArmBudget fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .periodic)
      S (orderedTorusSeamPoint L M) block r T color trial (fun j=>Uscale*j)
      (orderedTorusBondLaw L M K g) P m U C c := by
  intro color trial
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    -- The test only needs the r-ball, so extra sites are harmless.
    -- All measured x are handled by the support proof below; for x
    -- outside the block the same event still depends only on seed bits.
    intro w w' he
    have hMask (z : FKTrotterVertex L M) (hz : orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) z≤r) :=
      orderedCenteredSup_chart_covers h.seed_fits M (orderedTorusSeamPoint L M x) z (hz.trans h.seed_radius)
    have hBits : orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst
          (fun z=>orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) z≤r)
          (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈S) w) =
        orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst
          (fun z=>orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) z≤r)
          (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈S) w') := by
      funext e
      by_cases hc : orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) (fkTrotterSrc e)≤r ∧
        orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M x) (fkTrotterDst e)≤r
      · have hFit := (orderedTorusCompareEdge_range h.seed_fits M (orderedTorusCenterOffset h.seed_fits x) e).mpr
          ⟨hMask _ hc.1,hMask _ hc.2⟩
        simp [orderedAnnulusRegionMask,hc,he e hFit]
      · simp [orderedAnnulusRegionMask,hc]
    unfold orderedFKBlockLocalArm orderedFKRadialArm
    dsimp only
    rw [hBits]
  · intro x hx
    apply orderedFKReadsOn_mono _ hP
    exact Set.compl_subset_compl.mpr (orderedFKPeriodic_parent_collar_supported h.seed_fits M x S (h.seed_region x hx))
  · intro x hx y hy hxy hColor
    obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := h.seed_inset x hx
    obtain ⟨hy₁,hy₂,hy₃,hy₄⟩ := h.seed_inset y hy
    exact orderedPeriodicSeed_disjoint_on_color R (2*R+1) (by omega) h.seed_fits hxy
      ⟨hx₁,hx₂⟩ ⟨hx₃,hx₄⟩ ⟨hy₁,hy₂⟩ ⟨hy₃,hy₄⟩ hColor
  · intro x hx A hRead hA
    exact orderedFKPeriodic_local_short_conditional_of_seed h.seed_fits h.seed_radius M x K g _ hK hg S A
      (fun y hy=>h.seed_region x hx y (hy.trans h.seed_radius)) hRead h.seed_probability hA
  · intro j _ _
    simpa only [one_mul] using Nat.mul_le_mul_right j h.collar_scale
  · intro x hx j hj hjT
    exact orderedFKPeriodic_registered_unique_bound (fun j=>Uscale*j) (h.collar_fits j hj hjT)
      (by simpa only [one_mul] using Nat.mul_le_mul_right j h.collar_scale) M x K g (U/(j:ℝ)^3)
      hK hg S P (h.collar_region x hx j hj hjT) hP (h.collar_probability j hj hjT) hPos
  · intro x hx j hj hjT
    change OrderedPeriodicCondCeiling K g P (orderedPeriodicLongFaceMissing x S j) (C*Real.exp (-c*(j:ℝ)))
    exact orderedDyadicPeriodic_face_failure_conditional Fscale j M (h.face_fits j hj hjT)
      x K g (C*Real.exp (-c*(j:ℝ))) hK hg S P (h.face_region x hx j hj hjT) hP
      (h.face_probability j hj hjT) hPos

end TFIMCKG
