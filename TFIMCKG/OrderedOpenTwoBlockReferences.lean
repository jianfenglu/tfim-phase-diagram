module
public import TFIMCKG.OrderedOpenSeedTrialGeometry
public import TFIMCKG.OrderedNeighborRegisteredTests

/-! Finished registration of every site-level test for one measured
core in the actual open Trotter graph. The only probabilistic
data are the centered free seed, wired annulus estimates, and
unwired free-face crossing estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

abbrev orderedOpenBondLaw := orderedOpenNativeGeometryLaw

abbrev orderedOpenSeamPoint (L M : ℕ) (x : Site L) : FKTrotterVertex L M := (x,0)

structure OrderedOpenNativeBlockReference (L M : ℕ)
    (K g m U C c : ℝ) (S : Set (FKTrotterVertex L M)) (block : Finset (Site L))
    (r T R Uscale Fscale : ℕ) : Prop where
  seed_radius : r≤R
  seed_fits : ∀ x∈block,OrderedOpenCenterFits x R
  seed_region : ∀ x∈block,∀ z,orderedTrotterSupMetric .free (orderedOpenSeamPoint L M x) z≤R→ z∈S
  seed_probability : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
    (orderedReferenceCenteredShortMissing R M r (0 : Fin (M+1)))≤1-3*m/4
  collar_scale : 1≤Uscale
  collar_fits : ∀ x∈block,∀ j,r≤j→ j<T→OrderedOpenCenterFits x (Uscale*j)
  collar_region : ∀ x∈block,∀ j,r≤j→ j<T→∀ z,
    orderedTrotterSupMetric .free (orderedOpenSeamPoint L M x) z≤Uscale*j→ z∈S
  collar_probability : ∀ j,r≤j→ j<T→
    OrderedUniformWireUpper (orderedAnnulusSquareS (Uscale*j) M) (orderedAnnulusSquareD (Uscale*j) M)
      (orderedAnnulusSquareK (Uscale*j) M K g) (orderedAnnulusSquareFailureIndicator (Uscale*j) M j)
      (U/(j:ℝ)^3)
  face_fits : ∀ x∈block,∀ j,r≤j→ j<T→OrderedOpenCenterFits x (orderedDyadicFaceDepth Fscale j)
  face_region : ∀ x∈block,∀ j,r≤j→ j<T→∀ z,
    orderedTrotterSupMetric .free (orderedOpenSeamPoint L M x) z≤orderedDyadicFaceDepth Fscale j→ z∈S
  face_probability : ∀ j,r≤j→ j<T→
    orderedMeshFaceArmFailure orderedRectBondSrc orderedRectBondDst (fun _=>K) g
      (orderedDyadicFaceSource Fscale j) (orderedDyadicFaceTarget Fscale j) M≤C*Real.exp (-c*(j:ℝ))

theorem orderedOpenNativeBlockReference_registered
    {L M : ℕ} (K g m U C c : ℝ) (hK : 0≤K) (hg : 0<g)
    (S : Set (FKTrotterVertex L M)) (block : Finset (Site L))
    (r T R Uscale Fscale : ℕ) (P : (FKTrotterEdge L M .free→Bool)→Prop)
    (hP : OrderedFKReadsOn (orderedFKRegionBonds fkTrotterSrc fkTrotterDst S)ᶜ P)
    (hPos : OrderedOpenNativeOutsidePositive K g P)
    (h : OrderedOpenNativeBlockReference L M K g m U C c S block r T R Uscale Fscale) :
    let color := fun x : Site L=>orderedBlockResidueColor (2*R+1) (by omega) (x.1.val,x.2.val)
    let trial := orderedOpenSeedTrial L M R
    OrderedRegisteredArmBudget fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .free)
      S (orderedOpenSeamPoint L M) block r T color trial (fun j=>Uscale*j)
      (orderedOpenBondLaw L M K g) P m U C c := by
  intro color trial
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact orderedOpenSeedTrial_reads L M R r h.seed_radius S
  · intro x hx
    have hX := h.seed_fits x hx
    change OrderedFKReadsOn (orderedOpenSeedTrial L M R x)ᶜ P
    rw [orderedOpenSeedTrial_eq_of_fit hX]
    exact orderedFKReadsOn_mono (Set.compl_subset_compl.mpr
      (orderedFKOpen_parent_collar_supported M x hX S (h.seed_region x hx))) hP
  · intro x hx y hy hxy hColor
    exact orderedOpenSeedTrials_disjoint_by_color (by omega) (h.seed_fits x hx)
      (h.seed_fits y hy) hxy hColor
  · intro x hx A hRead hA
    have hX := h.seed_fits x hx
    change OrderedFKReadsOn (orderedOpenSeedTrial L M R x)ᶜ A at hRead
    rw [orderedOpenSeedTrial_eq_of_fit hX] at hRead
    exact orderedFKOpen_local_short_conditional_of_seed h.seed_radius M x hX K g _ hK hg S A
      (fun y hy=>h.seed_region x hx y (hy.trans h.seed_radius)) hRead h.seed_probability hA
  · intro j _ _
    simpa only [one_mul] using Nat.mul_le_mul_right j h.collar_scale
  · intro x hx j hj hjT
    exact orderedFKOpen_registered_unique_bound (fun j=>Uscale*j)
      (by simpa only [one_mul] using Nat.mul_le_mul_right j h.collar_scale) M x
      (h.collar_fits x hx j hj hjT) K g (U/(j:ℝ)^3)
      hK hg S P (h.collar_region x hx j hj hjT) hP (h.collar_probability j hj hjT) hPos
  · intro x hx j hj hjT
    change OrderedOpenNativeCondCeiling K g P (orderedOpenNativeLongFaceMissing x S j) (C*Real.exp (-c*(j:ℝ)))
    exact orderedDyadicOpen_face_failure_conditional Fscale j M x (h.face_fits x hx j hj hjT)
      K g (C*Real.exp (-c*(j:ℝ))) hK hg S P (h.face_region x hx j hj hjT) hP
      (h.face_probability j hj hjT) hPos

end TFIMCKG
