module

public import TFIMCKG.NewResults.Rods.PairMesh

/-! The physical two-slice limit in Appendix L.2.7, pp. 160–161, L5877.
On each even mesh the observable reads the same two times on the Poisson
bridge. Only the spatial action needs a Riemann limit. -/

public section
namespace TFIMCKG

open MeasureTheory Filter
open scoped Topology NNReal

/-- Every real test of the two exact slots converges to its expectation under
the physical rod law, with the halfway configuration as the first argument. -/
theorem pairMeshMean_tendsto_rod (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}
    (hL : 0 < L) (hg : 0 < g) (f : SpinConfig (Site L) → SpinConfig (Site L) → ℝ) :
    Tendsto (fun n => pairMeshMean L b K g n f) atTop
      (𝓝 (∫ ω, f (rodSnapshot ⟨1/2, by norm_num⟩ ω) (rodSnapshot 0 ω)
        ∂rodMeasure L b K ⟨g,hg.le⟩)) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let r : ℝ≥0 := ⟨g, hg.le⟩
  let ν := orderedUniformPoissonWorldline (Site L) r
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum (Site L)) r (orderedUniformPoissonRate_tag (Site L) r)
  let s := spinSpatialSrc (L := L) (b := b)
  let d := spinSpatialDst (L := L) (b := b)
  let c : Empty → Site L := Empty.elim
  let ext : Empty → ℝ → Bool := Empty.elim
  let t : OrderedUnitWorldlineTime := ⟨1/2, by norm_num⟩
  let A (ω : OrderedUnitRodArray (Site L)) := (rodSnapshot t ω, rodSnapshot 0 ω)
  let R := orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath (V := Site L)
  let F (w : OrderedPoissonWorldlineSample (Site L)) := Function.uncurry f (A (R w))
  have hm : Measurable (Function.uncurry f ∘ A) :=
    (measurable_of_countable _).comp ((measurable_rodSnapshot t).prodMk
      (measurable_rodSnapshot 0))
  have hF : Measurable F := hm.comp rodRead_measurable
  obtain ⟨B, hB⟩ := Finite.exists_le (fun p => |Function.uncurry f p|)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ => false, fun _ => false))
  have hFb : ∀ᵐ w ∂ν, |F w| ≤ B := ae_of_all _ fun w => hB (A (R w))
  let E (M : ℕ) (w : OrderedPoissonWorldlineSample (Site L)) :=
    orderedWorldlineSignedMeshEnergy M s d c K ext
      (orderedWorldlineRead orderedPoissonWorldlinePath M w)
  obtain ⟨H⟩ := orderedPoissonPhysicalSignedRiemann ν s d c K ext (fun i => i.elim)
  have ht := orderedWorldlineTiltMean_tendsto ν E (fun _ => F) (rodAction L b K) F
    H.C B hB₀ H.measMesh (fun _ => hF) H.measEnergy hF H.boundMesh (fun _ => hFb)
    H.boundEnergy H.limitEnergy (ae_of_all _ fun _ => tendsto_const_nhds)
  have hM : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have hi : (∫ ω, (Function.uncurry f ∘ A) ω ∂rodMeasure L b K r) =
      orderedWorldlineTiltMean ν (rodAction L b K) F := by
    unfold rodMeasure
    rw [integral_map rodRead_measurable.aemeasurable hm.aestronglyMeasurable]
    exact orderedNormalizedGibbs_integral_eq_tiltMean ν _ F H.measEnergy _
      (fun w => orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) ext)
  change Tendsto _ atTop (𝓝 (∫ ω, (Function.uncurry f ∘ A) ω ∂rodMeasure L b K r))
  rw [hi]
  apply (ht.comp hM).congr
  intro n
  let T (a : SpinConfig (GraphFKVertex (Site L) (2*n+1))) :=
    f (fun x => a (x, pairMeshSlot n)) (fun x => a (x, 0))
  have hT (w : OrderedPoissonWorldlineSample (Site L)) :
      T (orderedWorldlineRead orderedPoissonWorldlinePath (2*n+1) w) = F w := by
    have hz : orderedWorldlineStepTime (2*n+1) 0 = 0 := by simp [orderedWorldlineStepTime]
    simp only [T, orderedWorldlineRead, pairMeshSlot_time, hz]
    rfl
  have hu := orderedWorldlineUnweightedMeshRegistration_actualPoisson s d
    (orderedUniformPoissonRate (Site L) r) (orderedUniformPoissonTag (Site L))
    (orderedUniformPoissonTag_sum (Site L)) r (orderedUniformPoissonRate_tag (Site L) r) hg
  have he := orderedWorldlineSignedMeshRegistration_of_unweighted ν orderedPoissonWorldlinePath
    s d c K g ext hu (2*n+1) T
  have hzero : orderedSignedWorldlineMeshField (2*n+1) K c
      (fun i j => ext i (orderedWorldlineStepTime (2*n+1) j)) = 0 := by
    funext z
    simp [orderedSignedWorldlineMeshField]
  unfold orderedSignedWorldlineMeshMean at he
  simp_rw [hzero, hT] at he
  exact he.symm

end TFIMCKG
