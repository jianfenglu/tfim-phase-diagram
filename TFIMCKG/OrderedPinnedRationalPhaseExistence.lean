module
public import TFIMCKG.OrderedPinnedPositiveThermodynamicMonotone
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Data.NNRat.Encodable

/-! Construct actual ordinary rational multitime limits for pinned
plus and minus. This explicitly does not identify the free limit,
construct the infinite random-cluster geometry, or supply real-path
regularity. Compactness yields a cluster measure; exact all-positive
cylinders separate cluster measures, so every finite test converges. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology BoundedContinuousFunction

variable {I : Type} [Countable I]

theorem orderedFiniteRationalObservable_continuous {f : (I→Bool)→ℝ}
    (hf : OrderedFiniteRationalObservable f) : Continuous f := by
  obtain ⟨S,F,rfl⟩ := hf
  have hF : Continuous F := continuous_of_discreteTopology
  exact hF.comp (continuous_pi (fun i => continuous_apply i.val))

theorem orderedPositiveRationalCylinder_probability_continuous (S : Finset I) :
    Continuous (fun μ : ProbabilityMeasure (I→Bool) =>
      (μ : Measure (I→Bool)).real (orderedPositiveRationalCylinder S)) := by
  let D := orderedPositiveRationalCylinder S
  let F : C((I→Bool),ℝ) := ⟨D.indicator 1,
    orderedFiniteRationalObservable_continuous (orderedPositiveRationalCylinder_finite S)⟩
  have h := ProbabilityMeasure.continuous_integral_continuousMap F
  have he (μ : ProbabilityMeasure (I→Bool)) :
      (∫ X,F X ∂(μ : Measure (I→Bool))) = (μ : Measure (I→Bool)).real D := by
    change (∫ X,D.indicator 1 X ∂(μ : Measure (I→Bool)))=_
    exact integral_indicator_one (show MeasurableSet D from orderedPositiveRationalCylinder_measurable S)
  simp_rw [he] at h
  exact h

private theorem orderedClusterPt_nhds_eq {x y : ℝ}
    (h : ClusterPt x (𝓝 y)) : x=y := by
  by_contra hn
  have e : 𝓝 x ⊓ 𝓝 y = (⊥ : Filter ℝ) := (disjoint_nhds_nhds.2 hn).eq_bot
  exact h.ne e

theorem orderedProbabilityMeasure_tendsto_of_positive_limits
    (μs : ℕ→ProbabilityMeasure (I→Bool))
    (h : ∀ S : Finset I,∃ p : ℝ,Tendsto
      (fun n=>(μs n : Measure (I→Bool)).real (orderedPositiveRationalCylinder S)) atTop (𝓝 p)) :
    ∃ μ : ProbabilityMeasure (I→Bool),Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨μ,hμ⟩ := exists_clusterPt_of_compactSpace (Filter.map μs atTop)
  refine ⟨μ, tendsto_nhds_of_unique_mapClusterPt ?_⟩
  intro ν hν
  apply ProbabilityMeasure.toMeasure_injective
  apply orderedPositiveRationalCylinders_ext
  intro S
  obtain ⟨p,hp⟩ := h S
  let F := fun μ : ProbabilityMeasure (I→Bool)=>
    (μ : Measure (I→Bool)).real (orderedPositiveRationalCylinder S)
  have hc : Continuous F := orderedPositiveRationalCylinder_probability_continuous S
  have hp' : Tendsto F (Filter.map μs atTop) (𝓝 p) := by
    rw [tendsto_map'_iff]
    exact hp
  have h1 : F ν=p := orderedClusterPt_nhds_eq (ClusterPt.map hν hc.continuousAt hp')
  have h2 : F μ=p := orderedClusterPt_nhds_eq (ClusterPt.map hμ hc.continuousAt hp')
  exact h1.trans h2.symm

theorem orderedMultitimeCylinder_of_weak
    (μs : ℕ→ProbabilityMeasure (I→Bool)) (μ : ProbabilityMeasure (I→Bool))
    (h : Tendsto μs atTop (𝓝 μ)) :
    OrderedMultitimeCylinderConvergence (fun n=>(μs n : Measure (I→Bool))) μ := by
  intro S f
  let F : C((I→Bool),ℝ) := ⟨fun X=>f (S.restrict X),
    orderedFiniteRationalObservable_continuous ⟨S,f,rfl⟩⟩
  exact (ProbabilityMeasure.continuous_integral_continuousMap F).continuousAt.tendsto.comp h

theorem orderedAmbientRationalGibbs_isProbability
    (R : ℕ) (wall : OrderedBoxWall) (g : ℝ≥0) (K : ℝ) (pad : Bool) :
    IsProbabilityMeasure (orderedAmbientRationalGibbs R wall g K pad) := by
  unfold orderedAmbientRationalGibbs
  let _ := orderedAmbientMarkedGibbs_isProbability R wall g K
  infer_instance

theorem orderedAmbientPinned_plus_rationalPhase_exists
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K) :
    ∃ μ : ProbabilityMeasure OrderedGlobalRationalPath,
      OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R (.pin true) g K true) μ := by
  let μs (R : ℕ) : ProbabilityMeasure OrderedGlobalRationalPath :=
    ⟨orderedAmbientRationalGibbs R (.pin true) g K true,
      orderedAmbientRationalGibbs_isProbability R (.pin true) g K true⟩
  obtain ⟨μ,hμ⟩ := orderedProbabilityMeasure_tendsto_of_positive_limits μs
    (orderedPinnedPositiveCylinder_limit g hg K hK)
  exact ⟨μ,orderedMultitimeCylinder_of_weak μs μ hμ⟩

theorem orderedAmbientPinned_signed_rationalPhases_exist
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K) :
    ∃ μp μm : ProbabilityMeasure OrderedGlobalRationalPath,
      OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R (.pin true) g K true) μp ∧
      OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R (.pin false) g K false) μm ∧
      (μp : Measure OrderedGlobalRationalPath).map orderedRationalGlobalSpinFlip=μm := by
  obtain ⟨μp,hp⟩ := orderedAmbientPinned_plus_rationalPhase_exists g hg K hK
  let μm : ProbabilityMeasure OrderedGlobalRationalPath :=
    ⟨(μp : Measure OrderedGlobalRationalPath).map orderedRationalGlobalSpinFlip,inferInstance⟩
  have hm := orderedMultitimeCylinder_flip_tendsto _ _ hp
  simp_rw [orderedAmbientRationalGibbs_pinned_spinFlip] at hm
  exact ⟨μp,μm,hp,hm,rfl⟩

end TFIMCKG
