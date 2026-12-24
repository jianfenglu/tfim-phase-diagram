module
public import TFIMCKG.OrderedPhysicalSpinFlipCovariance

/-! Cylinder limits are actual probability laws. Upper cylinder moments
are sufficient to compare two such laws under domain squeeze. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical ENNReal NNReal Topology Interval

variable {I : Type}

theorem orderedMultitimeCylinder_finiteObservable_tendsto
    (μs : ℕ→Measure (I→Bool)) (μ : Measure (I→Bool))
    (h : OrderedMultitimeCylinderConvergence μs μ)
    (F : (I→Bool)→ℝ) (hF : OrderedFiniteRationalObservable F) :
    Tendsto (fun n=>∫X,F X ∂μs n) atTop (𝓝 (∫X,F X ∂μ)) := by
  obtain ⟨S,f,rfl⟩ := hF
  exact h S f

theorem orderedMultitimeCylinder_unique
    (μs : ℕ→Measure (I→Bool)) (μ ν : Measure (I→Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : OrderedMultitimeCylinderConvergence μs μ)
    (hν : OrderedMultitimeCylinderConvergence μs ν) : μ=ν := by
  refine ext_of_generate_finite (measurableCylinders (fun _ : I=>Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun D hD=>?_) (by simp)
  have hm := MeasurableSet.of_mem_measurableCylinders hD
  have hF := orderedFiniteRationalObservable_cylinder_ind D hD
  have h := tendsto_nhds_unique
    (orderedMultitimeCylinder_finiteObservable_tendsto μs μ hμ _ hF)
    (orderedMultitimeCylinder_finiteObservable_tendsto μs ν hν _ hF)
  rw [integral_indicator_one hm,integral_indicator_one hm] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ D) (measure_ne_top ν D)).mp h

theorem orderedMultitimeCylinder_flip_tendsto
    (μs : ℕ→Measure OrderedGlobalRationalPath) (μ : Measure OrderedGlobalRationalPath)
    (h : OrderedMultitimeCylinderConvergence μs μ) :
    OrderedMultitimeCylinderConvergence (fun n=>(μs n).map orderedRationalGlobalSpinFlip)
      (μ.map orderedRationalGlobalSpinFlip) := by
  intro S f
  have hF : Measurable (fun X : OrderedGlobalRationalPath=>f (S.restrict X)) :=
    orderedFiniteRationalObservable_measurable ⟨S,f,rfl⟩
  simp_rw [integral_map orderedRationalGlobalSpinFlip_measurable.aemeasurable hF.aestronglyMeasurable]
  exact h S (fun a=>f (fun z=> !(a z)))

theorem orderedAmbientPinnedLimit_flip (g : ℝ≥0) (K : ℝ)
    (μp μm : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hp : OrderedMultitimeCylinderConvergence (fun n=>orderedAmbientRationalGibbs n (.pin true) g K true) μp)
    (hm : OrderedMultitimeCylinderConvergence (fun n=>orderedAmbientRationalGibbs n (.pin false) g K false) μm) :
    μp.map orderedRationalGlobalSpinFlip=μm := by
  let _ : IsProbabilityMeasure (μp.map orderedRationalGlobalSpinFlip) :=
    inferInstance
  have h := orderedMultitimeCylinder_flip_tendsto _ _ hp
  simp_rw [orderedAmbientRationalGibbs_pinned_spinFlip] at h
  exact orderedMultitimeCylinder_unique _ _ _ h hm

end TFIMCKG
