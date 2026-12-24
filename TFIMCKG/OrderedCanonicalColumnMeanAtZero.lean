module
public import TFIMCKG.OrderedPhysicalRationalOnePoint
public import TFIMCKG.OrderedCanonicalFiniteJumpSupport

/-! The pinned ordinary rational candidate inherits constancy of the
one-point expectation in the observation time. Integrating its canonical
finite-jump representative therefore gives the measured rational zero
magnetization, without a joint time-stationarity premise. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal NNRat Topology Interval BigOperators

theorem orderedLimitPinned_onePoint_eq_zero (z : ℤ×ℤ) (pad b : Bool)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (q : OrderedWorldlineRationalTime)
    (μ : Measure OrderedGlobalRationalPath)
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R (.pin b) g K pad) μ) :
    (∫ X,spin (X (z,q)) ∂μ)=∫ X,spin (X (z,orderedWorldlineZeroRational)) ∂μ := by
  have hLim (t : OrderedWorldlineRationalTime) :
      Tendsto (fun R=>∫ X,spin (X (z,t)) ∂orderedAmbientRationalGibbs R (.pin b) g K pad)
        atTop (𝓝 (∫ X,spin (X (z,t)) ∂μ)) := by
    have hf : OrderedFiniteRationalObservable (fun X : OrderedGlobalRationalPath=>spin (X (z,t))) :=
      orderedFiniteRationalObservable_of_queries (fun _ : Unit=>(z,t)) (fun a=>spin (a ()))
    obtain ⟨S,F,hF⟩ := hf
    have H := hConv S F
    rw [←hF] at H
    exact H
  apply tendsto_nhds_unique (hLim q)
  apply (hLim orderedWorldlineZeroRational).congr'
  filter_upwards [orderedPhysicalSite_eventually_strictly_interior z] with R H
  obtain ⟨x,_,_,hx⟩ := H
  rw [←hx]
  exact (orderedAmbientRationalPinned_onePoint_eq_zero R pad b g hg K x q).symm

theorem orderedLimitPinned_decodedColumnMean_eq_zero (z : ℤ×ℤ) (pad b : Bool)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R (.pin b) g K pad) μ) :
    (∫ X,(∫ t in (0:ℝ)..1,spin (orderedCanonicalUnitLeftPath X z t)) ∂μ)=
      ∫ X,spin (X (z,orderedWorldlineZeroRational)) ∂μ := by
  let f (X : OrderedGlobalRationalPath) (t : ℝ) := spin (orderedCanonicalUnitLeftPath X z t)
  let G (M : ℕ) (X : OrderedGlobalRationalPath) := orderedWorldlineMeshAverage M (f X)
  let L (X : OrderedGlobalRationalPath) := ∫ t in (0:ℝ)..1,f X t
  let m := ∫ X : OrderedGlobalRationalPath,spin (X (z,orderedWorldlineZeroRational)) ∂μ
  have hMeas (t : ℝ) : Measurable (fun X : OrderedGlobalRationalPath=>f X t) :=
    (measurable_of_countable spin).comp (orderedCanonicalUnitLeftPath_measurable z t)
  have hB (X : OrderedGlobalRationalPath) (t : ℝ) : |f X t|≤1 := by
    unfold f
    cases orderedCanonicalUnitLeftPath X z t <;> norm_num [spin]
  have hG (M : ℕ) : Measurable (G M) := by
    unfold G orderedWorldlineMeshAverage
    exact (Finset.measurable_sum _ (fun i _=>hMeas (orderedWorldlineStepTime M i))).div_const _
  have hGB (M : ℕ) (X : OrderedGlobalRationalPath) : ‖G M X‖≤1 := by
    rw [Real.norm_eq_abs]
    exact orderedWorldlineMeshAverage_bound M (f X) (hB X)
  have hSupport := (orderedLimit_canonicalUnitLeftPath_support (.pin b) pad g K μ hConv) z
  have hPoint : ∀ᵐ X ∂μ,Tendsto (fun M=>G M X) atTop (𝓝 (L X)) := by
    filter_upwards [hSupport] with X hX
    exact orderedWorldline_meshAverage_tendsto (f X) 1 (hB X) hX
  have hRiemann : Tendsto (fun M=>∫ X,G M X ∂μ) atTop (𝓝 (∫ X,L X ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _=>1)
      (Eventually.of_forall fun M=>(hG M).aestronglyMeasurable)
      (Eventually.of_forall fun M=>ae_of_all _ (hGB M))
      (integrable_const 1) hPoint
  have hFint (t : ℝ) : Integrable (fun X : OrderedGlobalRationalPath=>f X t) μ :=
    (integrable_const (1:ℝ)).mono' (hMeas t).aestronglyMeasurable
      (ae_of_all _ (fun X=>by rw [Real.norm_eq_abs]; exact hB X t))
  have hMean (M : ℕ) (i : Fin (M+1)) :
      (∫ X,f X (orderedWorldlineStepTime M i) ∂μ)=m := by
    apply Eq.trans _ (orderedLimitPinned_onePoint_eq_zero z pad b g hg K (orderedRationalMeshTime M i) μ hConv)
    apply integral_congr_ae
    filter_upwards [orderedLimit_canonicalUnitLeftPath_recovers_rationals_ae z (.pin b) pad g K μ hConv]
      with X hX
    unfold f
    rw [←orderedRationalMeshTime_real]
    exact congrArg spin (hX (orderedRationalMeshTime M i))
  have hAll (M : ℕ) : (∫ X,G M X ∂μ)=m := by
    unfold G orderedWorldlineMeshAverage
    rw [integral_div,integral_finsetSum _ (fun i _=>hFint (orderedWorldlineStepTime M i))]
    simp only [hMean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    field_simp
  exact tendsto_nhds_unique hRiemann (tendsto_const_nhds.congr (fun M=>(hAll M).symm))

theorem orderedLimitPinned_sparseColumnMean_eq_zero (j : ℕ) (pad b : Bool)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R (.pin b) g K pad) μ) :
    (∫ X,orderedSparsePhysicalColumn orderedCanonicalUnitLeftPath j X ∂μ)=
      ∫ X,spin (X (((j:ℤ),0),orderedWorldlineZeroRational)) ∂μ :=
  orderedLimitPinned_decodedColumnMean_eq_zero ((j:ℤ),0) pad b g hg K μ hConv

end TFIMCKG
