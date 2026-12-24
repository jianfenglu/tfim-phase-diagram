module
public import TFIMCKG.OrderedSingletonIntervalMoment
public import TFIMCKG.OrderedRationalFlipVariation

/-! A fixed pair of rational endpoint bits survives ordinary cylinder
convergence; its mismatch probability is O(b-a). This is separate from
constructing left limits or checking circular closure. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Classical NNReal NNRat ENNReal BigOperators Topology

def orderedRodEndpointMismatch (a b : OrderedWorldlineRationalTime)
    (w : OrderedSingleRationalRod) : ℝ := if w a=w b then 0 else 1

theorem orderedRodEndpointMismatch_finite {I : Type} (loc : OrderedWorldlineRationalTime→I)
    (a b : OrderedWorldlineRationalTime) :
    OrderedFiniteRationalObservable (fun X : I→Bool=>orderedRodEndpointMismatch a b (X∘loc)) :=
  orderedFiniteRationalObservable_of_queries (fun i : Bool=>if i then loc b else loc a)
    (fun v=>if v false=v true then 0 else 1)

private theorem orderedRodEndpointMismatch_nonneg (a b : OrderedWorldlineRationalTime)
    (w : OrderedSingleRationalRod) : 0≤orderedRodEndpointMismatch a b w := by
  unfold orderedRodEndpointMismatch
  split <;> norm_num

private theorem orderedRodEndpointMismatch_le_one (a b : OrderedWorldlineRationalTime)
    (w : OrderedSingleRationalRod) : orderedRodEndpointMismatch a b w≤1 := by
  unfold orderedRodEndpointMismatch
  split <;> norm_num

theorem orderedSingletonReadout_mismatch_le_intervalMarks {R : ℕ} (x : Site (2*R+1))
    (a b : OrderedWorldlineRationalTime) (hab : a.val≤b.val)
    (w : OrderedPoissonWorldlineSample (OrderedSingletonSite x)) :
    orderedRodEndpointMismatch a b (orderedSingletonRationalReadout x w)≤
      (orderedWorldlineIntervalMarks (a.val:ℝ) (b.val:ℝ) w:ℝ) := by
  unfold orderedRodEndpointMismatch
  split
  · positivity
  · rename_i hne
    let S := (Finset.univ.filter
      (fun i : Fin w.2.1=>(w.2.2 i).1=orderedSingletonSelected x)).image (fun i=>(w.2.2 i).2)
    have hCut : ∃ t∈S,t∈Ico (a.val:ℝ) (b.val:ℝ) := by
      by_contra hNo
      apply hne
      apply orderedPoissonWorldline_cuts w (orderedSingletonSelected x) (a.val:ℝ) (b.val:ℝ)
      · exact_mod_cast (show (0:ℚ≥0)≤a.val from zero_le)
      · exact_mod_cast hab
      · exact_mod_cast b.property.le
      · intro t ht h
        exact hNo ⟨t,ht,h⟩
    obtain ⟨t,ht,hI⟩ := hCut
    obtain ⟨i,hi,hir⟩ := Finset.mem_image.mp ht
    have he : (w.2.2 i).2∈Ico (a.val:ℝ) (b.val:ℝ) := by rw [hir]; exact hI
    have hcard : 0<orderedWorldlineIntervalMarks (a.val:ℝ) (b.val:ℝ) w := by
      unfold orderedWorldlineIntervalMarks
      exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    exact_mod_cast (Nat.succ_le_of_lt hcard)

theorem orderedAmbientRationalEndpointMismatch_expectation {R : ℕ} (x : Site (2*R+1))
    (hR : 0<R) (hInterior : ¬criticalBoxBoundary R x) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ) (a b : OrderedWorldlineRationalTime) (hab : a.val≤b.val)
    [MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)] :
    (∫ X,orderedRodEndpointMismatch a b (orderedGlobalRationalRod (orderedCenteredPhysicalSite R x) X)
      ∂orderedAmbientRationalGibbs R wall g K pad)≤
      Real.exp (8*|K|+(g:ℝ))*(g:ℝ)*((b.val:ℝ)-(a.val:ℝ)) := by
  let A := OrderedSingletonSite x
  let ν := orderedUniformPoissonWorldline A g
  let f := orderedSingletonRationalReadout x
  let μ := orderedAmbientRationalGibbs R wall g K pad
  let read := orderedGlobalRationalRod (orderedCenteredPhysicalSite R x)
  let G := orderedRodEndpointMismatch a b
  let C := ENNReal.ofReal (Real.exp (8*|K|))
  have hG : Measurable G := by
    simpa only [Function.comp_id] using
      orderedFiniteRationalObservable_measurable (orderedRodEndpointMismatch_finite id a b)
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let _ : IsFiniteMeasure (ν.map f) := Measure.isFiniteMeasure_map ν f
  let _ : IsFiniteMeasure (C • ν.map f) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hDom : μ.map read≤C • ν.map f := orderedAmbientOneRod_marginal_le x hR hInterior wall pad g K
  have hGB (y : OrderedSingleRationalRod) : ‖G y‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (orderedRodEndpointMismatch_nonneg a b y)]
    exact orderedRodEndpointMismatch_le_one a b y
  have hI : Integrable G (C • ν.map f) :=
    (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable (ae_of_all _ hGB)
  have hIbase : Integrable G (ν.map f) :=
    (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable (ae_of_all _ hGB)
  have hCount := orderedSingletonPoissonReference_interval_firstMoment (A:=A) g (a.val:ℝ) (b.val:ℝ)
    (by exact_mod_cast (show (0:ℚ≥0)≤a.val from zero_le)) (by exact_mod_cast hab)
    (by exact_mod_cast b.property.le)
  have hExpect : (∫ y,G y ∂ν.map f)≤Real.exp (g:ℝ)*(g:ℝ)*((b.val:ℝ)-(a.val:ℝ)) := by
    rw [integral_map (orderedSingletonRationalReadout_measurable x).aemeasurable hG.aestronglyMeasurable]
    exact (integral_mono (hIbase.comp_measurable (orderedSingletonRationalReadout_measurable x))
      hCount.1 (orderedSingletonReadout_mismatch_le_intervalMarks x a b hab)).trans hCount.2
  rw [←integral_map (orderedGlobalRationalRod_measurable _).aemeasurable hG.aestronglyMeasurable]
  calc
    _ ≤ ∫ y,G y ∂(C • ν.map f) := integral_mono_measure hDom (ae_of_all _ (orderedRodEndpointMismatch_nonneg a b)) hI
    _ ≤ _ := by
      rw [integral_smul_measure,smul_eq_mul,show C.toReal=Real.exp (8*|K|) from ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rw [Real.exp_add]
      exact (mul_le_mul_of_nonneg_left hExpect (Real.exp_pos _).le).trans_eq (by ring)

theorem orderedLimitRationalEndpointMismatch_expectation (z : ℤ×ℤ) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ) (a b : OrderedWorldlineRationalTime) (hab : a.val≤b.val)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath)
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    (∫ X,orderedRodEndpointMismatch a b (orderedGlobalRationalRod z X) ∂μ)≤
      Real.exp (8*|K|+(g:ℝ))*(g:ℝ)*((b.val:ℝ)-(a.val:ℝ)) := by
  obtain ⟨S,F,hF⟩ := orderedRodEndpointMismatch_finite (fun t=>(z,t)) a b
  have hc := hConv S F
  rw [←hF] at hc
  apply le_of_tendsto hc
  filter_upwards [orderedPhysicalSite_eventually_strictly_interior z] with R H
  obtain ⟨x,hR,hx,hz⟩ := H
  rw [←hz]
  exact orderedAmbientRationalEndpointMismatch_expectation x hR hx wall pad g K a b hab

end TFIMCKG
