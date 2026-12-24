module
public import TFIMCKG.OrderedLimitRationalLeftSequence

/-! The circle seam uses the even closure of the actual Poisson bridge.
Time 1 is a real cut of the physical rod, not an observation coordinate
of the proposed rational limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical NNReal NNRat ENNReal BigOperators Topology

private theorem orderedPoissonBridge_ae_support_close {A : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (g : ℝ≥0) :
    ∀ᵐ w ∂orderedUniformPoissonWorldline A g,
      (∀ i : Fin w.2.1,(w.2.2 i).2∈Ico (0:ℝ) 1) ∧
      w∈orderedPoissonWorldlineCloses := by
  let p := orderedUniformPoissonTag A
  let r := orderedUniformPoissonRate A g
  let m := markedPoissonCircleLaw r p
  let ν := orderedPoissonWorldlineRaw r p
  let C := orderedPoissonWorldlineCloses (V:=A)
  let _ : IsProbabilityMeasure (poissonTagLaw p) := by
    constructor
    rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast orderedUniformPoissonTag_sum A
  let _ : IsProbabilityMeasure m := by unfold m markedPoissonCircleLaw; infer_instance
  have hmark : ∀ᵐ z ∂m,∀ i : Fin z.1,(z.2 i).2∈Ico (0:ℝ) 1 := by
    filter_upwards [markedPoissonCircle_ae_timeSupport r p (orderedUniformPoissonTag_sum A) ∅] with z hz
    exact fun i=>(hz i).1
  have hraw : ∀ᵐ w ∂ν,∀ i : Fin w.2.1,(w.2.2 i).2∈Ico (0:ℝ) 1 := by
    apply ae_of_ae_map (p:=fun (z : PoissonIIDMarks (A×ℝ))=>∀ i : Fin z.1,(z.2 i).2∈Ico (0:ℝ) 1)
      measurable_snd.aemeasurable
    simpa only [ν,orderedPoissonWorldlineRaw,Measure.map_snd_prod,measure_univ,one_smul] using hmark
  change ∀ᵐ w ∂ProbabilityTheory.cond ν C,
    (∀ i : Fin w.2.1,(w.2.2 i).2∈Ico (0:ℝ) 1) ∧ w∈C
  exact (hraw.filter_mono (cond_absolutelyContinuous (μ:=ν) (s:=C)).ae_le).and
    (ae_cond_mem orderedPoissonWorldlineCloses_measurable)

private theorem orderedPoissonBridge_endpoint_return {A : Type} [DecidableEq A]
    (w : OrderedPoissonWorldlineSample A) (x : A)
    (hs : ∀ i : Fin w.2.1,(w.2.2 i).2∈Ico (0:ℝ) 1)
    (hC : w∈orderedPoissonWorldlineCloses) :
    orderedPoissonWorldlinePath w x 1=orderedPoissonWorldlinePath w x 0 := by
  have h0 : orderedWorldlinePrefixCount w.2 x 0=0 := by
    unfold orderedWorldlinePrefixCount
    apply Finset.sum_eq_zero
    intro i _
    simp [not_lt_of_ge (hs i).1]
  have h1 : orderedWorldlinePrefixCount w.2 x 1 % 2=0 := hC x
  simp [orderedPoissonWorldlinePath,h0,h1]

theorem orderedSingletonReadout_seamMismatch_le_intervalMarks_ae {R : ℕ} (x : Site (2*R+1))
    (g : ℝ≥0) (q : OrderedWorldlineRationalTime) :
    ∀ᵐ w ∂orderedUniformPoissonWorldline (OrderedSingletonSite x) g,
      orderedRodEndpointMismatch q orderedWorldlineZeroRational (orderedSingletonRationalReadout x w)≤
        (orderedWorldlineIntervalMarks (q.val:ℝ) 1 w:ℝ) := by
  filter_upwards [orderedPoissonBridge_ae_support_close (A:=OrderedSingletonSite x) g] with w hw
  unfold orderedRodEndpointMismatch
  split
  · positivity
  · rename_i hne
    let a := orderedSingletonSelected x
    have hReturn := orderedPoissonBridge_endpoint_return w a hw.1 hw.2
    have hBad : orderedPoissonWorldlinePath w a (q.val:ℝ)≠orderedPoissonWorldlinePath w a 1 := by
      intro h
      apply hne
      simpa [orderedSingletonRationalReadout,orderedWorldlineZeroRational,a] using h.trans hReturn
    let S := (Finset.univ.filter (fun i : Fin w.2.1=>(w.2.2 i).1=a)).image (fun i=>(w.2.2 i).2)
    have hCut : ∃ u∈S,u∈Ico (q.val:ℝ) 1 := by
      by_contra hno
      apply hBad
      apply orderedPoissonWorldline_cuts w a (q.val:ℝ) 1
      · exact_mod_cast (show (0:ℚ≥0)≤q.val from zero_le)
      · exact_mod_cast q.property.le
      · exact le_rfl
      · intro u hu h
        exact hno ⟨u,hu,h⟩
    obtain ⟨u,hu,huI⟩ := hCut
    obtain ⟨i,hi,hir⟩ := Finset.mem_image.mp hu
    have he : (w.2.2 i).2∈Ico (q.val:ℝ) 1 := by rw [hir]; exact huI
    have hcard : 0<orderedWorldlineIntervalMarks (q.val:ℝ) 1 w := by
      unfold orderedWorldlineIntervalMarks
      exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    exact_mod_cast (Nat.succ_le_of_lt hcard)

theorem orderedAmbientRationalSeamMismatch_expectation {R : ℕ} (x : Site (2*R+1))
    (hR : 0<R) (hx : ¬criticalBoxBoundary R x) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ) (q : OrderedWorldlineRationalTime)
    [MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)] :
    (∫ X,orderedRodEndpointMismatch q orderedWorldlineZeroRational
      (orderedGlobalRationalRod (orderedCenteredPhysicalSite R x) X) ∂orderedAmbientRationalGibbs R wall g K pad)≤
      Real.exp (8*|K|+(g:ℝ))*(g:ℝ)*(1-(q.val:ℝ)) := by
  let A := OrderedSingletonSite x
  let ν := orderedUniformPoissonWorldline A g
  let f := orderedSingletonRationalReadout x
  let μ := orderedAmbientRationalGibbs R wall g K pad
  let read := orderedGlobalRationalRod (orderedCenteredPhysicalSite R x)
  let G := orderedRodEndpointMismatch q orderedWorldlineZeroRational
  let C := ENNReal.ofReal (Real.exp (8*|K|))
  have hG : Measurable G := by
    simpa only [Function.comp_id] using
      orderedFiniteRationalObservable_measurable (orderedRodEndpointMismatch_finite id q orderedWorldlineZeroRational)
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let _ : IsFiniteMeasure (ν.map f) := Measure.isFiniteMeasure_map ν f
  let _ : IsFiniteMeasure (C • ν.map f) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hDom : μ.map read≤C • ν.map f := orderedAmbientOneRod_marginal_le x hR hx wall pad g K
  have hG0 (y : OrderedSingleRationalRod) : 0≤G y := by unfold G orderedRodEndpointMismatch; split <;> norm_num
  have hGB (y : OrderedSingleRationalRod) : ‖G y‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hG0 y)]
    unfold G orderedRodEndpointMismatch
    split <;> norm_num
  have hI : Integrable G (C • ν.map f) :=
    (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable (ae_of_all _ hGB)
  have hIbase : Integrable G (ν.map f) :=
    (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable (ae_of_all _ hGB)
  have hCount := orderedSingletonPoissonReference_interval_firstMoment (A:=A) g (q.val:ℝ) 1
    (by exact_mod_cast (show (0:ℚ≥0)≤q.val from zero_le)) (by exact_mod_cast q.property.le) le_rfl
  have hE : (∫ y,G y ∂ν.map f)≤Real.exp (g:ℝ)*(g:ℝ)*(1-(q.val:ℝ)) := by
    rw [integral_map (orderedSingletonRationalReadout_measurable x).aemeasurable hG.aestronglyMeasurable]
    exact (integral_mono_ae (hIbase.comp_measurable (orderedSingletonRationalReadout_measurable x))
      hCount.1 (orderedSingletonReadout_seamMismatch_le_intervalMarks_ae x g q)).trans hCount.2
  rw [←integral_map (orderedGlobalRationalRod_measurable _).aemeasurable hG.aestronglyMeasurable]
  calc
    _ ≤ ∫ y,G y ∂(C • ν.map f) := integral_mono_measure hDom (ae_of_all _ hG0) hI
    _ ≤ _ := by
      rw [integral_smul_measure,smul_eq_mul,show C.toReal=Real.exp (8*|K|) from ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Real.exp_add]
      exact (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans_eq (by ring)

theorem orderedLimitRationalSeamMismatch_expectation (z : ℤ×ℤ) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ) (q : OrderedWorldlineRationalTime)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath)
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    (∫ X,orderedRodEndpointMismatch q orderedWorldlineZeroRational (orderedGlobalRationalRod z X) ∂μ)≤
      Real.exp (8*|K|+(g:ℝ))*(g:ℝ)*(1-(q.val:ℝ)) := by
  obtain ⟨S,F,hF⟩ := orderedRodEndpointMismatch_finite (fun t=>(z,t)) q orderedWorldlineZeroRational
  have hc := hConv S F
  rw [←hF] at hc
  apply le_of_tendsto hc
  filter_upwards [orderedPhysicalSite_eventually_strictly_interior z] with R H
  obtain ⟨x,hR,hx,hz⟩ := H
  rw [←hz]
  exact orderedAmbientRationalSeamMismatch_expectation x hR hx wall pad g K q

theorem orderedLimit_exists_geometricSeamSequence (z : ℤ×ℤ) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∃ q : ℕ→OrderedWorldlineRationalTime,
      (∀ n,0<1-((q n).val:ℝ) ∧ 1-((q n).val:ℝ)≤(1/2:ℝ)^n) ∧
      (∀ᵐ X ∂μ,∀ᶠ n in atTop,X (z,q n)=X (z,orderedWorldlineZeroRational)) := by
  have hExist (n : ℕ) : ∃ q : OrderedWorldlineRationalTime,
      max 0 (1-(1/2:ℝ)^n)<(q.val:ℝ) ∧ (q.val:ℝ)<1 :=
    orderedWorldline_exists_rational_between le_rfl (le_max_left 0 _)
      (max_lt (by norm_num) (sub_lt_self _ (by positivity)))
  choose q hq₁ hq₂ using hExist
  have hGap (n : ℕ) : 0<1-((q n).val:ℝ) ∧ 1-((q n).val:ℝ)≤(1/2:ℝ)^n := by
    have h := (le_max_right 0 _).trans_lt (hq₁ n)
    exact ⟨sub_pos.mpr (hq₂ n),by linarith⟩
  have hs : Summable (fun n=>1-((q n).val:ℝ)) :=
    Summable.of_nonneg_of_le (fun n=>(hGap n).1.le) (fun n=>(hGap n).2)
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1))
  refine ⟨q,hGap,?_⟩
  let S (n : ℕ) : Set OrderedGlobalRationalPath := {X | X (z,q n)≠X (z,orderedWorldlineZeroRational)}
  let C := Real.exp (8*|K|+(g:ℝ))*(g:ℝ)
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_eq_fun (measurable_pi_apply (z,q n))
      (measurable_pi_apply (z,orderedWorldlineZeroRational))).compl
  have hReal (n : ℕ) : μ.real (S n)≤C*(1-((q n).val:ℝ)) := by
    have he : (S n).indicator (1:OrderedGlobalRationalPath→ℝ)=
        fun X=>orderedRodEndpointMismatch (q n) orderedWorldlineZeroRational (orderedGlobalRationalRod z X) := by
      funext X
      by_cases h : X (z,q n)=X (z,orderedWorldlineZeroRational) <;>
        simp [S,orderedRodEndpointMismatch,orderedGlobalRationalRod,h]
    have h := orderedLimitRationalSeamMismatch_expectation z wall pad g K (q n) μ hConv
    rw [←he,integral_indicator (hS n)] at h
    simpa [integral_const,measureReal_restrict_apply_univ] using h
  have hENN (n : ℕ) : μ (S n)≤ENNReal.ofReal (C*(1-((q n).val:ℝ))) := by
    calc
      _ = ENNReal.ofReal (μ.real (S n)) := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hReal n)
  have hfinite : (∑' n,μ (S n))≠∞ :=
    ne_of_lt ((ENNReal.tsum_le_tsum hENN).trans_lt (hs.mul_left C).tsum_ofReal_lt_top)
  filter_upwards [ae_eventually_notMem hfinite] with X hX
  filter_upwards [hX] with n hn
  exact not_not.mp hn

end TFIMCKG
