module
public import TFIMCKG.OrderedFKAmbientDecodedMoments

/-! Actual simple continuum mark support of the native weak free code
law. This does not yet push the law to a separate measurable Finset
carrier or register convergence of crossing probabilities. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKAmbientInvalidDyadic_no_mark (R : ℕ)
    (w : PoissonIIDMarks ((OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))×ℝ))
    (hw : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (a : OrderedFKAmbientTag) (n i : ℕ) (hi : (2 : ℕ) ^ n ≤ i) :
    orderedFKAmbientDyadicReadout R w (a,n,i)=orderedFKAmbientIsDeath a := by
  have h : ¬orderedFKMarkOccupies (orderedFKCenteredTag R) w (a,n,i) := by
    rintro ⟨j,hj,ht⟩
    have hLeft : (1:ℝ)≤(i:ℝ)/(2:ℝ)^n := by
      apply (le_div_iff₀ (by positivity)).2
      rw [one_mul]
      exact_mod_cast hi
    exact (not_lt_of_ge (hLeft.trans ht.1)) (hw j).2
  unfold orderedFKAmbientDyadicReadout orderedFKDyadicOpenCode
  cases ha : orderedFKAmbientIsDeath a <;> simp [ha,h]

theorem orderedFKAmbientFreeDyadic_invalid_ae (R : ℕ)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (a : OrderedFKAmbientTag) (n i : ℕ) (hi : (2 : ℕ) ^ n ≤ i) :
    ∀ᵐ C ∂orderedFKAmbientFreeDyadicLaw R K hK g hg,C (a,n,i)=orderedFKAmbientIsDeath a := by
  let V := Site (2*R+1)
  let E := OrderedRectBond (2*R) (2*R)
  let s := @orderedRectBondSrc (2*R) (2*R)
  let d := @orderedRectBondDst (2*R) (2*R)
  let J : E→ℝ := fun _=>K
  let r := graphPoissonTotalIntensity (V:=V) J (fun _=>hK) g hg.le
  let p (x : E⊕V) := orderedGraphPhysicalTagMass J (fun _=>hK) g hg x
  have hp : ∑ x,p x=1 := orderedGraphPhysicalTagMass_sum J (fun _=>hK) g hg
  let ν := orderedPhysicalFKFreeMarkLaw s d J (fun _=>hK) g hg
  have hAC : ν ≪ markedPoissonCircleLaw r p :=
    orderedPhysicalFKFreeMarkLaw_absolutelyContinuous s d J (fun _=>hK) g hg
  have hf : ∀ᵐ w ∂ν,∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1 :=
    ((markedPoissonCircle_ae_timeSupport r p hp ∅).mono (fun _ h j=>(h j).1)).filter_mono hAC.ae_le
  have hA : MeasurableSet {C : OrderedFKAmbientDyadicCode|C (a,n,i)=orderedFKAmbientIsDeath a} :=
    (measurable_pi_apply (a,n,i)) (measurableSet_singleton _)
  change ∀ᵐ C ∂ν.map (orderedFKAmbientDyadicReadout R),_
  apply (ae_map_iff (orderedFKAmbientDyadicReadout_measurable R).aemeasurable hA).2
  exact hf.mono (fun w hw=>orderedFKAmbientInvalidDyadic_no_mark R w hw a n i hi)

theorem orderedFKAmbientFreeDyadic_zeroPad_ae (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure μ]
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ) :
    ∀ᵐ C ∂μ,OrderedFKDyadicZeroPad orderedFKAmbientIsDeath C := by
  unfold OrderedFKDyadicZeroPad
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro i
  by_cases hi : (2 : ℕ) ^ n ≤ i
  · let D : Set OrderedFKAmbientDyadicCode := {C|C (a,n,i)≠orderedFKAmbientIsDeath a}
    have hdEq : MeasurableSet {C : OrderedFKAmbientDyadicCode | C (a,n,i)=orderedFKAmbientIsDeath a} :=
      (measurable_pi_apply (a,n,i)) (measurableSet_singleton _)
    have hD : MeasurableSet D := hdEq.compl
    have hF : OrderedFiniteRationalObservable (D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)) := by
      convert orderedFiniteRationalObservable_of_queries
        (fun _ : Unit=>(a,n,i)) (fun b=>if b ()≠orderedFKAmbientIsDeath a then (1:ℝ) else 0) using 1
      funext C
      by_cases h : C (a,n,i)=orderedFKAmbientIsDeath a <;> simp [Set.indicator,D,h]
    have hLim := orderedMultitimeCylinder_finiteObservable_tendsto _ _ hμ _ hF
    simp_rw [integral_indicator_one hD] at hLim
    have hzero (R : ℕ) : (orderedFKAmbientFreeDyadicLaw R K hK g hg).real D=0 := by
      have hz : orderedFKAmbientFreeDyadicLaw R K hK g hg D=0 := by
        have h := ae_iff.mp (orderedFKAmbientFreeDyadic_invalid_ae R K g hK hg a n i hi)
        exact h
      simp [measureReal_def,hz]
    have hz := tendsto_nhds_unique (hLim.congr hzero) tendsto_const_nhds
    have hnull : μ D=0 := ((ENNReal.toReal_eq_zero_iff (μ D)).mp hz).resolve_right (measure_ne_top μ D)
    have h : ∀ᵐ C ∂μ,C (a,n,i)=orderedFKAmbientIsDeath a := ae_iff.mpr hnull
    exact h.mono (fun _ h _=>h)
  · exact ae_of_all _ (fun _ h=>False.elim (hi h))

structure OrderedFKAmbientSimpleDecoded (C : OrderedFKAmbientDyadicCode) : Prop where
  finite : ∀ a,(orderedFKDecodedTimes orderedFKAmbientIsDeath C a).Finite
  disjoint : ∀ a b,a≠b → Disjoint (orderedFKDecodedTimes orderedFKAmbientIsDeath C a)
    (orderedFKDecodedTimes orderedFKAmbientIsDeath C b)
  noDyadic : ∀ a t,t∈orderedFKDecodedTimes orderedFKAmbientIsDeath C a →
    ∀ n k : ℕ,t≠(k:ℝ)/(2:ℝ)^n
  readout : ∀ a n i,i < 2 ^ n →
    (C∈orderedFKCodeOccupied orderedFKAmbientIsDeath a n i ↔
      ∃ t : ℝ,t∈orderedFKDecodedTimes orderedFKAmbientIsDeath C a∧t∈orderedFKDyadicCell n i)
  zeroPad : OrderedFKDyadicZeroPad orderedFKAmbientIsDeath C

theorem orderedFKAmbientFreeDyadic_simpleDecoded_ae (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure μ]
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hC : ∀ᵐ C ∂μ,OrderedFKDyadicConsistent orderedFKAmbientIsDeath C) :
    ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C := by
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  have HM := orderedFKAmbientFreeDyadic_limit_firstTwoMoments K g hK hg μ hμ
  filter_upwards [hC,orderedFKDecodedTimes_finite_disjoint_ae orderedFKAmbientIsDeath μ r HM,
    orderedFKDecodedTimes_no_dyadic_ae orderedFKAmbientIsDeath μ r HM,
    orderedFKDyadicEvents_ae_simultaneous orderedFKAmbientIsDeath μ r HM,
    orderedFKAmbientFreeDyadic_zeroPad_ae K g hK hg μ hμ] with C hc H hd hes hz
  exact ⟨H.1,H.2,hd,fun a n i hi=>orderedFKCodeOccupied_iff_decoded _ _ hc a (hes.2 a) n i hi,hz⟩

theorem orderedFKAmbientFreeDyadic_simpleDecoded_exists (K g : ℝ) (hK : 0≤K) (hg : 0<g) :
    ∃ μ : ProbabilityMeasure OrderedFKAmbientDyadicCode,
      OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ ∧
      ∀ᵐ C ∂(μ : Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C := by
  obtain ⟨μ,hμ,hC⟩ := orderedFKAmbientFreeDyadic_limit_exists K hK g hg
  exact ⟨μ,hμ,orderedFKAmbientFreeDyadic_simpleDecoded_ae K g hK hg μ hμ hC⟩

end TFIMCKG
