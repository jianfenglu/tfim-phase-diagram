module
public import TFIMCKG.OrderedFKAmbientWiredDecodedMoments
public import TFIMCKG.OrderedFKAmbientFiniteDecodedMoments
public import TFIMCKG.OrderedFKWindowJointAmbientLimit

/-! Actual finite and BG-limit wired simple marked support on the unit
circle. The normalized finite laws are absolutely continuous with
respect to the true bare Poisson law, and the limit inherits dyadic
consistency, zero padding and local uniform moment estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators

set_option warn.classDefReducibility false

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKAmbientWiredShellDyadicLaw_consistent (R : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    ∀ᵐ C ∂orderedFKAmbientWiredShellDyadicLaw R K hK g hg,
        OrderedFKDyadicConsistent orderedFKAmbientIsDeath C := by
  unfold orderedFKAmbientWiredShellDyadicLaw
  have hm : MeasurableSet {C : OrderedFKAmbientDyadicCode | OrderedFKDyadicConsistent orderedFKAmbientIsDeath C} := by
    let P (a : OrderedFKAmbientTag) (n i : ℕ) (C : OrderedFKAmbientDyadicCode) : Prop :=
      C (a,n,i)=(if orderedFKAmbientIsDeath a then C (a,n+1,2*i) && C (a,n+1,2*i+1)
                  else C (a,n+1,2*i) || C (a,n+1,2*i+1))
    have he : {C : OrderedFKAmbientDyadicCode | OrderedFKDyadicConsistent orderedFKAmbientIsDeath C}=
        ⋂ a,⋂ n,⋂ i,{C | P a n i C} := by ext C; simp [OrderedFKDyadicConsistent,P]
    rw [he]
    refine MeasurableSet.iInter (fun a=>MeasurableSet.iInter (fun n=>MeasurableSet.iInter (fun i=>?_)))
    let A : Set OrderedFKAmbientDyadicCode := {C | ¬P a n i C}
    let F := A.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)
    have hF : Measurable F := orderedFiniteRationalObservable_measurable
      (orderedFKDyadic_bad_finite orderedFKAmbientIsDeath a n i)
    have hEq : {C | P a n i C}=F ⁻¹' ({0} : Set ℝ) := by
      ext C
      by_cases h : P a n i C <;> simp [F,A,Set.indicator,h]
    rw [hEq]
    exact hF (measurableSet_singleton 0)
  apply (ae_map_iff (orderedFKAmbientDyadicReadout_measurable (R+1)).aemeasurable hm).2
  apply ae_of_all
  intro w
  exact orderedFKDyadicOpenCode_consistent (orderedFKCenteredTag (R+1)) orderedFKAmbientIsDeath w

theorem orderedFKAmbientWiredShellDyadic_absent_occupied_null (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (z : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (h : ¬∃ q,orderedFKCenteredTag (R+1) q=z.1) :
    orderedFKAmbientWiredShellDyadicLaw R K hK g hg {C|orderedFKAmbientDyadicOccupied z C}=0 := by
  rw [orderedFKAmbientWiredShellDyadicLaw,
    Measure.map_apply (orderedFKAmbientDyadicReadout_measurable (R+1)) (orderedFKAmbientDyadicOccupied_measurable z)]
  have he : orderedFKAmbientDyadicReadout (R+1) ⁻¹' {C|orderedFKAmbientDyadicOccupied z C}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w
    exact orderedFKAmbientDyadicReadout_absent (R+1) z h w
  rw [he,measure_empty]

theorem orderedFKAmbientWiredShellDyadic_finite_firstTwoMoments (R : ℕ) (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) :
    OrderedFKDyadicFirstTwoMoments orderedFKAmbientIsDeath (orderedFKAmbientWiredShellDyadicLaw R K hK g hg)
      (orderedFKAmbientDyadicNNRate K g hK hg.le) := by
  let μ := orderedFKAmbientWiredShellDyadicLaw R K hK g hg
  let _ : IsProbabilityMeasure μ := orderedFKAmbientWiredShellDyadicLaw_isProbability R K hK g hg
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  have hr (a : OrderedFKAmbientTag) : ((r a:ℝ≥0∞).toReal)=orderedFKAmbientDyadicTagRate K g a := rfl
  constructor
  · intro a n i
    by_cases h : ∃ q,orderedFKCenteredTag (R+1) q=a
    · obtain ⟨q,hq⟩ := h
      have hB : (r a:ℝ≥0∞)*orderedFKDyadicMassWidth n≠⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (orderedFKDyadicMassWidth_ne_top n)
      apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hB).1
      rw [ENNReal.toReal_mul,hr,orderedFKDyadicMassWidth_toReal]
      exact orderedFKAmbientWiredShellDyadic_occupancy_probability_le R K hK g hg (a,n,i) q hq
    · have hz := orderedFKAmbientWiredShellDyadic_absent_occupied_null R K g hK hg (a,n,i) h
      change μ {C|orderedFKAmbientDyadicOccupied (a,n,i) C}≤_
      rw [hz]
      exact zero_le
  · intro a b n i j hij
    by_cases ha : ∃ q,orderedFKCenteredTag (R+1) q=a
    · by_cases hb : ∃ q,orderedFKCenteredTag (R+1) q=b
      · obtain ⟨q,hq⟩ := ha
        obtain ⟨q',hq'⟩ := hb
        have hₙ := orderedFKDyadicMassWidth_ne_top n
        have hB : (r a:ℝ≥0∞)*r b*orderedFKDyadicMassWidth n*orderedFKDyadicMassWidth n≠⊤ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hₙ) hₙ
        apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hB).1
        simp only [ENNReal.toReal_mul,hr,orderedFKDyadicMassWidth_toReal]
        have h := orderedFKAmbientWiredShellDyadic_occupancy_pair_probability_le R K hK g hg (a,n,i) (b,n,j)
          (orderedFKDyadic_sameLevel_differentCells a b n i j hij) q q' hq hq'
        unfold orderedFKAmbientDyadicLocalBound at h
        exact h.trans_eq (by ring)
      · have hz := orderedFKAmbientWiredShellDyadic_absent_occupied_null R K g hK hg (b,n,j) hb
        have he := measure_mono (μ:=μ) (Set.inter_subset_right :
          orderedFKCodeOccupied orderedFKAmbientIsDeath a n i∩orderedFKCodeOccupied orderedFKAmbientIsDeath b n j⊆
            orderedFKCodeOccupied orderedFKAmbientIsDeath b n j)
        exact he.trans (hz.symm ▸ zero_le)
    · have hz := orderedFKAmbientWiredShellDyadic_absent_occupied_null R K g hK hg (a,n,i) ha
      have he := measure_mono (μ:=μ) (Set.inter_subset_left :
        orderedFKCodeOccupied orderedFKAmbientIsDeath a n i∩orderedFKCodeOccupied orderedFKAmbientIsDeath b n j⊆
          orderedFKCodeOccupied orderedFKAmbientIsDeath a n i)
      exact he.trans (hz.symm ▸ zero_le)

theorem orderedFKAmbientWiredShellDyadic_invalid_ae (R : ℕ)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (a : OrderedFKAmbientTag) (n i : ℕ) (hi : (2 : ℕ) ^ n ≤ i) :
    ∀ᵐ C ∂orderedFKAmbientWiredShellDyadicLaw R K hK g hg,C (a,n,i)=orderedFKAmbientIsDeath a := by
  let V := Site (2*(R+1)+1)
  let E := OrderedRectBond (2*(R+1)) (2*(R+1))
  let s := @orderedRectBondSrc (2*(R+1)) (2*(R+1))
  let d := @orderedRectBondDst (2*(R+1)) (2*(R+1))
  let J : E→ℝ := fun _=>K
  let r := graphPoissonTotalIntensity (V:=V) J (fun _=>hK) g hg.le
  let p (x : E⊕V) := orderedGraphPhysicalTagMass J (fun _=>hK) g hg x
  have hp : ∑ x,p x=1 := orderedGraphPhysicalTagMass_sum J (fun _=>hK) g hg
  let ν := orderedPhysicalFKWiredMarkLaw s d (orderedCenteredHaloPinned R (R+1)) J (fun _=>hK) g hg
  have hAC : ν ≪ markedPoissonCircleLaw r p :=
    orderedPhysicalFKWiredMarkLaw_absolutelyContinuous s d (orderedCenteredHaloPinned R (R+1)) J (fun _=>hK) g hg
  have hf : ∀ᵐ w ∂ν,∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1 :=
    ((markedPoissonCircle_ae_timeSupport r p hp ∅).mono (fun _ h j=>(h j).1)).filter_mono hAC.ae_le
  have hA : MeasurableSet {C : OrderedFKAmbientDyadicCode|C (a,n,i)=orderedFKAmbientIsDeath a} :=
    (measurable_pi_apply (a,n,i)) (measurableSet_singleton _)
  change ∀ᵐ C ∂ν.map (orderedFKAmbientDyadicReadout (R+1)),_
  apply (ae_map_iff (orderedFKAmbientDyadicReadout_measurable (R+1)).aemeasurable hA).2
  exact hf.mono (fun w hw=>orderedFKAmbientInvalidDyadic_no_mark (R+1) w hw a n i hi)

theorem orderedFKAmbientWiredShellDyadic_zeroPad_ae (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure μ]
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientWiredShellDyadicLaw R K hK g hg) μ) :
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
    have hzero (R : ℕ) : (orderedFKAmbientWiredShellDyadicLaw R K hK g hg).real D=0 := by
      have hz : orderedFKAmbientWiredShellDyadicLaw R K hK g hg D=0 := by
        have h := ae_iff.mp (orderedFKAmbientWiredShellDyadic_invalid_ae R K g hK hg a n i hi)
        exact h
      simp [measureReal_def,hz]
    have hz := tendsto_nhds_unique (hLim.congr hzero) tendsto_const_nhds
    have hnull : μ D=0 := ((ENNReal.toReal_eq_zero_iff (μ D)).mp hz).resolve_right (measure_ne_top μ D)
    have h : ∀ᵐ C ∂μ,C (a,n,i)=orderedFKAmbientIsDeath a := ae_iff.mpr hnull
    exact h.mono (fun _ h _=>h)
  · exact ae_of_all _ (fun _ h=>False.elim (hi h))

theorem orderedFKAmbientWiredShellDyadic_simpleDecoded_ae (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure μ]
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientWiredShellDyadicLaw R K hK g hg) μ)
    (hC : ∀ᵐ C ∂μ,OrderedFKDyadicConsistent orderedFKAmbientIsDeath C) :
    ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C := by
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  have HM := orderedFKAmbientWiredShellDyadic_limit_firstTwoMoments K g hK hg μ hμ
  filter_upwards [hC,orderedFKDecodedTimes_finite_disjoint_ae orderedFKAmbientIsDeath μ r HM,
    orderedFKDecodedTimes_no_dyadic_ae orderedFKAmbientIsDeath μ r HM,
    orderedFKDyadicEvents_ae_simultaneous orderedFKAmbientIsDeath μ r HM,
    orderedFKAmbientWiredShellDyadic_zeroPad_ae K g hK hg μ hμ] with C hc H hd hes hz
  exact ⟨H.1,H.2,hd,fun a n i hi=>orderedFKCodeOccupied_iff_decoded _ _ hc a (hes.2 a) n i hi,hz⟩

theorem orderedFKAmbientWiredShellFiniteSimpleDecoded_ae (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g) :
    ∀ᵐ C ∂orderedFKAmbientWiredShellDyadicLaw R K hK g hg,OrderedFKAmbientSimpleDecoded C := by
  let μ := orderedFKAmbientWiredShellDyadicLaw R K hK g hg
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  have HM := orderedFKAmbientWiredShellDyadic_finite_firstTwoMoments R K g hK hg
  have hPad : ∀ᵐ C ∂μ,OrderedFKDyadicZeroPad orderedFKAmbientIsDeath C := by
    unfold OrderedFKDyadicZeroPad
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro i
    by_cases hi : (2:ℕ)^n ≤ i
    · exact (orderedFKAmbientWiredShellDyadic_invalid_ae R K g hK hg a n i hi).mono (fun _ h _=>h)
    · exact ae_of_all _ (fun _ h=>(hi h).elim)
  filter_upwards [orderedFKAmbientWiredShellDyadicLaw_consistent R K hK g hg,
    orderedFKDecodedTimes_finite_disjoint_ae orderedFKAmbientIsDeath μ r HM,
    orderedFKDecodedTimes_no_dyadic_ae orderedFKAmbientIsDeath μ r HM,
    orderedFKDyadicEvents_ae_simultaneous orderedFKAmbientIsDeath μ r HM,hPad] with C hc H hd hes hz
  exact ⟨H.1,H.2,hd,fun a n i hi=>orderedFKCodeOccupied_iff_decoded _ _ hc a (hes.2 a) n i hi,hz⟩

/-- The named BG physical cylinder limit has an a.s. simple, locally
finite marked representative on the literal unit circle. -/
theorem ordered_BG_wiredAmbientSimpleDecoded (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν) :
    ∀ᵐ C ∂(ν : Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C := by
  have hμ := hBG.physicalCylinderLimit
  have hC := orderedFKDyadic_consistent_ae_of_multitime _ _ orderedFKAmbientIsDeath hμ
    (fun R=>orderedFKAmbientWiredShellDyadicLaw_consistent R K hK g hg)
  exact orderedFKAmbientWiredShellDyadic_simpleDecoded_ae K g hK hg ν hμ hC

variable {V E I : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

theorem orderedFKWindowJoint_wiredAmbient_tendsto (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (s d : E→V) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    (f : E⊕V→OrderedFKAmbientTag) (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg μ) :
    Tendsto (fun R=>(orderedFKAmbientWiredShellDyadicLaw R K hK g hg).real
      (orderedFKWindowCodeEvent s d Q S A f)) atTop
      (𝓝 ((μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKWindowCodeEvent s d Q S A f))) := by
  have hμ := hBG.physicalCylinderLimit
  have hSupp := ordered_BG_wiredAmbientSimpleDecoded K g hK hg μ hBG
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  let c := (orderedFKWindowBadMeshConstant r (orderedFKWindowTagSet f) (Q.card+2)).toReal
  have hGridbad := orderedFKWindowQueryCells_query_separated_eventually Q hQ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hGridbad
  let grid (j : ℕ) := orderedFKWindowCodeGridEvent s d Q S A f (N+j)
  let μs := fun R=>orderedFKAmbientWiredShellDyadicLaw R K hK g hg
  have hErr : Tendsto (fun j : ℕ=>c*((2:ℝ)^(N+j))⁻¹) atTop (𝓝 0) := by
    have hP : Tendsto (fun j : ℕ=>((2:ℝ)⁻¹)^j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [inv_pow,pow_add,mul_assoc,mul_comm,mul_left_comm] using (hP.const_mul (c*((2:ℝ)⁻¹)^N))
  apply orderedFK_uniform_cylinder_approximation
    (grid:=fun j R=>(μs R).real (grid j))
    (b:=fun j=>(μ : Measure OrderedFKAmbientDyadicCode).real (grid j)) hErr
  · intro j
    have hF := orderedFKWindowCodeGridEvent_finite s d Q S A f (N+j)
    have hm : MeasurableSet (grid j) := by
      let F := (grid j).indicator (1 : OrderedFKAmbientDyadicCode→ℝ)
      have hFm : Measurable F := orderedFiniteRationalObservable_measurable hF
      have he : grid j=F ⁻¹' ({1}:Set ℝ) := by
        ext C
        by_cases h : C∈grid j <;> simp [F,Set.indicator,h]
      rw [he]
      exact hFm (measurableSet_singleton _)
    have h := orderedMultitimeCylinder_finiteObservable_tendsto μs μ hμ _ hF
    simpa only [←integral_indicator_one hm,grid] using h
  · intro j
    apply Eventually.of_forall
    intro R
    have h' := hN (N+j) (by omega)
    let _ : IsProbabilityMeasure (μs R) := orderedFKAmbientWiredShellDyadicLaw_isProbability R K hK g hg
    exact orderedFKWindowJoint_code_probability_error s d Q hQ S A f hf (μs R) r
      (orderedFKAmbientWiredShellDyadic_finite_firstTwoMoments R K g hK hg)
      (orderedFKAmbientWiredShellFiniteSimpleDecoded_ae R K g hK hg) (N+j) h'.1 h'.2
  · intro j
    have h' := hN (N+j) (by omega)
    have h := orderedFKWindowJoint_code_probability_error s d Q hQ S A f hf μ r
      (orderedFKAmbientWiredShellDyadic_limit_firstTwoMoments K g hK hg μ hμ) hSupp (N+j) h'.1 h'.2
    simpa only [abs_sub_comm] using h

end TFIMCKG
