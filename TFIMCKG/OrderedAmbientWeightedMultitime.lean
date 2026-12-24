module
public import TFIMCKG.OrderedPhysicalRationalKernelBound
public import TFIMCKG.OrderedLocalGridExpectationError

/-! Uniform finite-coordinate approximation of a real physical
observable yields the *weighted* cylinder limits from ordinary
multitime convergence. No quantitative hypotheses are left over
from the actual path grid moments. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology BigOperators

structure OrderedAmbientRodApproximation {J : Type} [Fintype J]
    (loc : J→ℤ×ℤ) (F : OrderedGlobalRationalPath→ℝ) where
  grid : ℕ→OrderedGlobalRationalPath→ℝ
  constant : ℝ
  bound : ℝ
  constant_nonneg : 0≤constant
  measurable : Measurable F
  finite : ∀ M,OrderedFiniteRationalObservable (grid M)
  physical_bound : ∀ p : (ℤ×ℤ)→ℝ→Bool,
    (∀ z,OrderedFiniteJump (fun t=>spin (p z t))) →
    |F (orderedWorldlineRationalRead p)|≤bound
  error : ∀ M (p : (ℤ×ℤ)→ℝ→Bool),
    (∀ z,OrderedFiniteJump (fun t=>spin (p z t))) →
    |F (orderedWorldlineRationalRead p)-grid M (orderedWorldlineRationalRead p)|≤
      constant * ∑ j,orderedRodGridDefect M (fun q=>p (loc j) (q.val:ℝ))

variable {J Ω : Type} [Fintype J] [MeasurableSpace Ω]

theorem orderedFiniteRationalObservable_integrable {f : OrderedGlobalRationalPath→ℝ}
    (h : OrderedFiniteRationalObservable f) (μ : Measure OrderedGlobalRationalPath)
    [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨S,G,rfl⟩ := h
  have hBound := (Set.finite_range (fun x=>|G x|)).bddAbove
  obtain ⟨B,hB⟩ := hBound
  exact (integrable_const B).mono'
    ((measurable_of_countable G).comp (Measurable.of_eval (fun i=>measurable_pi_apply i.val))).aestronglyMeasurable
    (ae_of_all _ (fun x=>by rw [Real.norm_eq_abs]; exact hB (Set.mem_range_self _)))

theorem orderedAmbientRodApprox_integrable
    (loc : J→ℤ×ℤ) (F : OrderedGlobalRationalPath→ℝ) (A : OrderedAmbientRodApproximation loc F)
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hR : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hSupport : orderedPhysicalWorldlineSupport μ P) :
    Integrable F (μ.map (fun w=>orderedWorldlineRationalRead (P w))) := by
  rw [integrable_map_measure A.measurable.aestronglyMeasurable hR.aemeasurable]
  refine (integrable_const A.bound).mono' (A.measurable.comp hR).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr hSupport] with w hw
  simpa only [Real.norm_eq_abs,Function.comp_apply] using A.physical_bound (P w) hw

theorem orderedAmbientRodApprox_weighted_error
    (loc : J→ℤ×ℤ) (F : OrderedGlobalRationalPath→ℝ) (A : OrderedAmbientRodApproximation loc F)
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hR : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (D : Set OrderedGlobalRationalPath) (hD : MeasurableSet D) (M : ℕ) (L : ℝ)
    (hMoment : ∀ j, (∫ X,orderedRodGridDefect M (orderedGlobalRationalRod (loc j) X)
      ∂μ.map (fun w=>orderedWorldlineRationalRead (P w)))≤L) :
    let ν := μ.map (fun w=>orderedWorldlineRationalRead (P w))
    |(∫ X in D,F X ∂ν)-(∫ X in D,A.grid M X ∂ν)|≤
      A.constant*((Fintype.card J:ℝ)*L) := by
  dsimp only
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  let ν := μ.map R
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ R
  let N (w : Ω) := ∑ j,orderedRodGridDefect M (orderedGlobalRationalRod (loc j) (R w))
  have hi (j : J) : Integrable (fun w=>orderedRodGridDefect M (orderedGlobalRationalRod (loc j) (R w))) μ :=
    (integrable_const (2:ℝ)).mono'
      ((orderedRodGridDefect_measurable M).comp ((orderedGlobalRationalRod_measurable (loc j)).comp hR)).aestronglyMeasurable
      (ae_of_all _ (fun w=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (orderedRodGridDefect_bounds M _).1]
        exact (orderedRodGridDefect_bounds M _).2))
  have hN : Integrable N μ := integrable_finsetSum _ (fun j _=>hi j)
  have hN0 : ∀ᵐ w ∂μ,0≤N w := ae_of_all _ (fun _=>Finset.sum_nonneg
    (fun j _=>(orderedRodGridDefect_bounds M _).1))
  have hJ : (∫ w,N w ∂μ)≤(Fintype.card J:ℝ)*L := by
    unfold N
    rw [integral_finsetSum _ (fun j _=>hi j)]
    calc
      _ ≤ ∑ j : J,L := by
        apply Finset.sum_le_sum
        intro j _
        have hEq := integral_map (show Measurable R from hR).aemeasurable
          ((orderedRodGridDefect_measurable M).comp (orderedGlobalRationalRod_measurable (loc j))).aestronglyMeasurable
          (μ:=μ)
        exact hEq.symm.trans_le (hMoment j)
      _ = _ := by simp
  apply orderedLocalGrid_setIntegral_error_of_mapped μ R hR F (A.grid M)
    (orderedAmbientRodApprox_integrable loc F A μ P hR hSupport)
    (orderedFiniteRationalObservable_integrable (A.finite M) ν)
    D hD N hN hN0 A.constant _ A.constant_nonneg hJ
  filter_upwards [ae_all_iff.mpr hSupport] with w hw
  exact A.error M (P w) hw

theorem orderedMultitime_setIntegral_of_finite_indicator {I : Type}
    (μs : ℕ→Measure (I→Bool)) (μ : Measure (I→Bool))
    (hConv : OrderedMultitimeCylinderConvergence μs μ)
    (D : Set (I→Bool)) (hD : MeasurableSet D)
    (hDfin : OrderedFiniteRationalObservable (D.indicator (1 : (I→Bool)→ℝ)))
    (G : (I→Bool)→ℝ) (hG : OrderedFiniteRationalObservable G) :
    Tendsto (fun n=>∫x in D,G x ∂μs n) atTop (𝓝 (∫x in D,G x ∂μ)) := by
  obtain ⟨S,f,hf⟩ := orderedFiniteRationalObservable_mul hDfin hG
  have he : (fun x=>D.indicator (1 : (I→Bool)→ℝ) x*G x) = D.indicator G := by
    funext x
    by_cases h : x∈D <;> simp [h]
  rw [he] at hf
  have h := hConv S f
  rw [←hf] at h
  simpa only [integral_indicator hD] using h

theorem orderedAmbientRodApprox_weighted_limit
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (loc : J→ℤ×ℤ) (F : OrderedGlobalRationalPath→ℝ) (A : OrderedAmbientRodApproximation loc F)
    (wall : OrderedBoxWall) (pad : Bool) (g : ℝ≥0) (K : ℝ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hR : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R wall g K pad)
      (μ.map (fun w=>orderedWorldlineRationalRead (P w))))
    (D : Set OrderedGlobalRationalPath) (hD : MeasurableSet D)
    (hDfin : OrderedFiniteRationalObservable (D.indicator (1 : OrderedGlobalRationalPath→ℝ))) :
    Tendsto (fun R=>∫ X in D,F X ∂orderedAmbientRationalGibbs R wall g K pad)
      atTop (𝓝 (∫ X in D,F X ∂μ.map (fun w=>orderedWorldlineRationalRead (P w)))) := by
  let C := A.constant*(Fintype.card J:ℝ)*Real.exp (8*|K|+2*(g:ℝ))*2
  have hZero : Tendsto (fun M : ℕ=>C/((M:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,one_mul,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul C
  refine orderedUniformMultitime_approximation_limit _ _ _ _ _ _
    (fun M=>orderedMultitime_setIntegral_of_finite_indicator _ _ hConv D hD hDfin _ (A.finite M))
    hZero hZero ?_ ?_
  · intro M
    filter_upwards [eventually_all.mpr (fun j : J=>orderedAmbientGridDefect_eventual
      (loc j) wall pad g K M)] with R hRj
    let N := orderedAmbientMarkedGibbs R wall g K
    let _ : IsProbabilityMeasure N := orderedAmbientMarkedGibbs_isProbability R wall g K
    let PP := orderedAmbientPhysicalPadded R pad
    have hRd : (fun w=>orderedWorldlineRationalRead (PP w))=orderedAmbientRationalReadout R pad :=
      funext (orderedAmbientPhysicalPadded_read R pad)
    have hMe : Measurable (fun w=>orderedWorldlineRationalRead (PP w)) :=
      hRd ▸ orderedAmbientRationalReadout_measurable R pad
    have hSupp : orderedPhysicalWorldlineSupport N PP :=
      fun z=>ae_of_all _ (fun w=>orderedAmbientPhysicalPadded_finiteJump R pad w z)
    have hb := orderedAmbientRodApprox_weighted_error loc F A N PP hMe hSupp D
      hD M
      (Real.exp (8*|K|+2*(g:ℝ))*(2/((M:ℝ)+1))) (by
        intro j
        rw [hRd]
        exact hRj j)
    rw [hRd] at hb
    exact hb.trans_eq (by unfold C; ring)
  · intro M
    rw [abs_sub_comm]
    have hb := orderedAmbientRodApprox_weighted_error loc F A μ P hR hSupport D
      hD M
      (Real.exp (8*|K|+2*(g:ℝ))*(2/((M:ℝ)+1))) (fun j=>
        orderedRodGridDefect_limit_expectation (loc j) wall pad g K M μ P hR hSupport hConv)
    exact hb.trans_eq (by unfold C; ring)

end TFIMCKG
