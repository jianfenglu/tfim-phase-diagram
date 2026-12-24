module

public import TFIMCKG.GaussianLocalParent

/-! Volume-independent scalar weights for the Gaussian cut estimate in (10). -/

@[expose] public noncomputable section

open MeasureTheory
namespace TFIMCKG

/-- The right-endpoint modular shift converts the transition weight into
an unshifted Gaussian after squaring. -/
theorem gaussianWeight_mul_shift_sq (z : ℝ) :
    gaussianWeight z * Real.exp (z / 2 + 1 / 4)^2 = Real.exp (-(z^2) / 2) := by
  rw [gaussianWeight]
  simp only [pow_two]
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- A two-sided bound on the exact `sech` time weight. -/
theorem gaussianParentTimeWeight_le_abs (v : ℝ) :
    gaussianParentTimeWeight v ≤ 2 * Real.exp (-(2 * Real.pi) * |v|) := by
  have hc : Real.cosh (2 * Real.pi * v) = Real.cosh (2 * Real.pi * |v|) := by
    by_cases h : 0 ≤ v
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), mul_neg, Real.cosh_neg]
  rw [gaussianParentTimeWeight, hc, inv_eq_one_div, div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq]
  have he : Real.exp (-(2 * Real.pi) * |v|) * Real.exp (2 * Real.pi * |v|) = 1 := by
    rw [← Real.exp_add, show -(2 * Real.pi) * |v| + 2 * Real.pi * |v| = 0 by ring, Real.exp_zero]
  nlinarith [mul_pos (Real.exp_pos (-(2 * Real.pi) * |v|))
    (Real.exp_pos (-(2 * Real.pi * |v|)))]

private theorem integrable_decay_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ => Real.exp (-a * |v|)) := by
  have hp : IntegrableOn (fun v : ℝ => Real.exp (-a * |v|)) (Set.Ioi 0) := by
    apply (exp_neg_integrableOn_Ioi 0 ha).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [abs_of_nonneg (le_of_lt hv)]
  have hh := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := fun v : ℝ => Real.exp (-a * |v|))
    (s := Set.Ioi 0)
  have hn : IntegrableOn (fun v : ℝ => Real.exp (-a * |v|)) (Set.Iio 0) := by
    convert hh.mpr hp using 1
    · ext v
      simp
    · ext v
      simp
  simpa only [Set.Iio_union_Ici, integrableOn_univ] using
    hn.union ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hp)

/-- The clipping at 1 allows exponential decay in the cut radius at
arbitrarily large finite propagation velocity. Only the reduced velocity
`θ * ν` must be below the exact `sech` exponent. -/
theorem gaussianParentTime_cut_envelope {x ν θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hν : θ * ν < 2 * Real.pi) :
    (∫ v : ℝ, gaussianParentTimeWeight v * min 1 (Real.exp (-x + ν * |v|))) ≤
      (∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi - θ * ν) * |v|)) * Real.exp (-θ * x) := by
  let a := 2 * Real.pi - θ * ν
  let f (v : ℝ) := gaussianParentTimeWeight v * min 1 (Real.exp (-x + ν * |v|))
  let g (v : ℝ) := (2 * Real.exp (-a * |v|)) * Real.exp (-θ * x)
  have hg : Integrable g := ((integrable_decay_abs (sub_pos.mpr hν)).const_mul 2).mul_const _
  have hfg (v : ℝ) : f v ≤ g v := by
    let t := -x + ν * |v|
    have ht : min 1 (Real.exp t) ≤ Real.exp (θ * t) := by
      by_cases h : 0 ≤ t
      · exact (min_le_left _ _).trans (Real.one_le_exp_iff.mpr (mul_nonneg hθ0 h))
      · exact (min_le_right _ _).trans
          (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (neg_nonneg.mpr (le_of_not_ge h))]))
    calc
      f v ≤ (2 * Real.exp (-(2 * Real.pi) * |v|)) * Real.exp (θ * t) :=
        mul_le_mul (gaussianParentTimeWeight_le_abs v) ht
          (le_min zero_le_one (Real.exp_pos _).le) (by positivity)
      _ = g v := by
        dsimp [g, t, a]
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hfcont : Continuous f := by
    have hw : Continuous gaussianParentTimeWeight := by
      unfold gaussianParentTimeWeight
      exact (Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun _ => (Real.cosh_pos _).ne')
    dsimp [f]
    exact hw.mul (continuous_const.min (Real.continuous_exp.comp (by fun_prop)))
  have hf : Integrable f := hg.mono' hfcont.aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hfg v
    · exact mul_nonneg (gaussianParentTimeWeight_pos _).le (le_min zero_le_one (Real.exp_pos _).le))
  change (∫ v : ℝ, f v) ≤ _
  rw [← integral_mul_const]
  exact integral_mono hf hg hfg


/-- The frequency factor incurred when both endpoints are compared is
dominated by a sum of two scalar Gaussians. -/
theorem gaussianCutFrequency_le (z : ℝ) :
    gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4)) ^ 2 ≤
      2 * (gaussianWeight z + Real.exp (-(z^2) / 2)) := by
  have hc : (1 + Real.exp (z / 2 + 1 / 4)) ^ 2 ≤
      2 * (1 + Real.exp (z / 2 + 1 / 4)^2) := by
    nlinarith [sq_nonneg (Real.exp (z / 2 + 1 / 4) - 1)]
  calc
    _ ≤ gaussianWeight z * (2 * (1 + Real.exp (z / 2 + 1 / 4)^2)) :=
      mul_le_mul_of_nonneg_left hc (gaussianWeight_pos z).le
    _ = _ := by rw [← mul_assoc, mul_comm (gaussianWeight z) 2, mul_assoc, mul_add, mul_one,
                    gaussianWeight_mul_shift_sq]

/-- The exact two-ended frequency cost has finite mass, uniformly in all
Hamiltonian and volume parameters. -/
theorem integrable_gaussianCutFrequency :
    Integrable (fun z : ℝ => gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) := by
  have hg : Integrable (fun z : ℝ => Real.exp (-(z^2) / 2)) := by
    convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1
    ext z
    congr 1
    ring
  have hsum := (integrable_gaussianWeight.add hg).const_mul (2 : ℝ)
  apply hsum.mono'
  · have hc : Continuous (fun z : ℝ => gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) := by
      unfold gaussianWeight
      fun_prop
    exact hc.aestronglyMeasurable
  · exact ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianWeight_pos z).le (sq_nonneg _))]
      exact gaussianCutFrequency_le z)

/-- In the Hilbert–Schmidt lift the square-difference costs exactly a
sum-of-sizes factor times a norm difference. No normalization or lattice
volume occurs in this analytic estimate. -/
theorem cut_abs_norm_sq_sub_le {E : Type*} [NormedAddCommGroup E] (u w : E) :
    |‖u‖^2 - ‖w‖^2| ≤ (‖u‖ + ‖w‖) * ‖u - w‖ := by
  calc
    _ = (‖u‖ + ‖w‖) * |‖u‖ - ‖w‖| := by
      rw [show ‖u‖^2 - ‖w‖^2 = (‖u‖ + ‖w‖)*(‖u‖ - ‖w‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u w)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))


/-- Translating the time in a clipped propagation bound costs at most
one exponential moment, rather than a change in the cutoff exponent. -/
theorem cut_min_exp_add_le (x ν v t : ℝ) (hν : 0 ≤ ν) :
    min 1 (Real.exp (-x + ν * |v+t|)) ≤
      Real.exp (ν * |t|) * min 1 (Real.exp (-x + ν * |v|)) := by
  have ha : Real.exp (-x + ν * |v+t|) ≤ Real.exp (ν * |t|) * Real.exp (-x + ν * |v|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (abs_add_le v t) hν
    linarith
  have h1 : 1 ≤ Real.exp (ν * |t|) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hν (abs_nonneg _))
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one]
  exact le_min ((min_le_left _ _).trans h1) ((min_le_right _ _).trans ha)

/-- The Gaussian filter has exponential moments at every finite velocity. -/
theorem integrable_cutGaussianMoment (ν : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-t^2) * Real.exp (ν * |t|)) := by
  have h := (integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)).const_mul
    (Real.exp (ν^2/2))
  apply h.mono'
  · exact (by fun_prop : Continuous (fun t : ℝ =>
      Real.exp (-t^2) * Real.exp (ν * |t|))).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
      ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (|t| - ν), sq_abs t]

/-- The Gaussian convolution in real time preserves the clipped spatial
decay, multiplying it by a finite scalar constant only. -/
theorem gaussianConvolution_cut_envelope (x ν v : ℝ) (hν : 0 ≤ ν) :
    (∫ t : ℝ, Real.exp (-t^2) * min 1 (Real.exp (-x + ν * |v+t|))) ≤
      (∫ t : ℝ, Real.exp (-t^2) * Real.exp (ν * |t|)) *
        min 1 (Real.exp (-x + ν * |v|)) := by
  let f (t : ℝ) := Real.exp (-t^2) * min 1 (Real.exp (-x + ν * |v+t|))
  let g (t : ℝ) := Real.exp (-t^2) * Real.exp (ν * |t|) *
    min 1 (Real.exp (-x + ν * |v|))
  have hg : Integrable g := (integrable_cutGaussianMoment ν).mul_const _
  have hfg (t : ℝ) : f t ≤ g t := by
    dsimp [f, g]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cut_min_exp_add_le x ν v t hν) (Real.exp_pos _).le
  have hf : Integrable f := hg.mono' (by
    dsimp [f]
    fun_prop) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hfg t
      · exact mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (Real.exp_pos _).le))
  change (∫ t : ℝ, f t) ≤ _
  rw [← integral_mul_const]
  exact integral_mono hf hg hfg


/-- Integrate pointwise unweighted energy-density comparison using the
literal frequency and time weights. The spatial dynamics are confined
to the single pointwise comparison hypothesis. -/
theorem gaussianCut_integrated_bound
    (F G : ℝ → ℝ → ℝ) {x ν θ A : ℝ} (hA : 0 ≤ A)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hν : θ * ν < 2 * Real.pi)
    (hF : ∀ v, Integrable (fun z => gaussianWeight z * F v z))
    (hG : ∀ v, Integrable (fun z => gaussianWeight z * G v z))
    (hFt : Integrable (fun v => gaussianParentTimeWeight v *
      ∫ z, gaussianWeight z * F v z))
    (hGt : Integrable (fun v => gaussianParentTimeWeight v *
      ∫ z, gaussianWeight z * G v z))
    (hpt : ∀ v z, |F v z - G v z| ≤
      A * (1 + Real.exp (z / 2 + 1 / 4)) ^ 2 * min 1 (Real.exp (-x + ν * |v|))) :
    |(∫ v, gaussianParentTimeWeight v * ∫ z, gaussianWeight z * F v z) -
      (∫ v, gaussianParentTimeWeight v * ∫ z, gaussianWeight z * G v z)| ≤
      A * (∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) *
        ((∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi - θ * ν) * |v|)) *
         Real.exp (-θ * x)) := by
  let c (z : ℝ) := gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4)) ^ 2
  let m (v : ℝ) := min 1 (Real.exp (-x + ν * |v|))
  let B := A * ∫ z : ℝ, c z
  have hm (v : ℝ) : 0 ≤ m v := le_min zero_le_one (Real.exp_pos _).le
  have hm1 (v : ℝ) : m v ≤ 1 := min_le_left _ _
  have hB : 0 ≤ B :=
    mul_nonneg hA (integral_nonneg fun z => mul_nonneg (gaussianWeight_pos z).le (sq_nonneg _))
  have htime : Integrable (fun v : ℝ => gaussianParentTimeWeight v * m v) := by
    apply integrable_gaussianParentTimeWeight.mono'
    · have hw : Continuous gaussianParentTimeWeight := by
        unfold gaussianParentTimeWeight
        exact (Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun _ => (Real.cosh_pos _).ne')
      exact (hw.mul (by dsimp [m]; fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ (fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianParentTimeWeight_pos _).le (hm v))]
        exact mul_le_of_le_one_right (gaussianParentTimeWeight_pos _).le (hm1 v))
  have hinner (v : ℝ) :
      |(∫ z, gaussianWeight z * F v z) - (∫ z, gaussianWeight z * G v z)| ≤ B * m v := by
    rw [← integral_sub (hF v) (hG v)]
    have he : Integrable (fun z : ℝ => (A * m v) * c z) :=
      integrable_gaussianCutFrequency.const_mul _
    calc
      _ ≤ ∫ z : ℝ, |gaussianWeight z * F v z - gaussianWeight z * G v z| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, (A * m v) * c z := by
        apply integral_mono ((hF v).sub (hG v)).abs he
        intro z
        simp only [Pi.sub_apply]
        rw [← mul_sub, abs_mul, abs_of_nonneg (gaussianWeight_pos _).le]
        calc
          _ ≤ gaussianWeight z * (A * (1 + Real.exp (z / 2 + 1 / 4)) ^ 2 * m v) :=
            mul_le_mul_of_nonneg_left (hpt v z) (gaussianWeight_pos _).le
          _ = _ := by dsimp [c]; ring
      _ = B * m v := by
        rw [integral_const_mul]
        dsimp [B]
        ring
  rw [← integral_sub hFt hGt]
  calc
    _ ≤ ∫ v : ℝ, |gaussianParentTimeWeight v * (∫ z, gaussianWeight z * F v z) -
          gaussianParentTimeWeight v * (∫ z, gaussianWeight z * G v z)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ v : ℝ, B * (gaussianParentTimeWeight v * m v) := by
      apply integral_mono (hFt.sub hGt).abs (htime.const_mul B)
      intro v
      simp only [Pi.sub_apply]
      rw [← mul_sub, abs_mul, abs_of_nonneg (gaussianParentTimeWeight_pos _).le, ← mul_assoc,
        mul_comm B (gaussianParentTimeWeight v), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hinner v) (gaussianParentTimeWeight_pos _).le
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (gaussianParentTime_cut_envelope hθ0 hθ1 hν) hB


open scoped Matrix Matrix.Norms.Operator

/-- Apply the two integral estimates directly to the manuscript's exact
local parent form. The remaining comparison hypothesis concerns only the
unweighted squared gradient at one time and frequency. -/
theorem gaussianParentProposalForm_cut_of_density
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q K : Matrix n n ℂ} (hQ : Q.IsHermitian) (hK : K.IsHermitian)
    (S Y : Matrix n n ℂ) {x ν θ A : ℝ} (hA : 0 ≤ A)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hν : θ * ν < 2 * Real.pi)
    (hpt : ∀ v z, |gaussianHSNormSq (gaussianParentGradient Q S v z Y) -
      gaussianHSNormSq (gaussianParentGradient K S v z Y)| ≤
      A * (1 + Real.exp (z / 2 + 1 / 4)) ^ 2 * min 1 (Real.exp (-x + ν * |v|))) :
    |gaussianParentProposalForm Q S Y - gaussianParentProposalForm K S Y| ≤
      A * (∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) *
        ((∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi - θ * ν) * |v|)) *
         Real.exp (-θ * x)) :=
  gaussianCut_integrated_bound
    (fun v z => gaussianHSNormSq (gaussianParentGradient Q S v z Y))
    (fun v z => gaussianHSNormSq (gaussianParentGradient K S v z Y)) hA hθ0 hθ1 hν
    (fun v => integrable_gaussianParentGradientDensity hQ S Y v)
    (fun v => integrable_gaussianParentGradientDensity hK S Y v)
    (integrable_gaussianParentProposalTimeIntegrand hQ S Y)
    (integrable_gaussianParentProposalTimeIntegrand hK S Y) hpt

end TFIMCKG
