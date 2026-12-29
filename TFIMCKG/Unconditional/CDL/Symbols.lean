module
public import TFIMCKG.Unconditional.CDL.Cauchy
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Holomorphic symbols for the logarithmic kernel

The inverse exponential divided difference supplies the removable value at
zero. We estimate the two signed hyperbolic functions by subtracting the
absolute value of the real part, leaving a bounded remainder on a strip. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open Set Metric
open scoped Topology

/-- The factor `u/(1-exp(-u))` in the differential of the logarithm. -/
def phi (z : ℂ) : ℂ := (dslope Complex.exp 0 (-z))⁻¹

theorem phi_zero : phi 0 = 1 := by
  rw [phi, neg_zero, dslope_same, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero, inv_one]

private theorem log_exp {z : ℂ} (hz : z ∈ strip 3) :
    Complex.log (Complex.exp z) = z := by
  have hh := abs_lt.mp (show |z.im| < 3 from hz)
  exact Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

private theorem neg_mem {z : ℂ} (hz : z ∈ strip 3) : -z ∈ strip 3 := by
  simpa [strip] using hz

private theorem expSlope_ne_zero {z : ℂ} (hz : z ∈ strip 3) :
    dslope Complex.exp 0 z ≠ 0 := by
  by_cases he : z = 0
  · rw [he, dslope_same, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero]
    exact one_ne_zero
  intro hd
  have hu := sub_smul_dslope Complex.exp 0 z
  rw [hd, smul_zero, Complex.exp_zero] at hu
  have hv := log_exp hz
  rw [sub_eq_zero.mp hu.symm, Complex.log_one] at hv
  exact he hv.symm

theorem phi_mul {z : ℂ} (hz : z ∈ strip 3) :
    phi z * (1 - Complex.exp (-z)) = z := by
  have hu := sub_smul_dslope Complex.exp 0 (-z)
  rw [sub_zero, smul_eq_mul, neg_mul, Complex.exp_zero, neg_eq_iff_eq_neg, neg_sub] at hu
  rw [phi, ← hu, mul_left_comm, inv_mul_cancel₀ (expSlope_ne_zero (neg_mem hz)), mul_one]

theorem phi_real_mul (u : ℝ) :
    phi u * ↑(1 - Real.exp (-u)) = (u : ℂ) := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
  exact phi_mul (by simp [strip])

theorem phi_diff : DifferentiableOn ℂ phi (strip 3) := by
  have h : Differentiable ℂ (dslope Complex.exp 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (Filter.univ_mem : (univ : Set ℂ) ∈ 𝓝 (0:ℂ))).mpr
      Complex.differentiable_exp.differentiableOn
  exact (h.comp differentiable_id.neg).differentiableOn.inv
    (fun _ hz => expSlope_ne_zero (neg_mem hz))

/-- The balanced factor `u/(2 sinh(u/2))`. -/
def theta (z : ℂ) : ℂ := Complex.exp (-(z/2)) * phi z

theorem theta_diff : DifferentiableOn ℂ theta (strip 3) :=
  (show Differentiable ℂ (fun z : ℂ => Complex.exp (-(z/2))) by fun_prop).differentiableOn.mul
    phi_diff

private theorem theta_mul {z : ℂ} (hz : z ∈ strip 3) :
    theta z * (Complex.exp (z/2) - Complex.exp (-(z/2))) = z := by
  rw [theta, mul_comm _ (phi z), mul_assoc, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, show -(z/2) + -(z/2) = -z by ring, phi_mul hz]

/-- The two cases `z coth(z/2)` and `z tanh(z/2)` for sign `1` and `-1`. -/
def shape (s z : ℂ) : ℂ :=
  if s = 1 then 2*phi z - z else z * (Complex.exp z - 1) / (Complex.exp z + 1)

private theorem exp_add_one_ne_zero {z : ℂ} (hz : z ∈ strip 3) : Complex.exp z + 1 ≠ 0 := by
  intro he
  have he' := log_exp hz
  rw [eq_neg_of_add_eq_zero_left he, Complex.log_neg_one] at he'
  have him := congrArg Complex.im he'
  simp only [Complex.mul_I_im, Complex.ofReal_re] at him
  have hh := (abs_lt.mp (show |z.im| < 3 from hz)).2
  linarith only [him, hh, Real.pi_gt_three]

theorem shape_diff (s : ℂ) : DifferentiableOn ℂ (shape s) (strip 3) := by
  unfold shape
  by_cases hs : s = 1
  · simp only [hs, ite_true]
    exact (phi_diff.const_mul 2).sub differentiableOn_id
  · simp only [hs, ite_false]
    exact (differentiableOn_id.mul (Complex.differentiable_exp.differentiableOn.sub_const 1)).div
      (Complex.differentiable_exp.differentiableOn.add_const 1) (fun _ hz => exp_add_one_ne_zero hz)

theorem shape_mul {s z : ℂ} (hs : s = 1 ∨ s = -1) (hz : z ∈ strip 3) :
    shape s z * (Complex.exp z - s) = z * (Complex.exp z + s) := by
  rcases hs with rfl | rfl
  · have hu := congrArg (fun t => t * Complex.exp z) (phi_mul hz)
    simp only [mul_assoc, sub_mul, one_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero] at hu
    simp only [shape, ite_true]
    linear_combination 2*hu
  · simp only [shape, show (-1:ℂ) ≠ 1 by norm_num, ite_false, sub_neg_eq_add, ← sub_eq_add_neg]
    exact div_mul_cancel₀ _ (exp_add_one_ne_zero hz)

private theorem strip_mono {z : ℂ} (hz : z ∈ strip 2) : z ∈ strip 3 :=
  lt_trans (show |z.im| < 2 from hz) (by norm_num : (2:ℝ) < 3)

private theorem bounded_of_tail {f : ℂ → ℂ} (hc : ContinuousOn f (strip 3)) (B : ℝ)
    (h : ∀ z ∈ strip 2, 1 ≤ |z.re| → ‖f z‖ ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ strip 2, ‖f z‖ ≤ M := by
  let S := closedBall (0:ℂ) 3 ∩ {z : ℂ | |z.im| ≤ 2}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le Complex.continuous_im.abs continuous_const)
  have hsub : S ⊆ strip 3 := fun _ hz => hz.2.trans_lt (by norm_num : (2:ℝ) < 3)
  obtain ⟨M, hM⟩ := hS.bddAbove_image (hc.mono hsub).norm
  refine ⟨max 0 (max M B), le_max_left _ _, ?_⟩
  intro z hz
  refine le_trans ?_ (le_max_right _ _)
  rcases le_total 1 |z.re| with hx | hx
  · exact (h z hz hx).trans (le_max_right _ _)
  have him := (show |z.im| < 2 from hz).le
  have hmem : z ∈ S := by
    refine ⟨?_, him⟩
    rw [mem_closedBall, dist_zero_right]
    linarith only [Complex.norm_le_abs_re_add_abs_im z, him, hx]
  exact (hM ⟨z, hmem, rfl⟩).trans (le_max_left _ _)

private theorem large_norm {z : ℂ} (hz : z ∈ strip 2) (hx : 1 ≤ |z.re|) :
    ‖z‖ ≤ 3*|z.re| := by
  linarith only [Complex.norm_le_abs_re_add_abs_im z, hx, show |z.im| < 2 from hz]

theorem theta_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ strip 2, ‖theta z‖ ≤ M := by
  apply bounded_of_tail theta_diff.continuousOn 6
  intro z hz hx
  have hden : |z.re|/2 ≤ ‖Complex.exp (z/2) - Complex.exp (-(z/2))‖ := by
    have h := abs_norm_sub_norm_le (Complex.exp (z/2)) (Complex.exp (-(z/2)))
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.div_ofNat_re] at h
    refine le_trans ?_ h
    rcases le_total 0 z.re with hp | hp
    · rw [abs_of_nonneg hp]
      refine le_trans ?_ (le_abs_self _)
      linarith only [Real.add_one_le_exp (z.re/2), Real.exp_le_one_iff.mpr
        (show -(z.re/2) ≤ 0 by linarith)]
    · rw [abs_of_nonpos hp]
      refine le_trans ?_ (neg_le_abs _)
      linarith only [Real.add_one_le_exp (-(z.re/2)), Real.exp_le_one_iff.mpr
        (show z.re/2 ≤ 0 by linarith)]
  have h := congrArg norm (theta_mul (strip_mono hz))
  rw [norm_mul] at h
  exact le_of_mul_le_mul_right
    (h.le.trans ((large_norm hz hx).trans (by linarith only [hden])))
    (lt_of_lt_of_le (by linarith only [hx]) hden)

private theorem shape_large_pos {s z : ℂ} (hs : s = 1 ∨ s = -1) (hz : z ∈ strip 2)
    (hx : 1 ≤ z.re) : ‖shape s z - z‖ ≤ 6 := by
  have hden : z.re ≤ ‖Complex.exp z - s‖ := by
    have h := norm_sub_norm_le (Complex.exp z) s
    rw [Complex.norm_exp, show ‖s‖ = 1 by rcases hs with rfl | rfl <;> simp] at h
    linarith only [h, Real.add_one_le_exp z.re]
  have he : (shape s z - z) * (Complex.exp z - s) = 2 * z * s := by
    linear_combination shape_mul hs (strip_mono hz)
  have h := congrArg norm he
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    show ‖s‖ = 1 by rcases hs with rfl | rfl <;> simp, mul_one] at h
  have hz' := large_norm hz (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by linarith only [hx])] at hz'
  exact le_of_mul_le_mul_right (h.le.trans (by linarith only [hz', hden]))
    (lt_of_lt_of_le (by linarith only [hx]) hden)

private theorem shape_large_neg {s z : ℂ} (hs : s = 1 ∨ s = -1) (hz : z ∈ strip 2)
    (hx : 1 ≤ -z.re) : ‖shape s z + z‖ ≤ 6 := by
  have hden : -z.re ≤ ‖1 - s * Complex.exp (-z)‖ := by
    have h := norm_sub_norm_le (s * Complex.exp (-z)) (1:ℂ)
    rw [norm_sub_rev, norm_mul, Complex.norm_exp, Complex.neg_re,
      show ‖s‖ = 1 by rcases hs with rfl | rfl <;> simp, one_mul, norm_one] at h
    linarith only [h, Real.add_one_le_exp (-z.re)]
  have h₁ : (shape s z + z) * (Complex.exp z - s) = 2 * z * Complex.exp z := by
    linear_combination shape_mul hs (strip_mono hz)
  have h₂ := congrArg (fun w => w * Complex.exp (-z)) h₁
  simp only [mul_assoc, sub_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one] at h₂
  have h := congrArg norm h₂
  rw [norm_mul, norm_mul, Complex.norm_ofNat] at h
  have hz' := large_norm hz (hx.trans (neg_le_abs _))
  rw [abs_of_nonpos (by linarith only [hx])] at hz'
  exact le_of_mul_le_mul_right (h.le.trans (by linarith only [hz', hden]))
    (lt_of_lt_of_le (by linarith only [hx]) hden)

theorem shape_bound {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ strip 2, ‖shape s z - (|z.re| : ℝ)‖ ≤ M := by
  apply bounded_of_tail ((shape_diff s).continuousOn.sub
    (show Continuous (fun z : ℂ => (↑|z.re| : ℂ)) by fun_prop).continuousOn) 8
  intro z hz hx
  change ‖shape s z - (|z.re| : ℝ)‖ ≤ 8
  have hnorm : ‖z - (z.re:ℂ)‖ ≤ 2 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa using (show |z.im| < 2 from hz).le
  rcases le_total 0 z.re with hp | hp
  · rw [abs_of_nonneg hp] at hx ⊢
    linarith only [norm_sub_le_norm_sub_add_norm_sub (shape s z) z (z.re:ℂ),
      hnorm, shape_large_pos hs hz hx]
  · rw [abs_of_nonpos hp, Complex.ofReal_neg, sub_neg_eq_add]
    rw [abs_of_nonpos hp] at hx
    have h := norm_sub_le_norm_sub_add_norm_sub (shape s z) (-z) (-(z.re:ℂ))
    rw [sub_neg_eq_add, sub_neg_eq_add, neg_sub_neg, norm_sub_rev (z.re:ℂ)] at h
    linarith only [h, hnorm, shape_large_neg hs hz hx]

end TFIMCKG.CDL
