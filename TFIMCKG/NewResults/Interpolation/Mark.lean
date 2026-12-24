module

public import TFIMCKG.ExteriorTruncatedGradient
public import TFIMCKG.NewResults.Interpolation.Top

/-! The compact frequency mark in Appendix L.2.2, L5779–5784.
The price of the mark is its squared norm against the reciprocal Gaussian.
The second factor retains the original two-ended proposal and its weight. -/

public section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

theorem shortRoot_integral_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} (F : ℝ → E) {a b : ℝ → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (ha0 : ∀ z, 0 ≤ a z) (hb0 : ∀ z, 0 ≤ b z) (he : ∀ z, ‖F z‖^2 = a z * b z) :
    ‖∫ z, F z ∂μ‖^2 ≤ (∫ z, a z ∂μ) * (∫ z, b z ∂μ) := by
  have hmem {f : ℝ → ℝ} (hf : Integrable f μ) (hn : ∀ z, 0 ≤ f z) :
      MemLp (fun z => Real.sqrt (f z)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hf.aestronglyMeasurable)).mpr
    simpa only [Function.comp_apply, Real.sq_sqrt (hn _)] using hf
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun z => Real.sqrt (a z)) (g := fun z => Real.sqrt (b z))
    (ae_of_all μ fun _ => Real.sqrt_nonneg _) (ae_of_all μ fun _ => Real.sqrt_nonneg _)
    (by simpa using hmem ha ha0) (by simpa using hmem hb hb0)
  have e (z : ℝ) : Real.sqrt (a z) * Real.sqrt (b z) = ‖F z‖ := by
    rw [← Real.sqrt_mul (ha0 _), ← he, Real.sqrt_sq (norm_nonneg _)]
  simp only [e, Real.rpow_two, Real.sq_sqrt (ha0 _), Real.sq_sqrt (hb0 _)] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm F).trans h) 2).trans_eq
  rw [mul_pow, Real.sq_sqrt (integral_nonneg ha0), Real.sq_sqrt (integral_nonneg hb0)]

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem shortRoot_mark_integrable {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ)
    {b : ℝ → ℂ} (hb : Continuous b) (hc : HasCompactSupport b) :
    Integrable (fun z => b z • gaussianJump Q A z) :=
  (hb.smul (continuous_gaussianJump_frequency hQ A)).integrable_of_hasCompactSupport
    (hc.smul_right (f' := gaussianJump Q A))

theorem shortRoot_mark_price {b : ℝ → ℂ} (hb : Continuous b) (hc : HasCompactSupport b) :
    Integrable (fun z => ‖b z‖^2 / gaussianWeight z) := by
  have hw : Continuous gaussianWeight := by unfold gaussianWeight; fun_prop
  apply ((hb.norm.pow 2).div hw (fun z => (gaussianWeight_pos z).ne')).integrable_of_hasCompactSupport
  have h : HasCompactSupport (fun z => ‖b z‖^2) :=
    hc.comp_left (g := fun x => ‖x‖^2) (by simp)
  simp only [div_eq_mul_inv]
  exact h.mul_right (f' := fun z => (gaussianWeight z)⁻¹)

private theorem gradient_smul (Q Y M : Matrix n n ℂ) (v : ℝ) (c : ℂ) :
    exteriorProposalGradientMap Q Y v (c • M) = c • exteriorProposalGradientMap Q Y v M := by
  simp only [exteriorProposalGradientMap_apply, heisenbergTime,
    Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The same scalar price works for all labels, volumes, states and real times. -/
theorem shortRoot_mark_gradient {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A Y : Matrix n n ℂ)
    {b : ℝ → ℂ} (hb : Continuous b) (hc : HasCompactSupport b) (v : ℝ) :
    cutHSNorm (exteriorProposalGradientMap Q Y v (∫ z, b z • gaussianJump Q A z)) ^ 2 ≤
      (∫ z, ‖b z‖^2 / gaussianWeight z) * (∫ z, gaussianParentGradientDensity Q A Y v z) := by
  let G := exteriorProposalGradientMap Q Y v
  let V := (gaussianVectorizeEquiv n).toLinearMap.toContinuousLinearMap
  have hj := shortRoot_mark_integrable hQ A hb hc
  rw [← shortRoot_hs_eq]
  change ‖V (G (∫ z, b z • gaussianJump Q A z))‖^2 ≤ _
  rw [← G.integral_comp_comm hj, ← V.integral_comp_comm (G.integrable_comp hj)]
  apply shortRoot_integral_sq _ (shortRoot_mark_price hb hc)
    (integrable_gaussianParentGradientDensity hQ A Y v)
    (fun z => div_nonneg (sq_nonneg _) (gaussianWeight_pos z).le)
    (fun z => mul_nonneg (gaussianWeight_pos z).le (gaussianHSNormSq_nonneg _))
  intro z
  unfold G
  rw [gradient_smul, map_smul, norm_smul, mul_pow, gaussianParentGradientDensity,
    ← mul_assoc, div_mul_cancel₀ _ (gaussianWeight_pos z).ne']
  change ‖b z‖ ^ 2 * ‖gaussianVectorizeEquiv n _‖ ^ 2 = _
  rw [gaussianVectorize_norm_sq, exteriorProposalGradientMap_apply]
  rfl

end TFIMCKG
