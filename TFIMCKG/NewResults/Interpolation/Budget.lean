module

public import TFIMCKG.NewResults.Interpolation.Clock
public import TFIMCKG.ExteriorClockExponentialBudget

/-! Averaging the upper line in the native real clock. This uses the
finite-exponential strip bound to control the increment in L5781–5784. -/

@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private theorem unit_avg_le (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in Icc (-1:ℝ) 1, f x) ≤ Real.sqrt 2 *
      Real.sqrt (∫ x in Icc (-1:ℝ) 1, (f x)^2) := by
  let μ : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) μ :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have h2 : Integrable (fun x => f x ^ 2) μ :=
    (hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have h := shortRoot_integral_sq f h1 h2 (fun _ => zero_le_one) (fun _ => sq_nonneg _)
    (fun x => by rw [Real.norm_eq_abs, sq_abs, one_mul])
  have hv : (∫ _x, (1:ℝ) ∂μ) = 2 := by
    simp [μ, Real.volume_real_Icc]
    norm_num
  rw [hv] at h
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h'

private theorem unit_defect_le (f : ℝ → ℝ) (hf : Continuous f)
    (hi : Integrable (fun x => exteriorClockSech x * f x ^ 2)) :
    (∫ x in Icc (-1:ℝ) 1, f x) ≤ Real.sqrt 2 * (Real.exp Real.pi *
      Real.sqrt (∫ x, exteriorClockSech x * f x ^ 2)) := by
  have hs : (∫ x in Icc (-1:ℝ) 1, (f x)^2) ≤
      (Real.exp Real.pi)^2 * (∫ x, exteriorClockSech x * f x ^ 2) := by
    rw [← integral_const_mul]
    have hpos (x : ℝ) : 0 ≤ (Real.exp Real.pi)^2 * (exteriorClockSech x * f x ^ 2) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (gaussianParentTimeWeight_pos x).le (sq_nonneg _))
    have hg := hi.const_mul ((Real.exp Real.pi)^2)
    refine le_trans ?_ (setIntegral_le_integral (s := Icc (-1:ℝ) 1) hg (ae_of_all _ hpos))
    apply integral_mono_ae ((hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc) hg.integrableOn
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    have h := shortRoot_sech_shift 0 x
    rw [zero_add, show exteriorClockSech 0 = 1 by simp [exteriorClockSech]] at h
    have hx' := abs_le.mpr hx
    rw [← mul_assoc]
    apply le_mul_of_one_le_left (sq_nonneg _)
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (gaussianParentTimeWeight_pos _).le
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    exact mul_le_of_le_one_right (by positivity) hx'
  apply (unit_avg_le f hf).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_sqrt hs).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

def shortRootTopConstant : ℝ :=
  Real.sqrt 2 * (Real.exp (1/4 + Real.pi) +
    Real.exp (1/4 + Real.log 4 + 2*Real.pi + (2*Real.pi)^2 + Real.pi^2))

theorem shortRootTopConstant_pos : 0 < shortRootTopConstant := by
  unfold shortRootTopConstant
  positivity

private theorem damped_growth (t : ℝ) :
    ‖Complex.exp (((1/2:ℂ)-Complex.I*t)^2)‖ *
      (Real.sqrt 2 * (Real.exp Real.pi + exteriorClockStripConstant t)) ≤ shortRootTopConstant := by
  have he : ‖Complex.exp (((1/2:ℂ)-Complex.I*t)^2)‖ = Real.exp (1/4-t^2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [sq, Complex.mul_re]
    ring
  rw [he, mul_left_comm, mul_add, ← Real.exp_add, exterior_clockStripConstant_exp, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [sq_nonneg t]))
    (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (|t| - Real.pi), sq_abs t]))

private theorem top_budget {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : h ≤ 1) (t : ℝ) (F : ℝ → E) (d i : ℝ → ℝ)
    (hd : Continuous d) (hi : Continuous i)
    (he : Integrable (fun x => exteriorClockSech x * d x ^ 2))
    (hinc : (∫ x in Icc (-1:ℝ) 1, i x ^ 2) ≤
      exteriorClockStripConstant t ^ 2 * (∫ x, exteriorClockSech x * d x ^ 2))
    (hp : ∀ x, ‖F x‖ ≤ ‖Complex.exp (((1/2:ℂ)-Complex.I*t)^2)‖ * (d x + i x)) :
    ‖∫ x in Icc (-h) h, F x‖ ≤ shortRootTopConstant *
      Real.sqrt (∫ x, exteriorClockSech x * d x ^ 2) := by
  let c := ‖Complex.exp (((1/2:ℂ)-Complex.I*t)^2)‖
  let e := Real.sqrt (∫ x, exteriorClockSech x * d x ^ 2)
  have h₁ := unit_defect_le d hd he
  have h₂ : (∫ x in Icc (-1:ℝ) 1, i x) ≤ Real.sqrt 2 * (exteriorClockStripConstant t * e) := by
    refine (unit_avg_le i hi).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine (Real.sqrt_le_sqrt hinc).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by rw [exterior_clockStripConstant_exp]; positivity)]
  have hc : Continuous (fun x => c * (d x + i x)) := continuous_const.mul (hd.add hi)
  calc
    _ ≤ ∫ x in Icc (-h) h, c * (d x + i x) :=
      norm_integral_le_of_norm_le (hc.continuousOn.integrableOn_compact isCompact_Icc)
        (ae_of_all _ hp)
    _ ≤ ∫ x in Icc (-1:ℝ) 1, c * (d x + i x) :=
      setIntegral_mono_set (hc.continuousOn.integrableOn_compact isCompact_Icc)
        (ae_of_all _ fun x => (norm_nonneg _).trans (hp x))
        (ae_of_all _ fun _ hx => Icc_subset_Icc (neg_le_neg hh) hh hx)
    _ ≤ c * (Real.sqrt 2 * (Real.exp Real.pi * e) +
        Real.sqrt 2 * (exteriorClockStripConstant t * e)) := by
      rw [integral_const_mul, integral_add (hd.continuousOn.integrableOn_compact isCompact_Icc)
        (hi.continuousOn.integrableOn_compact isCompact_Icc)]
      exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (norm_nonneg _)
    _ = c * (Real.sqrt 2 * (Real.exp Real.pi + exteriorClockStripConstant t)) * e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (damped_growth t) (Real.sqrt_nonneg _)

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Average on any subwindow of the real unit clock before normalizing.
The height of the complex argument no longer enters the constant. -/
theorem shortRoot_damped_upper {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (r : FaithfulDensityMatrix n) {b : ℝ → ℂ} (hb : Continuous b)
    (hc : HasCompactSupport b) {h : ℝ} (hh : h ≤ 1) (v t : ℝ) :
    let M := ∫ z, b z • gaussianJump Q A z
    let B := heisenbergTime Q M v
    let H := matrixLog r.matrix r.posDef
    let z := (1/2:ℂ)-Complex.I*t
    ‖∫ x in Icc (-h) h, gaussianVectorizeEquiv n (shortRootFamily Q H
      (exteriorImaginaryHalf Q (heisenbergTime Q B x)) z)‖ ≤
      shortRootTopConstant * Real.sqrt (∫ z, ‖b z‖^2 / gaussianWeight z) *
        Real.exp (Real.pi*|v|) * Real.sqrt (gaussianParentProposalForm Q A (CFC.sqrt r.matrix)) := by
  intro M B H z
  let f := exteriorContourSignal Q B r
  let d (x : ℝ) := cutHSNorm (f x - f (x - Complex.I/2))
  let i (x : ℝ) := cutHSNorm (f ((x+t : ℝ) : ℂ) - f x)
  have hf : Continuous f := shortRoot_contour_continuous hQ B r
  have hd : Continuous d := shortRoot_defect_continuous hQ B r
  have hi : Continuous i := exterior_cutHSNorm_continuous.comp
    ((hf.comp (Complex.continuous_ofReal.comp (continuous_id.add continuous_const))).sub
      (hf.comp Complex.continuous_ofReal))
  obtain ⟨he, hcost⟩ := shortRoot_clock_energy hQ A r hb hc v
  apply (top_budget hh t _ d i hd hi he (exterior_actual_contour_strip_sq Q B hQ r t)
    (fun x => shortRootFamily_top_point Q B hQ r x t)).trans
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcost) shortRootTopConstant_pos.le).trans_eq
  have hn := shortRoot_mark_cost_nonneg b
  rw [Real.sqrt_mul (mul_nonneg hn (Real.exp_pos _).le), Real.sqrt_mul hn,
    show Real.exp (2*Real.pi*|v|) = Real.exp (Real.pi*|v|)^2 by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]
  ring

end TFIMCKG
