module

public import TFIMCKG.NewResults.Interpolation.Mark
public import TFIMCKG.ExteriorClockMatrix
public import TFIMCKG.ExteriorMismatchAveraging

/-! Translation in the physical clock, L5779–5784. Use the full sech measure
to keep the clock cost independent of both Hamiltonians and the mark. -/

public section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem shortRoot_sech_shift (x v : ℝ) :
    exteriorClockSech x ≤ Real.exp (2*Real.pi*|v|) * exteriorClockSech (x+v) := by
  let a := 2*Real.pi
  have ha : 0 ≤ a := by unfold a; positivity
  change (Real.cosh (a*x))⁻¹ ≤ Real.exp (a*|v|) * (Real.cosh (a*(x+v)))⁻¹
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _), one_mul]
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self v) ha)
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs v) ha)
  rw [mul_neg] at h₂
  rw [Real.cosh_eq, Real.cosh_eq, mul_add, Real.exp_add, neg_add, Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (a*x)).le,
    mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-(a*x))).le]

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem shortRoot_half_time (Q M : Matrix n n ℂ) (v : ℝ) :
    exteriorImaginaryHalf Q (heisenbergTime Q M v) =
      heisenbergTime Q (exteriorImaginaryHalf Q M) v := by
  simpa only [show (2:ℝ)*(1/2)=1 by norm_num, one_smul] using shortRoot_shift_time Q M (1/2) v

theorem shortRoot_contour_continuous {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (M : Matrix n n ℂ) (r : FaithfulDensityMatrix n) :
    Continuous (exteriorContourSignal Q M r) := by
  change Continuous (fun w => exteriorContourSignal Q M r w)
  simp_rw [exterior_contour_finite_exponential hQ]
  fun_prop

theorem shortRoot_shifted_defect (Q M : Matrix n n ℂ) (r : FaithfulDensityMatrix n) (v x : ℝ) :
    let f := exteriorContourSignal Q (heisenbergTime Q M v) r
    cutHSNorm (f x - f (x - Complex.I/2)) =
      cutHSNorm (exteriorProposalGradientMap Q (CFC.sqrt r.matrix) (x+v) M) := by
  intro f
  unfold f
  rw [exteriorContourSignal_defect_norm, exteriorProposalGradientMap_apply]
  change cutHSNorm (_ - _ * heisenbergTime Q (exteriorImaginaryHalf Q (heisenbergTime Q M v)) x) = _
  rw [shortRoot_half_time, shortRoot_heisenberg_add, shortRoot_heisenberg_add, add_comm x v]
  rfl

theorem shortRoot_defect_continuous [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (M : Matrix n n ℂ) (r : FaithfulDensityMatrix n) :
    let f := exteriorContourSignal Q M r
    Continuous (fun x : ℝ => cutHSNorm (f x - f (x - Complex.I/2))) := by
  intro f
  have hf : Continuous f := shortRoot_contour_continuous hQ M r
  exact exterior_cutHSNorm_continuous.comp
    ((hf.comp Complex.continuous_ofReal).sub (hf.comp (Complex.continuous_ofReal.sub continuous_const)))

theorem shortRoot_mark_cost_nonneg (b : ℝ → ℂ) :
    0 ≤ (∫ z, ‖b z‖^2 / gaussianWeight z) :=
  integral_nonneg fun z => div_nonneg (sq_nonneg _) (gaussianWeight_pos z).le

/-- A single translated mark has the exact clock growth needed before taking
the square root. The argument includes zero proposal energy. -/
theorem shortRoot_clock_energy [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (r : FaithfulDensityMatrix n) {b : ℝ → ℂ} (hb : Continuous b)
    (hc : HasCompactSupport b) (v : ℝ) :
    let M := ∫ z, b z • gaussianJump Q A z
    let f := exteriorContourSignal Q (heisenbergTime Q M v) r
    let e := fun x : ℝ => exteriorClockSech x * cutHSNorm (f x - f (x - Complex.I/2))^2
    Integrable e ∧ (∫ x, e x) ≤
      (∫ z, ‖b z‖^2 / gaussianWeight z) * Real.exp (2*Real.pi*|v|) *
        gaussianParentProposalForm Q A (CFC.sqrt r.matrix) := by
  intro M f e
  let X := CFC.sqrt r.matrix
  let w := ∫ z, ‖b z‖^2 / gaussianWeight z
  let c := w * Real.exp (2*Real.pi*|v|)
  let g (x : ℝ) := ∫ z, gaussianParentGradientDensity Q A X x z
  let q (x : ℝ) := gaussianParentTimeWeight x * g x
  have hq : Integrable q := integrable_gaussianParentProposalTimeIntegrand hQ A X
  have hq' : Integrable (fun x => c * q (x+v)) := (hq.comp_add_right v).const_mul _
  have hnn (x : ℝ) : 0 ≤ e x := mul_nonneg (gaussianParentTimeWeight_pos x).le (sq_nonneg _)
  have hle (x : ℝ) : e x ≤ c * q (x+v) := by
    have hg : 0 ≤ g (x+v) := integral_nonneg fun z =>
      mul_nonneg (gaussianWeight_pos z).le (gaussianHSNormSq_nonneg _)
    unfold e f
    rw [shortRoot_shifted_defect]
    calc
      _ ≤ exteriorClockSech x * (w * g (x+v)) :=
        mul_le_mul_of_nonneg_left (shortRoot_mark_gradient hQ A X hb hc (x+v))
          (gaussianParentTimeWeight_pos x).le
      _ ≤ Real.exp (2*Real.pi*|v|) * exteriorClockSech (x+v) * (w * g (x+v)) :=
        mul_le_mul_of_nonneg_right (shortRoot_sech_shift x v)
          (mul_nonneg (shortRoot_mark_cost_nonneg _) hg)
      _ = c * q (x+v) := by unfold c q gaussianParentTimeWeight exteriorClockSech; ring
  have hw : Continuous exteriorClockSech := by
    unfold exteriorClockSech
    exact (show Continuous (fun x : ℝ => Real.cosh (2*Real.pi*x)) by fun_prop).inv₀
      fun _ => (Real.cosh_pos _).ne'
  have he : Continuous e := hw.mul ((shortRoot_defect_continuous hQ (heisenbergTime Q M v) r).pow 2)
  have hi := hq'.mono' he.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hnn x)]; exact hle x)
  refine ⟨hi, (integral_mono hi hq' hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self q v]
  rfl

end TFIMCKG
