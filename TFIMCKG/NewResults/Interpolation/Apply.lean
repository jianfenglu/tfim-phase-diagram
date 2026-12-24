module

public import TFIMCKG.NewResults.ShortRoot.Local
public import TFIMCKG.NewResults.Interpolation.Top
import TFIMCKG.NewResults.Interpolation.Average
import Mathlib.MeasureTheory.Group.Integral

/-! Applying the compact frequency mark and clock average to a matrix
and bounding the shifted operator, Appendix L.2.2, p. 156, L5774–5779. -/

public section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem shortRoot_integrable_time {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) {w : X → ℂ} (hw : Integrable w μ)
    {u : X → ℝ} (hu : Measurable u) :
    Integrable (fun x => w x • heisenbergTime Q A (u x)) μ := by
  have ht : Continuous (heisenbergTime Q A) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heisenbergTime_cut Q A t).continuousAt
  exact hw.smul_bdd ‖A‖ (ht.stronglyMeasurable.comp_measurable hu).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_heisenbergTime_spectral Q A hQ (u x)).le)

/-- The original jump uses the ℓ∞ operator norm. The identity equivalence
transports its Bochner integral to the spectral norm without any estimate. -/
private theorem shortRoot_jump_spectral (Q A : Matrix n n ℂ) (z : ℝ) :
    (∫ t : ℝ, ((gaussianNormalization : ℂ) *
      Complex.exp (-((t : ℂ)^2) - Complex.I * (z : ℂ) * (t : ℂ))) • heisenbergTime Q A t) =
      gaussianJump Q A z := by
  exact @ContinuousLinearEquiv.integral_comp_comm ℝ (Matrix n n ℂ) (Matrix n n ℂ)
    _ volume ℝ _ Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
    Matrix.instL2OpNormedAddCommGroup inferInstance inferInstance Matrix.linftyOpNormedSpace
    (ContinuousLinearEquiv.refl ℝ _) (fun t => ((gaussianNormalization : ℂ) *
      Complex.exp (-((t : ℂ)^2) - Complex.I * (z : ℂ) * (t : ℂ))) • heisenbergTime Q A t)

/-- Apply the compact mark to the literal Gaussian jumps by Fubini. -/
theorem shortRoot_filter_mark [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ)
    {b k₀ : ℝ → ℂ} (hb : Continuous b) (hc : HasCompactSupport b)
    (he : ∀ t : ℝ, k₀ t = ∫ z : ℝ, b z * ((gaussianNormalization : ℂ) *
      Complex.exp (-((t : ℂ)^2) - Complex.I * (z : ℂ) * (t : ℂ)))) :
    (∫ t, k₀ t • heisenbergTime Q A t) = ∫ z, b z • gaussianJump Q A z := by
  let g (t z : ℝ) := (gaussianNormalization : ℂ) *
    Complex.exp (-((t : ℂ)^2) - Complex.I * (z : ℂ) * (t : ℂ))
  have hg : Integrable (fun t : ℝ => ‖(gaussianNormalization : ℂ)‖ * Real.exp (-t^2)) := by
    simpa only [neg_one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul ‖(gaussianNormalization : ℂ)‖
  have hw : Integrable (fun p : ℝ × ℝ => b p.2 * g p.1 p.2) (volume.prod volume) := by
    have hd : Continuous (fun p : ℝ × ℝ => g p.1 p.2) := by unfold g; fun_prop
    refine (hg.mul_prod (hb.integrable_of_hasCompactSupport hc).norm).mono'
      ((hb.comp continuous_snd).mul hd).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [g]
    rw [norm_mul, mul_comm ‖b p.2‖, norm_mul, Complex.norm_exp]
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  have hi := shortRoot_integrable_time hQ A hw measurable_fst
  simp_rw [he, ← integral_smul_const]
  rw [integral_integral_swap (f := fun t z => (b z * g t z) • heisenbergTime Q A t) hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [mul_smul (b z), integral_smul]
  exact congrArg (b z • ·) (shortRoot_jump_spectral Q A z)

/-- Real translation of the kernel becomes Heisenberg time evolution of
the filtered proposal. Average the translates over the clock interval. -/
theorem shortRoot_average_apply [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) {k₀ k : ℝ → ℂ} (hk₀ : Continuous k₀) (hi₀ : Integrable k₀)
    (h : ℝ) (he : ∀ t : ℝ, k t = (2*h)⁻¹ • (∫ x in Icc (-h) h, k₀ (t-x))) :
    (∫ t, k t • heisenbergTime Q A t) =
      (2*h)⁻¹ • (∫ x in Icc (-h) h, heisenbergTime Q (∫ t, k₀ t • heisenbergTime Q A t) x) := by
  have hi := shortRoot_integrable_time hQ A (shortRoot_average_integrable h hk₀ hi₀) measurable_fst
  have ht : Integrable (fun t => k₀ t • heisenbergTime Q A t) :=
    shortRoot_integrable_time hQ A hi₀ measurable_id
  simp_rw [he, smul_assoc, ← integral_smul_const]
  rw [integral_smul,
    integral_integral_swap (f := fun t x => k₀ (t-x) • heisenbergTime Q A t) hi]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  let T := (LinearMap.mulLeftRight ℂ (NormedSpace.exp ((Complex.I * (x : ℂ)) • Q),
    NormedSpace.exp ((-Complex.I * (x : ℂ)) • Q))).toContinuousLinearMap
  change (∫ t, k₀ (t-x) • heisenbergTime Q A t) = T (∫ t, k₀ t • heisenbergTime Q A t)
  rw [← T.integral_comp_comm ht,
    ← integral_add_right_eq_self (fun t => k₀ (t-x) • heisenbergTime Q A t) x]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [add_sub_cancel_right, map_smul]
  exact congrArg (k₀ t • ·) (shortRoot_heisenberg_add Q A x t).symm

/-- The same L¹ budget controls the shifted filter for every proposal
with shifted norm at most two. -/
theorem shortRoot_filter_shift_le [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) {s : ℝ} (hA : ‖exteriorImaginaryHalf ((2*s) • Q) A‖ ≤ 2)
    {k : ℝ → ℂ} (hi : Integrable k) :
    ‖exteriorImaginaryHalf ((2*s) • Q) (∫ t, k t • heisenbergTime Q A t)‖ ≤
      2 * (∫ t, ‖k t‖) := by
  let D := (2*s) • Q
  let T := (LinearMap.mulLeftRight ℂ (NormedSpace.exp ((1/2 : ℂ) • D),
    NormedSpace.exp ((-1/2 : ℂ) • D))).toContinuousLinearMap
  change ‖T (∫ t, k t • heisenbergTime Q A t)‖ ≤ _
  have ht : Integrable (fun t => k t • heisenbergTime Q A t) :=
    shortRoot_integrable_time hQ A hi measurable_id
  rw [← T.integral_comp_comm ht, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul 2) (ae_of_all _ fun t => ?_)
  rw [map_smul, norm_smul]
  change ‖k t‖ * ‖exteriorImaginaryHalf ((2*s) • Q) (heisenbergTime Q A t)‖ ≤ _
  rw [shortRoot_shift_time, norm_heisenbergTime_spectral _ _ hQ, mul_comm]
  exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)

end TFIMCKG
