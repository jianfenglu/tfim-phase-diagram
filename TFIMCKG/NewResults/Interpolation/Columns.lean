module

public import TFIMCKG.NewResults.Schatten.Even
public import TFIMCKG.GaussianCutOperatorNorm
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Scalar tests for the interpolation from operator norm to Hilbert–Schmidt
norm. The basis and the column functionals depend only on the matrix at
the interpolation point. They stay fixed on the entire strip. -/

public section

namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem interpolation_column_sq (Y : Matrix n n ℂ) (i : n) :
    ‖WithLp.toLp 2 (Y.col i)‖ ^ 2 = ((Yᴴ * Y) i i).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private noncomputable def interpolationColumn (U : Matrix n n ℂ) (i : n) :
    Matrix n n ℂ →L[ℂ] EuclideanSpace ℂ n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Y => WithLp.toLp 2 ((Y * U).col i)
    map_add' := fun X Y => by rw [add_mul]; rfl
    map_smul' := fun c X => by rw [Matrix.smul_mul]; rfl }

private theorem interpolationColumn_norm (U X : Matrix n n ℂ) (hu : Uᴴ * U = 1) (i : n) :
    ‖interpolationColumn U i X‖ ≤ ‖X‖ := by
  have h : ‖WithLp.toLp 2 (U.col i)‖ = 1 := by
    have he := interpolation_column_sq U i
    rw [hu, Matrix.one_apply_eq, Complex.one_re] at he
    nlinarith [norm_nonneg (WithLp.toLp 2 (U.col i))]
  have hle := Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 (U.col i))
  rw [h, mul_one] at hle
  exact hle

private theorem interpolationColumn_sum (U X : Matrix n n ℂ) (hu : U * Uᴴ = 1) :
    ∑ i, ‖interpolationColumn U i X‖ ^ 2 = ‖gaussianVectorizeEquiv n X‖ ^ 2 := by
  have he : ((X * U)ᴴ * (X * U)).trace = (Xᴴ * X).trace := by
    rw [Matrix.conjTranspose_mul, ← mul_assoc, Matrix.trace_mul_cycle,
      Matrix.trace_mul_cycle, ← mul_assoc, mul_assoc X U Uᴴ, hu, mul_one, Matrix.trace_mul_comm]
  change ∑ i, ‖WithLp.toLp 2 ((X*U).col i)‖ ^ 2 = _
  simp_rw [interpolation_column_sq]
  rw [← Complex.re_sum, gaussianVectorize_norm_sq]
  change ((X * U)ᴴ * (X * U)).trace.re = _
  rw [he, trace_conjTranspose_mul_eq_gaussianHSNormSq, Complex.ofReal_re]

/-- A finite family of scalar tests attaining the Schatten moment at X
while contracting both endpoint norms for every matrix. -/
theorem exists_interpolation_columns (X : Matrix n n ℂ) (m : ℕ) (hm : 0 < m) :
    ∃ f : n → Matrix n n ℂ →L[ℂ] ℂ,
      (∀ i Y, ‖f i Y‖ ≤ ‖Y‖) ∧
      (∀ Y, ∑ i, ‖f i Y‖ ^ 2 ≤ ‖gaussianVectorizeEquiv n Y‖ ^ 2) ∧
      (∀ i, f i X = (‖f i X‖ : ℂ)) ∧ ∑ i, ‖f i X‖ ^ (2*m) = schattenEven m X ^ (2*m) := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  choose g hg hX using fun i : n => exists_dual_vector'' ℂ (interpolationColumn U i X)
  let f (i : n) := (g i).comp (interpolationColumn U i)
  have hle (i : n) (Y : Matrix n n ℂ) : ‖f i Y‖ ≤ ‖interpolationColumn U i Y‖ :=
    ((g i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hg i))
  have he (i : n) : f i X = (‖interpolationColumn U i X‖ : ℂ) := hX i
  have he' (i : n) : ‖f i X‖ = ‖interpolationColumn U i X‖ := by
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  refine ⟨f, fun i Y => (hle i Y).trans (interpolationColumn_norm U Y hu i), ?_, ?_, ?_⟩
  · intro Y
    rw [← interpolationColumn_sum U Y hv]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hle i Y) _
  · intro i
    rw [he', he]
  · have hd : (X * U)ᴴ * (X * U) = Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
      have ht := h.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at ht
      rw [Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc Uᴴ]
      exact ht
    rw [schattenEven_pow hm, disorderedTracePower_spectrum _ h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he', pow_mul]
    change (‖WithLp.toLp 2 ((X*U).col i)‖^2)^m = _
    rw [interpolation_column_sq, hd, Matrix.diagonal_apply_eq, Complex.ofReal_re]

end TFIMCKG
