module

public import TFIMCKG.NewResults.Schatten.Even
import Mathlib.Analysis.MeanInequalities

/-! Triangle inequality for the Schatten norms of positive even order. -/

public section

namespace TFIMCKG
open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n]

private theorem norm_col_mul_rpow (X U : Matrix n n ℂ) (i : n) (m : ℕ) :
    ‖WithLp.toLp 2 ((X * U).col i)‖ ^ (2 * (m : ℝ)) =
      ((Uᴴ * (Xᴴ * X) * U) i i).re ^ m := by
  rw [Real.rpow_mul_natCast (norm_nonneg _), Real.rpow_two,
    norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h : Uᴴ * (Xᴴ * X) * U = (X * U)ᴴ * (X * U) := by
    simp only [Matrix.conjTranspose_mul, mul_assoc]
  rw [h]
  rfl

variable [DecidableEq n]

/-- In an eigenbasis of the Gram matrix of the sum, the Schatten norm
is the ℓ^(2m) norm of the column lengths. For each summand the same
expression is bounded by its Schatten norm. -/
theorem schattenEven_add_le {m : ℕ} (hm : 0 < m) (X Y : Matrix n n ℂ) :
    schattenEven m (X + Y) ≤ schattenEven m X + schattenEven m Y := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self (X + Y)).isHermitian
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  let f (A : Matrix n n ℂ) (i : n) := ‖WithLp.toLp 2 ((A * U).col i)‖
  have hf (A : Matrix n n ℂ) (i : n) : 0 ≤ f A i := norm_nonneg _
  have hp : 1 ≤ 2 * (m : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hsum : (∑ i, f (X + Y) i ^ (2 * (m : ℝ))) =
      (((X + Y)ᴴ * (X + Y)) ^ m).trace.re := by
    have he : Uᴴ * ((X + Y)ᴴ * (X + Y)) * U =
        Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
      have hd := h.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at hd
      exact hd
    rw [disorderedTracePower_spectrum _ h]
    simp only [f, norm_col_mul_rpow, he, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hle (A : Matrix n n ℂ) :
      (∑ i, f A i ^ (2 * (m : ℝ))) ^ (2 * (m : ℝ))⁻¹ ≤ schattenEven m A := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (hf A i) _) ?_ (by positivity)
    simp only [f, norm_col_mul_rpow]
    exact disorderedTracePower_unitary_diagonal_le _ U
      (Matrix.posSemidef_conjTranspose_mul_self A)
      (Unitary.coe_star_mul_self h.eigenvectorUnitary)
      (Unitary.coe_mul_star_self h.eigenvectorUnitary) m
  have hmink := Real.Lp_add_le_of_nonneg Finset.univ hp
    (fun i _ => hf X i) (fun i _ => hf Y i)
  rw [one_div] at hmink
  refine le_trans ?_ (hmink.trans (add_le_add (hle X) (hle Y)))
  unfold schattenEven
  refine Real.rpow_le_rpow (schattenEven_moment_nonneg _ _) ?_ (by positivity)
  rw [← hsum]
  refine Finset.sum_le_sum fun i _ =>
    Real.rpow_le_rpow (hf (X + Y) i) ?_ (by positivity)
  dsimp only [f]
  rw [add_mul]
  exact norm_add_le (WithLp.toLp 2 ((X * U).col i)) (WithLp.toLp 2 ((Y * U).col i))

end TFIMCKG
