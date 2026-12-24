module

public import TFIMCKG.NewResults.Schatten.Even
import Mathlib.Analysis.MeanInequalities

/-! A trace pairing bound for the dual element of an even Schatten norm. -/

public section

namespace TFIMCKG
open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n]

private theorem sum_mul_pow_le_lp {p : ℕ} (hp : 1 < p)
    {f g : n → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, f i * g i ^ (p - 1) ≤
      (∑ i, f i ^ p) ^ (p : ℝ)⁻¹ * ((∑ i, g i ^ p) ^ (p : ℝ)⁻¹) ^ (p - 1) := by
  let q := Real.conjExponent (p : ℝ)
  have h : Real.HolderConjugate p q := .conjExponent (by exact_mod_cast hp)
  have hpow (i : n) : (g i ^ (p - 1)) ^ q = g i ^ p := by
    rw [← Real.rpow_natCast_mul (hg i), Nat.cast_sub hp.le, Nat.cast_one,
      h.sub_one_mul_conj, Real.rpow_natCast]
  have hinv : 1 / q = (p : ℝ)⁻¹ * ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp.le, Nat.cast_one, ← h.div_conj_eq_sub_one, ← mul_div_assoc,
      inv_mul_cancel₀ h.ne_zero]
  have hsum := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ h (fun i _ => hf i)
    (fun i _ => pow_nonneg (hg i) (p - 1))
  rw [hinv, one_div] at hsum
  simp only [hpow, Real.rpow_natCast] at hsum
  rw [Real.rpow_mul_natCast (Finset.sum_nonneg fun i _ => pow_nonneg (hg i) p)] at hsum
  exact hsum

variable [DecidableEq n]

private theorem trace_dual_in_eigenbasis (X Y : Matrix n n ℂ)
    (h : (Yᴴ * Y).IsHermitian) (k : ℕ) :
    let U : Matrix n n ℂ := h.eigenvectorUnitary
    (X * ((Yᴴ * Y) ^ k * Yᴴ)).trace =
      ∑ i, ((Y * U)ᴴ * (X * U)) i i * (↑(h.eigenvalues i ^ k) : ℂ) := by
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  let D := Matrix.diagonal fun i => (↑(h.eigenvalues i ^ k) : ℂ)
  have hpow : (Yᴴ * Y) ^ k = U * D * Uᴴ := by
    rw [← cfc_pow_id (R := ℝ) (Yᴴ * Y) k h.isSelfAdjoint, h.cfc_eq,
      Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  have ht : (X * ((Yᴴ * Y) ^ k * Yᴴ)).trace =
      ((Y * U)ᴴ * (X * U) * D).trace := by
    rw [← mul_assoc, Matrix.trace_mul_cycle, hpow, ← mul_assoc, Matrix.trace_mul_comm _ Uᴴ]
    simp only [Matrix.conjTranspose_mul, mul_assoc]
  rw [ht, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => Matrix.mul_diagonal _ _ i i

/-- Pairing with the unnormalized norming functional of Y at order 2m. -/
theorem schattenEven_trace_dual {m : ℕ} (hm : 0 < m) (X Y : Matrix n n ℂ) :
    ‖(X * ((Yᴴ * Y) ^ (m - 1) * Yᴴ)).trace‖ ≤
      schattenEven m X * schattenEven m Y ^ (2 * m - 1) := by
  have hY := Matrix.posSemidef_conjTranspose_mul_self Y
  let h := hY.isHermitian
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  let f (A : Matrix n n ℂ) (i : n) := ‖WithLp.toLp 2 ((A * U)ᵀ i)‖
  have hf (A : Matrix n n ℂ) (i : n) : 0 ≤ f A i := norm_nonneg _
  have hsq (A : Matrix n n ℂ) (i : n) :
      f A i ^ 2 = ((Uᴴ * (Aᴴ * A) * U) i i).re := by
    dsimp only [f]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_matrix_col_col, Matrix.conjTranspose_mul]
    simp only [mul_assoc]
    rfl
  have heig (i : n) : f Y i ^ 2 = h.eigenvalues i := by
    have hd : Uᴴ * (Yᴴ * Y) * U = Matrix.diagonal (fun j => (h.eigenvalues j : ℂ)) := by
      have he := h.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at he
      exact he
    rw [hsq, hd, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hle (A : Matrix n n ℂ) :
      (∑ i, f A i ^ (2 * m)) ^ ((2 * m : ℕ) : ℝ)⁻¹ ≤ schattenEven m A := by
    unfold schattenEven
    rw [Nat.cast_mul, Nat.cast_ofNat]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (hf A i) _) ?_
      (by positivity)
    simp only [pow_mul, hsq]
    exact disorderedTracePower_unitary_diagonal_le _ U
      (Matrix.posSemidef_conjTranspose_mul_self A)
      (Unitary.coe_star_mul_self h.eigenvectorUnitary)
      (Unitary.coe_mul_star_self h.eigenvectorUnitary) m
  have hsum := sum_mul_pow_le_lp (show 1 < 2 * m by omega) (hf X) (hf Y)
  have hnonneg (A : Matrix n n ℂ) :
      0 ≤ (∑ i, f A i ^ (2 * m)) ^ ((2 * m : ℕ) : ℝ)⁻¹ :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hf A i) _) _
  refine le_trans ?_ (hsum.trans (mul_le_mul (hle X)
    (pow_le_pow_left₀ (hnonneg Y) (hle Y) _) (pow_nonneg (hnonneg Y) _)
    ((hnonneg X).trans (hle X))))
  rw [trace_dual_in_eigenbasis X Y h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (hY.eigenvalues_nonneg i) _), ← heig, ← pow_mul,
    ← inner_matrix_col_col]
  refine (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (pow_nonneg (hf Y i) _)).trans_eq ?_
  change f Y i * f X i * f Y i ^ (2 * (m - 1)) = _
  rw [mul_comm (f Y i), mul_assoc, ← pow_succ', show 2 * (m - 1) + 1 = 2 * m - 1 by omega]

end TFIMCKG
