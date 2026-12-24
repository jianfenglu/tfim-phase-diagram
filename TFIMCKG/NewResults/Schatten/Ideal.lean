module

public import TFIMCKG.NewResults.Schatten.Even
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The ideal inequalities for unnormalized even Schatten norms.
The trace of a positive integer power is monotone under matrix order,
even though the matrix power itself need not be operator monotone. -/

public section

namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem trace_positive_pow_mono {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hab : A ≤ B) (m : ℕ) : (A^m).trace.re ≤ (B^m).trace.re := by
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hV : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have he : Uᴴ * A * U = Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    have h := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have hB := Matrix.nonneg_iff_posSemidef.mp
    ((Matrix.nonneg_iff_posSemidef.mpr hA).trans hab)
  have hs := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hab)).conjTranspose_mul_mul_same U
  rw [mul_sub, sub_mul, he] at hs
  rw [disorderedTracePower_spectrum _ hA.isHermitian]
  refine le_trans ?_ (disorderedTracePower_unitary_diagonal_le B U hB hU hV m)
  refine Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (hA.eigenvalues_nonneg i) ?_ m
  have h := Complex.nonneg_iff.mp (hs.diag_nonneg (i := i))
  simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re,
    sub_nonneg] using h.1

private theorem schattenEven_ideal_moment (A B : Matrix n n ℂ) (m : ℕ) :
    (((A*B)ᴴ * (A*B))^m).trace.re ≤ (‖A‖^2)^m * ((Bᴴ * B)^m).trace.re := by
  have he : Aᴴ * A ≤ ‖A‖^2 • (1 : Matrix n n ℂ) := by
    rw [← Matrix.star_eq_conjTranspose, ← Algebra.algebraMap_eq_smul_one]
    exact CStarAlgebra.star_mul_le_algebraMap_norm_sq A
  have hc := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr he)).conjTranspose_mul_mul_same B
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    ← mul_assoc Bᴴ Aᴴ A, mul_assoc (Bᴴ * Aᴴ) A B, ← Matrix.conjTranspose_mul] at hc
  have ht := trace_positive_pow_mono (Matrix.posSemidef_conjTranspose_mul_self (A * B))
    (sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hc)) m
  rw [smul_pow, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ht
  exact ht

theorem schattenEven_mul_left_le {m : ℕ} (hm : 0 < m) (A B : Matrix n n ℂ) :
    schattenEven m (A*B) ≤ ‖A‖ * schattenEven m B := by
  have ha : 0 ≤ ‖A‖ := norm_nonneg _
  have hb : 0 ≤ schattenEven m B :=
    Real.rpow_nonneg (schattenEven_moment_nonneg _ _) _
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos (by decide : 0 < 2) hm).ne' (by positivity)
  rw [mul_pow, schattenEven_pow hm, schattenEven_pow hm, pow_mul]
  exact schattenEven_ideal_moment A B m

theorem schattenEven_conjTranspose (m : ℕ) (A : Matrix n n ℂ) :
    schattenEven m Aᴴ = schattenEven m A := by
  rw [schattenEven, Matrix.conjTranspose_conjTranspose, schattenEven_moment_flip]
  rfl

theorem schattenEven_mul_right_le {m : ℕ} (hm : 0 < m) (A B : Matrix n n ℂ) :
    schattenEven m (A*B) ≤ schattenEven m A * ‖B‖ := by
  have h := schattenEven_mul_left_le hm Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul, schattenEven_conjTranspose, schattenEven_conjTranspose,
    Matrix.l2_opNorm_conjTranspose, mul_comm] at h
  exact h

end TFIMCKG
