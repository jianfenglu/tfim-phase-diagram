module
public import TFIMCKG.Unconditional.Gross.Interpolation
public import TFIMCKG.GaussianCutOperatorNorm
import all TFIMCKG.EntropyTransport

/-! Reduction of the scalar interpolation test to two Hilbert–Schmidt
estimates on an operator and its Gram matrix. -/

public section
namespace TFIMCKG.Gross
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

theorem trace_conjugate (U : ↥(unitary (Matrix n n ℂ))) (X : Matrix n n ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U X).trace = X.trace :=
  trace_unitary_conjugation U X

private theorem hs_conjugate (U : ↥(unitary (Matrix n n ℂ))) (X : Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n (Unitary.conjStarAlgAut ℂ _ U X)‖^2 =
    ‖gaussianVectorizeEquiv n X‖^2 := by
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have hm : (φ X)ᴴ * φ X = φ (Xᴴ * X) := by
    change star (φ X) * φ X = φ (star X * X)
    rw [map_mul, map_star]
  simp only [gaussianVectorize_norm_sq]
  apply Complex.ofReal_injective
  rw [← trace_conjTranspose_mul_eq_gaussianHSNormSq,
    ← trace_conjTranspose_mul_eq_gaussianHSNormSq, hm, trace_conjugate]

omit [DecidableEq n] in
private theorem diag_hs_bound (X : Matrix n n ℂ) :
    ∑ i, ‖X i i‖^2 ≤ ‖gaussianVectorizeEquiv n X‖^2 := by
  rw [gaussianVectorize_norm_sq]
  exact Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => ‖X i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

omit [DecidableEq n] in
private theorem diag_gram (X : Matrix n n ℂ) (i : n) :
    ‖X i i‖^2 ≤ ‖(Xᴴ * X) i i‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Finset.single_le_sum (f := fun j => ‖X j i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

omit [DecidableEq n] in
private theorem diag_fourth_bound (X : Matrix n n ℂ) :
    ∑ i, ‖X i i‖^4 ≤ ‖gaussianVectorizeEquiv n (Xᴴ * X)‖^2 := by
  apply le_trans _ (diag_hs_bound _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (diag_gram X i) 2

private theorem conj_sum (U : ↥(unitary (Matrix n n ℂ))) (B : κ → Matrix n n ℂ)
    (v : κ → ℂ) (i : n) :
    ∑ k, Unitary.conjStarAlgAut ℂ _ U (B k) i i * v k =
    Unitary.conjStarAlgAut ℂ _ U (∑ k, v k • B k) i i := by
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

private theorem conj_column {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (X : Matrix n n ℂ) :
    ∑ i, (hY.eigenvalues i : ℂ) *
      Unitary.conjStarAlgAut ℂ _ (star hY.eigenvectorUnitary) X i i =
      star (inner ℂ (gaussianVectorizeEquiv n X) (gaussianVectorizeEquiv n Y)) := by
  let φ := Unitary.conjStarAlgAut ℂ _ (star hY.eigenvectorUnitary)
  have hφ : φ Y = Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ)) :=
    hY.conjStarAlgAut_star_eigenvectorUnitary
  rw [gaussianVectorize_inner, gaussianHSPairing, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hY.eq,
    ← trace_conjugate (star hY.eigenvectorUnitary)]
  change _ = (φ (Y * X)).trace
  rw [map_mul, hφ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, φ]

theorem eigenvalue_mass {Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    (hn : ‖gaussianVectorizeEquiv n Y‖ = 1) : ∑ i, hY.eigenvalues i ^ 2 = 1 := by
  have h := hs_conjugate (star hY.eigenvectorUnitary) Y
  rw [hY.conjStarAlgAut_star_eigenvectorUnitary, hn, one_pow, gaussianVectorize_norm_sq] at h
  change gaussianHSNormSq (Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ))) = 1 at h
  simpa [gaussianHSNormSq, Matrix.diagonal_apply, apply_ite norm, ite_pow, Complex.norm_real] using h

/-- A weighted two-to-four estimate stated directly in terms of the matrix
synthesis map and ordinary, unnormalized Hilbert–Schmidt norms. -/
theorem matrix_entropy_of_fourth_moment {Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    (hn : ‖gaussianVectorizeEquiv n Y‖ = 1) {d : ℝ} (hd : 0 < d)
    (B : κ → Matrix n n ℂ) (u : κ → ℂ) (a : κ → ℝ)
    (hexp : ∑ k, u k • B k = Y)
    (hu : ∀ k, inner ℂ (gaussianVectorizeEquiv n (B k)) (gaussianVectorizeEquiv n Y) = u k)
    (hl : ∀ v : κ → ℂ, (∀ k, ‖v k‖ = ‖u k‖) →
      ‖gaussianVectorizeEquiv n (∑ k, v k • B k)‖^2 ≤ 1)
    (hh : ∀ v : κ → ℂ, (∀ k, ‖v k‖ = ‖u k‖ * Real.exp (-a k)) →
      let X := ∑ k, v k • B k
      ‖gaussianVectorizeEquiv n (Xᴴ * X)‖^2 ≤ d⁻¹) :
    (∑ i, hY.eigenvalues i ^ 2 * (Real.log (hY.eigenvalues i^2) + Real.log d)) ≤
      4 * ∑ k, ‖u k‖^2 * a k := by
  let U := star hY.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ _ U
  let T (i : n) (k : κ) := φ (B k) i i
  apply entropy_of_fourth_moment hd _ u a T (eigenvalue_mass hY hn)
  · intro i
    rw [show ∑ k, T i k * u k = _ from conj_sum U B u i, hexp]
    unfold U
    rw [hY.conjStarAlgAut_star_eigenvectorUnitary, Matrix.diagonal_apply_eq]
    rfl
  · intro k
    rw [← hu k]
    exact conj_column hY (B k)
  · intro v hv
    simp only [T, φ, conj_sum]
    apply (diag_hs_bound _).trans
    rw [hs_conjugate]
    exact hl v hv
  · intro v hv
    let X := ∑ k, v k • B k
    have hm : (φ X)ᴴ * φ X = φ (Xᴴ * X) := by
      change star (φ X) * φ X = φ (star X * X)
      rw [map_mul, map_star]
    simp only [T, φ, conj_sum]
    apply (diag_fourth_bound (φ X)).trans
    rw [hm, hs_conjugate]
    exact hh v hv

end TFIMCKG.Gross
