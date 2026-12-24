module

public import TFIMCKG.TraceMixing
import TFIMCKG.CriticalGaussianJumpLocalCutEstimate

/-! Trace duality for the Gibbs quarter-root sandwich in Proposition 2.6(v),
p. 13, L0528 of the December manuscript. -/

public section

namespace TFIMCKG

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The squared KMS norm pairs left and right multiplication on the unit
Gibbs vector, so Cauchy–Schwarz bounds it by the squared operator norm. -/
private theorem norm_vectorize_kmsSandwich_le (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n (kmsSandwich Q hQ A)‖ ≤ ‖A‖ := by
  let S := gibbsSqrt Q hQ
  have hS : Sᴴ = S := (gibbsSqrt_posDef Q hQ).isHermitian.eq
  have hunit : cutHSNorm S = 1 := by
    apply (sq_eq_sq₀ (cutHSNorm_nonneg _) zero_le_one).mp
    rw [← criticalGaussianVectorize_norm_eq_cutHS, norm_sq_eq_re_inner (𝕜 := ℂ),
      gaussianVectorize_inner, gaussianHSPairing, hS, gibbsSqrt_mul_self Q hQ,
      gibbsState_trace, RCLike.one_re, one_pow]
  have hpair : kmsPairing Q hQ A A =
      inner ℂ (gaussianVectorizeEquiv n (S * A)) (gaussianVectorizeEquiv n (A * S)) := by
    rw [gaussianVectorize_inner, gaussianHSPairing, Matrix.conjTranspose_mul, hS,
      ← mul_assoc]
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), gaussianVectorize_inner, gaussianHSPairing,
    ← kmsPairing_eq_trace_sandwich, hpair, pow_two]
  refine (re_inner_le_norm _ _).trans ?_
  rw [criticalGaussianVectorize_norm_eq_cutHS, criticalGaussianVectorize_norm_eq_cutHS]
  have h := mul_le_mul (cutHSNorm_mul_right S A) (cutHSNorm_mul_left A S)
    (cutHSNorm_nonneg _) (mul_nonneg (norm_nonneg _) (cutHSNorm_nonneg _))
  rwa [hunit, mul_one] at h

/-- Inverse Gibbs weighting bounds the trace norm of every matrix by its
weighted Hilbert–Schmidt norm, with no positivity or trace constraint. -/
theorem matrixTraceNorm_le_norm_gaussianStateWeightEquiv
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (B : Matrix n n ℂ) :
    matrixTraceNorm B ≤ ‖gaussianStateWeightEquiv Q hQ B‖ := by
  let W := kmsSandwichEquiv Q hQ
  obtain ⟨Y, rfl⟩ := W.surjective B
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro A
  change ‖(A * W Y).trace‖ ≤ ‖gaussianVectorizeEquiv n (W.symm (W Y))‖ * ‖A‖
  have htr : (A * W Y).trace =
      inner ℂ (gaussianVectorizeEquiv n (kmsSandwich Q hQ Aᴴ)) (gaussianVectorizeEquiv n Y) := by
    simp only [gaussianVectorize_inner, gaussianHSPairing, W, kmsSandwichEquiv_apply,
      kmsSandwich, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (gibbsFourthRoot_posDef Q hQ).isHermitian.eq]
    rw [← mul_assoc A, Matrix.trace_mul_cycle]
    simp only [mul_assoc]
  rw [htr, LinearEquiv.symm_apply_apply, mul_comm]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_vectorize_kmsSandwich_le Q hQ Aᴴ).trans_eq (Matrix.l2_opNorm_conjTranspose A)

end TFIMCKG
