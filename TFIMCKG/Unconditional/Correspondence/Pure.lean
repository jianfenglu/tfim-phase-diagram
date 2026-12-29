module

public import TFIMCKG.GaussianExactGap
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# A pure initial state witnessing the slow mode

For the Hermitian observable at the KMS gap, choose an eigenvector at one
of the spectral endpoints of maximal absolute value. The same rank-one
orthogonal projection witnesses the half trace bound at every time.
-/

public section
namespace TFIMCKG
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem rank_one_of_outer_trace (w : n → ℂ)
    (ht : (Matrix.vecMulVec w (star w)).trace = 1) :
    (Matrix.vecMulVec w (star w)).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le _ _) (Nat.one_le_iff_ne_zero.mpr ?_)
  intro hz
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    ← Matrix.toLin'_apply', map_eq_zero_iff _ Matrix.toLin'.injective] at hz
  rw [hz, Matrix.trace_zero] at ht
  exact zero_ne_one ht

private theorem extremal_eigenprojector [Nonempty n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) :
    ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧
      let P := Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))
      P.PosSemidef ∧ P.trace = 1 ∧ P * P = P ∧ P.rank = 1 ∧
        ‖(A * P).trace‖ = ‖A‖ := by
  have hs := CStarAlgebra.norm_or_neg_norm_mem_spectrum A hA.isSelfAdjoint
  rw [hA.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i, hi⟩ : ∃ i, |hA.eigenvalues i| = ‖A‖ := by
    rcases hs with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, by rw [hi, abs_norm]⟩
    · exact ⟨i, by rw [hi, abs_neg, abs_norm]⟩
  let v := hA.eigenvectorBasis i
  let w := WithLp.ofLp v
  have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.norm_eq_one i
  have hw : w ⬝ᵥ star w = 1 := by
    change inner ℂ v v = 1
    rw [inner_self_eq_norm_sq_to_K, hv]
    norm_num
  have ht : (Matrix.vecMulVec w (star w)).trace = 1 := (Matrix.trace_vecMulVec _ _).trans hw
  refine ⟨v, hv, Matrix.posSemidef_vecMulVec_self_star _, ht, ?_,
    rank_one_of_outer_trace w ht, ?_⟩
  · rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm (star _), hw, one_smul]
  · have he : A *ᵥ w = (hA.eigenvalues i : ℂ) • w := by
      have hi' : A *ᵥ w = hA.eigenvalues i • w := hA.mulVec_eigenvectorBasis i
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hi'
      exact hi'
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, he, smul_dotProduct, hw,
      smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, hi]

/-- Proposition 2.7(ii) for the square Gaussian CKG sampler. One pure state,
with its unit vector, trace, positivity, projection equation and rank exposed,
works simultaneously for all nonnegative times at the exact KMS gap. -/
theorem tfim_pure_slow_mode (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    ∃ v : EuclideanSpace ℂ (SpinConfig (Site L)), ‖v‖ = 1 ∧
      let P := Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))
      P.PosSemidef ∧ P.trace = 1 ∧ P * P = P ∧ P.rank = 1 ∧ ∀ t : ℝ, 0 ≤ t →
        Real.exp (-(tfimGaussianKMSGap L b K g * t)) / 2 ≤
          matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
            (pauliProposals L) t P - gibbsState _ (hamiltonian_isHermitian L b K g)) / 2 := by
  let hQ := hamiltonian_isHermitian L b K g
  let p := pauliProposals L
  let δ := tfimGaussianKMSGap L b K g
  have hp := pauliProposals_isHermitian L
  obtain ⟨hδ, he, _⟩ := tfimGaussianKMSGap_characterization L b K g hL
  obtain ⟨A, hHerm, hne, hA⟩ :=
    exists_hermitian_observable_of_vector_eigenvalue hQ p hp (-δ) he
  have hc : (A * gibbsState _ hQ).trace = 0 := by
    have h := trace_mul_gaussianGenerator hQ p A (gibbsState _ hQ)
    rw [gaussianGenerator_gibbsState_eq_zero hQ p hp, mul_zero, Matrix.trace_zero,
      hA, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hδ.ne'))
  obtain ⟨v, hv, hpos, ht, hid, hr, htest⟩ := extremal_eigenprojector A hHerm
  refine ⟨v, hv, hpos, ht, hid, hr, fun t _ => ?_⟩
  let P := Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))
  have h := norm_trace_mul_le_opNorm_mul_traceNorm A
    (gaussianStateEvolution hQ p t P - gibbsState _ hQ)
  rw [mul_sub, Matrix.trace_sub, hc, sub_zero,
    trace_gaussianStateEvolution_of_observable_eigenvector hQ p A P (-δ) t hA,
    norm_mul, htest, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_neg, mul_comm t δ, mul_comm ‖A‖] at h
  exact div_le_div_of_nonneg_right (le_of_mul_le_mul_right h (norm_pos_iff.mpr hne)) (by norm_num)

end TFIMCKG
