module

public import TFIMCKG.TraceMixing
public import TFIMCKG.EntropyFinite
public import Mathlib.Analysis.Matrix.Order
import TFIMCKG.GaussianCutOperatorNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The initial Hilbert–Schmidt estimate in Proposition 2.6(v), p. 13, L0524–L0526. -/

public section

namespace TFIMCKG

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
private theorem cutHSNorm_le_one_of_trace_one (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : cutHSNorm ρ ≤ 1 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose, trace_conjTranspose_mul_eq_gaussianHSNormSq] at htr
  rw [Matrix.star_eq_conjTranspose]
  calc
    _ ≤ cutHSNorm Bᴴ * cutHSNorm B := Matrix.frobenius_norm_mul _ _
    _ = 1 := by
      rw [cutHSNorm_conjTranspose, ← sq, cutHSNorm_sq]
      exact Complex.ofReal_injective (htr.trans Complex.ofReal_one.symm)

/-- Conjugating the spectral lower bound by the inverse square root controls
the squared operator norm of the inverse fourth root. -/
private theorem norm_inv_gibbsFourthRoot_sq_le (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    {m : ℝ} (hm : 0 < m) (hσ : m • (1 : Matrix n n ℂ) ≤ (gibbsDensity Q hQ).matrix) :
    ‖(gibbsFourthRoot Q hQ)⁻¹‖ ^ 2 ≤ Real.sqrt m⁻¹ := by
  let S := gibbsSqrt Q hQ
  have hS : S.PosDef := gibbsSqrt_posDef Q hQ
  have hdet := S.isUnit_iff_isUnit_det.mp hS.isUnit
  have hi : IsSelfAdjoint S⁻¹ := hS.inv.isHermitian.isSelfAdjoint
  change m • (1 : Matrix n n ℂ) ≤ gibbsState Q hQ at hσ
  rw [← gibbsSqrt_mul_self Q hQ] at hσ
  have hconj := hi.conjugate_le_conjugate hσ
  change S⁻¹ * (m • (1 : Matrix n n ℂ)) * S⁻¹ ≤ S⁻¹ * (S * S) * S⁻¹ at hconj
  rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, ← mul_assoc S⁻¹ S S,
    Matrix.nonsing_inv_mul S hdet, one_mul, Matrix.mul_nonsing_inv S hdet] at hconj
  have hpos : 0 ≤ m • (S⁻¹ * S⁻¹) := smul_nonneg hm.le hi.mul_self_nonneg
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hpos).mpr hconj
  rw [norm_smul, Real.norm_of_nonneg hm.le, hi.norm_mul_self] at hn
  have hs : ‖S⁻¹‖ ≤ Real.sqrt m⁻¹ := by
    apply Real.le_sqrt_of_sq_le
    rw [← one_div m, le_div_iff₀' hm]
    exact hn
  rw [← (gibbsFourthRoot_posDef Q hQ).inv.isHermitian.isSelfAdjoint.norm_mul_self,
    ← Matrix.mul_inv_rev, gibbsFourthRoot_mul_self]
  exact hs

private theorem norm_gaussianStateWeightEquiv_sub_gibbs_le (Q : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (ρ : Matrix n n ℂ) (htr : ρ.trace = 1) :
    ‖gaussianStateWeightEquiv Q hQ (ρ - (gibbsDensity Q hQ).matrix)‖ ≤
      ‖gaussianStateWeightEquiv Q hQ ρ‖ := by
  let σ := (gibbsDensity Q hQ).matrix
  let W := gaussianStateWeightEquiv Q hQ
  have hG : W σ = gaussianVectorizeEquiv n (gibbsSqrt Q hQ) := by
    have hσ : kmsSandwichEquiv Q hQ (gibbsSqrt Q hQ) = σ := by
      change _ = gibbsState Q hQ
      rw [kmsSandwichEquiv_apply, kmsSandwich, ← gibbsSqrt_mul_self Q hQ,
        ← gibbsFourthRoot_mul_self Q hQ]
      simp only [mul_assoc]
    change gaussianVectorizeEquiv n ((kmsSandwichEquiv Q hQ).symm σ) = _
    rw [← hσ, LinearEquiv.symm_apply_apply]
  have horth : inner ℂ (W σ) (W (ρ - σ)) = 0 := by
    rw [hG, inner_gibbs_gaussianStateWeightEquiv, Matrix.trace_sub, htr,
      (gibbsDensity Q hQ).trace_one, sub_self]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← map_add, add_comm σ, sub_add_cancel] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖W (ρ - σ)‖ ^ 2 ≤ ‖W ρ‖ ^ 2
  rw [sq, sq, h]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

/-- Centered initial state bound for Proposition 2.6(v). The lower bound `m`
concerns the Gibbs state only. The input state may have a kernel. -/
theorem norm_gaussianStateWeightEquiv_sub_gibbs_le_sqrt_inv (Q : Matrix n n ℂ)
    (hQ : Q.IsHermitian) {m : ℝ} (hm : 0 < m)
    (hσ : m • (1 : Matrix n n ℂ) ≤ (gibbsDensity Q hQ).matrix)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ‖gaussianStateWeightEquiv Q hQ (ρ - (gibbsDensity Q hQ).matrix)‖ ≤ Real.sqrt m⁻¹ := by
  let R := (gibbsFourthRoot Q hQ)⁻¹
  have hW : gaussianStateWeightEquiv Q hQ ρ = gaussianVectorizeEquiv n (R * (ρ * R)) := by
    let u := (gibbsFourthRoot_posDef Q hQ).isUnit.unit
    change gaussianVectorizeEquiv n ((↑u⁻¹ : Matrix n n ℂ) * (ρ * (↑u⁻¹ : Matrix n n ℂ))) = _
    rw [Matrix.coe_units_inv, IsUnit.unit_spec]
  have hHS : ‖gaussianVectorizeEquiv n (R * (ρ * R))‖ = cutHSNorm (R * (ρ * R)) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (cutHSNorm_nonneg _)).mp
    rw [gaussianVectorize_norm_sq, cutHSNorm_sq]
  refine (norm_gaussianStateWeightEquiv_sub_gibbs_le Q hQ ρ htr).trans ?_
  rw [hW, hHS]
  calc
    _ ≤ ‖R‖ * cutHSNorm (ρ * R) := cutHSNorm_mul_left _ _
    _ ≤ ‖R‖ * (‖R‖ * cutHSNorm ρ) :=
      mul_le_mul_of_nonneg_left (cutHSNorm_mul_right _ _) (norm_nonneg _)
    _ = ‖R‖ ^ 2 * cutHSNorm ρ := by rw [← mul_assoc, sq]
    _ ≤ ‖R‖ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (cutHSNorm_le_one_of_trace_one ρ hρ htr)
    _ ≤ Real.sqrt m⁻¹ := norm_inv_gibbsFourthRoot_sq_le Q hQ hm hσ

end TFIMCKG
