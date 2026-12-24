module

public import TFIMCKG.EntropyKlein
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TFIMCKG.NewResults.Entropy.Scalar

/-! The spectral-overlap calculation of Proposition 2.6(vi), p. 13, L0530–0535.
The eigenvectors of the two density matrices can be different. -/

public section

namespace TFIMCKG

open scoped Matrix MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem FaithfulDensityMatrix.eigenvalue_le_one (ρ : FaithfulDensityMatrix n) (i : n) :
    ρ.posDef.isHermitian.eigenvalues i ≤ 1 := by
  have hsum : (∑ j, ρ.posDef.isHermitian.eigenvalues j) = 1 := by
    have h := congrArg Complex.re ρ.posDef.isHermitian.trace_eq_sum_eigenvalues
    simpa [ρ.trace_one, Complex.re_sum] using h.symm
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ => (ρ.posDef.eigenvalues_pos j).le) (Finset.mem_univ i)

theorem FaithfulDensityMatrix.le_eigenvalue_of_floor (σ : FaithfulDensityMatrix n)
    {m : ℝ} (hf : m • (1 : Matrix n n ℂ) ≤ σ.matrix) (j : n) :
    m ≤ σ.posDef.isHermitian.eigenvalues j := by
  rw [← Algebra.algebraMap_eq_smul_one] at hf
  apply (algebraMap_le_iff_le_spectrum σ.posDef.isHermitian.isSelfAdjoint).mp hf
  rw [σ.posDef.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact ⟨j, rfl⟩

private theorem sqrt_cfc (ρ : FaithfulDensityMatrix n) :
    CFC.sqrt ρ.matrix = cfc Real.sqrt ρ.matrix := by
  rw [CFC.sqrt_eq_real_sqrt _ ρ.posDef.posSemidef.nonneg,
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]

/-- Exact squared distance of two square roots in independent spectral bases. -/
theorem sqrt_overlap_distance (ρ σ : FaithfulDensityMatrix n) :
    ∑ i, ∑ j, (Real.sqrt (ρ.posDef.isHermitian.eigenvalues i) -
      Real.sqrt (σ.posDef.isHermitian.eigenvalues j)) ^ 2 *
        eigenbasisOverlap ρ.posDef.isHermitian σ.posDef.isHermitian i j =
      2 * (1 - (CFC.sqrt σ.matrix * CFC.sqrt ρ.matrix).trace.re) := by
  let p := ρ.posDef.isHermitian
  let q := σ.posDef.isHermitian
  have h₁ := trace_cfc_mul_eq_sum_overlap p q (fun t => t) (1 : ℝ → ℝ)
  have h₂ := trace_cfc_mul_eq_sum_overlap p q (1 : ℝ → ℝ) (fun t => t)
  rw [cfc_id' ℝ ρ.matrix p.isSelfAdjoint,
    cfc_one (R := ℝ) (a := σ.matrix) (ha := q.isSelfAdjoint),
    mul_one, ρ.trace_one, Complex.one_re] at h₁
  rw [cfc_one (R := ℝ) (a := ρ.matrix) (ha := p.isSelfAdjoint),
    cfc_id' ℝ σ.matrix q.isSelfAdjoint, one_mul, σ.trace_one, Complex.one_re] at h₂
  simp only [Pi.one_apply, one_mul, mul_one] at h₁ h₂
  rw [Matrix.trace_mul_comm, sqrt_cfc, sqrt_cfc,
    trace_cfc_mul_eq_sum_overlap p q Real.sqrt Real.sqrt]
  have hadd := congrArg₂ (· + ·) h₁ h₂
  norm_num only [one_add_one_eq_two] at hadd
  conv_rhs => rw [mul_sub, mul_one]; lhs; rw [hadd]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [sub_sq, Real.sq_sqrt (ρ.posDef.eigenvalues_pos i).le,
    Real.sq_sqrt (σ.posDef.eigenvalues_pos j).le]
  ring

/-- A reference spectral floor controls the entropy cost at the square-root overlap. -/
theorem umegakiEntropy_le_sqrt_overlap [Nonempty n] (ρ σ : FaithfulDensityMatrix n)
    {m : ℝ} (hm : 0 < m) (hf : m • (1 : Matrix n n ℂ) ≤ σ.matrix) :
    umegakiEntropy ρ σ ≤ (2 + Real.log m⁻¹) *
      (2 * (1 - (CFC.sqrt σ.matrix * CFC.sqrt ρ.matrix).trace.re)) := by
  obtain ⟨k⟩ := ‹Nonempty n›
  have hm1 := (σ.le_eigenvalue_of_floor hf k).trans (σ.eigenvalue_le_one k)
  rw [umegakiEntropy_eq_sum_klein, ← sqrt_overlap_distance]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (scalar_relative_entropy_le_mul_sqrt_sub_sq (ρ.posDef.eigenvalues_pos i)
      (ρ.eigenvalue_le_one i) hm (σ.le_eigenvalue_of_floor hf j) hm1) (sq_nonneg _)

end TFIMCKG
