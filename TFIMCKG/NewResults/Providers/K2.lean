module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
public import Mathlib.Analysis.Matrix.Order
import TFIMCKG.NewResults.Entropy.Spectral
import TFIMCKG.NewResults.Center.SqrtOverlap

/-! Proposition 2.6(vi) for the two-dimensional TFIM, with the approved
unit parent-form comparison D1. No spectral floor is fixed in advance. -/

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace TFIMCKG

theorem tfim_mlsi_of_kms_gap_proof (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L)
    (m : ℝ) (hm : 0 < m)
    (hfloor : m • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) ≤
      (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix)
    (ρ : FaithfulDensityMatrix (SpinConfig (Site L))) :
    tfimGaussianKMSGap L b K g / (2 * (2 + Real.log m⁻¹)) *
      umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ :=
    by
  let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
  let a := (CFC.sqrt σ.matrix * CFC.sqrt ρ.matrix).trace.re
  have hm1 : m ≤ 1 :=
    (σ.le_eigenvalue_of_floor hfloor (Classical.arbitrary _)).trans (σ.eigenvalue_le_one _)
  have hB := Real.log_nonneg ((one_le_inv₀ hm).mpr hm1)
  have hpos : 0 < 2 + Real.log m⁻¹ := by positivity
  have ha : 0 ≤ a ∧ a ≤ 1 := σ.sqrt_overlap_mem_Icc ρ
  have hD : umegakiEntropy ρ σ ≤ 2 * (2 + Real.log m⁻¹) * (1 - a^2) := by
    apply (umegakiEntropy_le_sqrt_overlap ρ σ hm hfloor).trans
    rw [mul_assoc, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (show a ^ 2 ≤ a by nlinarith [ha.1, ha.2]) 1)
      (by norm_num)) hpos.le
  have hgap := (tfimGaussianKMSGap_characterization L b K g hL).1
  calc
    _ ≤ tfimGaussianKMSGap L b K g / (2 * (2 + Real.log m⁻¹)) *
          (2 * (2 + Real.log m⁻¹) * (1 - a^2)) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = tfimGaussianKMSGap L b K g * (1 - a^2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := tfimGaussianKMSGap_mul_one_sub_sqrt_overlap_sq_le_production L b K g hL ρ

end TFIMCKG
