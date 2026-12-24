module

public import TFIMCKG.NewResults.Schatten.Power
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! The short root of a positive unit matrix in Appendix L.2.2.
The exponents are nonnegative even when the state is singular. -/

public section

namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder ContinuousFunctionalCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem schattenEven_root_pow {A : Matrix n n ℂ} (ha : A.PosSemidef)
    {m : ℕ} (hm : 0 < m) :
    (A ^ ((2 * (m : ℝ))⁻¹)) ^ m = CFC.sqrt A := by
  rw [← CFC.rpow_natCast _ m CFC.rpow_nonneg, CFC.rpow_rpow_of_exponent_nonneg
    _ _ _ (by positivity) (by positivity) (Matrix.nonneg_iff_posSemidef.mpr ha),
    CFC.sqrt_eq_rpow, show (2 * (m : ℝ))⁻¹ * (m : ℝ) = 1 / 2 by field_simp]

theorem schattenEven_unit_root {Y : Matrix n n ℂ} (hy : Y.PosSemidef)
    (hn : ‖gaussianVectorizeEquiv n Y‖ = 1) {m : ℕ} (hm : 0 < m) :
    let R := (Y ^ 2) ^ ((2 * (m : ℝ))⁻¹)
    R ^ m = Y ∧ schattenEven m R = 1 := by
  intro R
  have hy2 : (Y^2).PosSemidef := hy.pow 2
  have hp : R^m = Y := (schattenEven_root_pow hy2 hm).trans
    (CFC.sqrt_sq Y (Matrix.nonneg_iff_posSemidef.mpr hy))
  have hr : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian.eq
  refine ⟨hp, ?_⟩
  have ht : (Yᴴ * Y).trace.re = 1 := by
    rw [trace_conjTranspose_mul_eq_gaussianHSNormSq, Complex.ofReal_re,
      ← gaussianVectorize_norm_sq, hn, one_pow]
  rw [hy.isHermitian.eq] at ht
  rw [schattenEven, hr, (Commute.refl R).mul_pow, hp, ht, Real.one_rpow]

theorem short_root_distance {Y σ : Matrix n n ℂ} (hy : Y.PosSemidef)
    (hn : ‖gaussianVectorizeEquiv n Y‖ = 1) (hs : σ.PosSemidef)
    {m : ℕ} (hm : 0 < m) {E M : ℝ} (he : 0 ≤ E) (hM : 1 ≤ M) (a : ℂ)
    (ha : schattenEven m (a • σ ^ ((2 * (m : ℝ))⁻¹)) ≤ M)
    (hd : schattenEven m ((Y^2) ^ ((2 * (m : ℝ))⁻¹) - a • σ ^ ((2 * (m : ℝ))⁻¹)) ≤ E) :
    ‖gaussianVectorizeEquiv n Y - a^m • gaussianVectorizeEquiv n (CFC.sqrt σ)‖ ≤
      (m : ℝ) * (2 * M^m * E) := by
  let R := (Y ^ 2) ^ ((2 * (m : ℝ))⁻¹)
  let T := σ ^ ((2 * (m : ℝ))⁻¹)
  have hr : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian.eq
  have ht : Tᴴ = T := (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian.eq
  have hx : Commute Rᴴ R := by rw [hr]
  have hz : Commute (a • T) (a • T)ᴴ := by
    rw [Matrix.conjTranspose_smul, ht]
    exact ((Commute.refl T).smul_left _).smul_right _
  obtain ⟨hp, h1⟩ := schattenEven_unit_root hy hn hm
  have h := schattenEven_pow_difference hx hz hm he hM (h1.trans_le hM) ha hd
  rw [show R^m = Y from hp, smul_pow, show T^m = _ from schattenEven_root_pow hs hm,
    map_sub, map_smul] at h
  exact h

end TFIMCKG
