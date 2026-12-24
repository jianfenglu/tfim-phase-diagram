module
public import TFIMCKG.PhysicalSweepRayleigh
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! # Exact filtered sweep loss from a scalar polynomial rejection estimate
A filter P need not be a projection. On the low band its sup norm suffices;
the high-band loss is at most κ directly. This is a finite-dimensional
functional-calculus replacement for the additional power amplification in
the manuscript, with no change of physical parent or Gibbs centering.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace CStarAlgebra ComplexOrder
open Polynomial
variable {L : ℕ}

theorem physical_polynomial_filter_loss (T : TFIMCellOp L) (hT : ‖T‖≤1)
    (P : ℝ[X]) {κ ε : ℝ} (hκ : 0≤κ) (hε : 0≤ε)
    (hsmall : ∀ t∈Set.Icc (0:ℝ) (1-κ), |P.eval t|≤ε) (Y : TFIMCellHilbert L) :
    let V := (aeval (star T*T) P) Y
    ‖V‖^2 - ‖T V‖^2 ≤ κ*‖V‖^2 + ε^2*‖Y‖^2 := by
  let M := star T*T
  have hM : 0≤M := star_mul_self_nonneg T
  have hMn : ‖M‖≤1 := by
    calc
      ‖star T*T‖ ≤ ‖star T‖*‖T‖ := norm_mul_le ..
      _ ≤ 1 := by rw [norm_star T]; simpa using mul_self_le_mul_self (norm_nonneg T) hT
  let W := aeval M P
  let V := W Y
  have hs : IsSelfAdjoint W := by
    rw [show W=aeval M P from rfl,←cfc_polynomial P M hM.isSelfAdjoint]
    exact cfc_predicate P.eval M
  let D : ℝ[X] := C κ * P*P + C (ε^2) - P*(1-X)*P
  have hD : 0 ≤ aeval M D := by
    rw [←cfc_polynomial D M hM.isSelfAdjoint]; apply cfc_nonneg
    intro t ht
    have ht₀ : 0≤t := spectrum_nonneg_of_nonneg hM ht
    have ht₁ : t≤1 := ((Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)).trans hMn
    simp only [D,eval_sub,eval_add,eval_mul,eval_C,eval_one,eval_X]
    by_cases h : t≤1-κ
    · have hh := hsmall t ⟨ht₀,h⟩
      have hsq := sq_le_sq₀ (abs_nonneg _) hε |>.mpr hh
      rw [sq_abs] at hsq
      nlinarith [mul_nonneg ht₀ (sq_nonneg (P.eval t)),mul_nonneg hκ (sq_nonneg (P.eval t))]
    · nlinarith [mul_nonneg (by linarith : 0≤κ-(1-t)) (sq_nonneg (P.eval t)),sq_nonneg ε]
  have hform := (ContinuousLinearMap.nonneg_iff_isPositive.mp hD).re_inner_nonneg_right Y
  have hstar : (inner ℂ V (M V)).re = ‖T V‖^2 := by
    change (inner ℂ V (T.adjoint (T V))).re = _
    rw [T.adjoint_inner_right,norm_sq_eq_re_inner (𝕜:=ℂ)]; rfl
  have hsq : (inner ℂ Y (W V)).re=‖V‖^2 := by
    have h' := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs Y V
    rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
    exact congrArg Complex.re h'.symm
  have hmix : (inner ℂ Y (W (V-M V))).re = ‖V‖^2-‖T V‖^2 := by
    have h' := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs Y (V-M V)
    calc
      _ = (inner ℂ V (V-M V)).re := congrArg Complex.re h'.symm
      _ = _ := by rw [inner_sub_right,Complex.sub_re,hstar,norm_sq_eq_re_inner (𝕜:=ℂ) V]; rfl
  have hact : (aeval M D) Y = (κ:ℂ) • (W V)+(ε^2:ℂ) • Y-W (V-M V) := by
    dsimp only [D]
    simp only [map_sub,map_add,map_mul,aeval_C,aeval_X,map_one,mul_apply_eq_comp,add_apply,sub_apply]
    have alg (c : ℝ) (v : TFIMCellHilbert L) : (algebraMap ℝ (TFIMCellOp L) c) v=(c:ℂ) • v := by
      rw [Algebra.algebraMap_eq_smul_one]
      change c • v = (c:ℂ) • v
      exact RCLike.real_smul_eq_coe_smul (K:=ℂ) c v
    rw [alg,alg,Complex.ofReal_pow]; rfl
  change 0 ≤ (inner ℂ Y ((aeval M D) Y)).re at hform
  rw [hact,inner_sub_right,inner_add_right,Complex.sub_re,Complex.add_re,hmix,inner_smul_right,inner_smul_right,
    Complex.re_ofReal_mul,hsq,←Complex.ofReal_pow,Complex.re_ofReal_mul,show (inner ℂ Y Y).re=‖Y‖^2 from (norm_sq_eq_re_inner (𝕜:=ℂ) Y).symm] at hform
  change ‖V‖^2-‖T V‖^2 ≤ _
  linarith
end TFIMCKG
