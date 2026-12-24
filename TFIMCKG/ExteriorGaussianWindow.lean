module
public import TFIMCKG.GaussianCutHS
public import Mathlib.MeasureTheory.Function.L2Space

/-! Literal Cauchy–Schwarz price of truncating the Gaussian z-clock.
It is quadratic in the window width, and applies to the exact shifted
transition weight, not a replaced exponential weight. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped ENNReal

theorem exterior_gaussianWeight_window {W z : ℝ} (hW : 0≤W) (hz : z∈Icc (-W) W) :
    1≤Real.exp ((W+1)^2/2)*gaussianWeight z := by
  have h : |z+1|≤W+1 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hp
  rw [gaussianWeight,←Real.exp_add]
  calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hp])

theorem exterior_gaussian_interval_holder (h : ℝ→ℝ) {W : ℝ} (hW : 0≤W)
    (hh : MemLp h 2 (volume.restrict (Icc (-W) W)))
    (hn : ∀ z,0≤h z) :
    (∫ z in Icc (-W) W, h z)≤
      Real.sqrt (2*W) * Real.exp ((W+1)^2/4) *
        Real.sqrt (∫ z in Icc (-W) W, h z^2 * gaussianWeight z) := by
  let μ : Measure ℝ := volume.restrict (Icc (-W) W)
  let C := Real.exp ((W+1)^2/2)
  have hsq := (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
  have hwt : Integrable (fun z=>h z^2*gaussianWeight z) μ := by
    apply hsq.mul_bdd (g:=gaussianWeight) (c:=1)
    · exact (by unfold gaussianWeight;fun_prop : Continuous gaussianWeight).aestronglyMeasurable
    · filter_upwards [] with z
      rw [Real.norm_of_nonneg (gaussianWeight_pos z).le,gaussianWeight]
      calc
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by have h:=sq_nonneg (z+1);linarith)
        _ = _ := Real.exp_zero
  have hweight : ∫ z, h z^2 ∂μ ≤ C*(∫ z, h z^2*gaussianWeight z ∂μ) := by
    rw [←integral_const_mul]
    refine integral_mono_ae hsq (hwt.const_mul _) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with z hz
    calc
      _≤h z^2*(C*gaussianWeight z) :=
        le_mul_of_one_le_right (sq_nonneg _) (exterior_gaussianWeight_window hW hz)
      _=_ := by ring
  have h0 : ∫ z, (1:ℝ) ∂μ = 2*W := by
    rw [integral_const,smul_eq_mul,mul_one, measureReal_def]
    dsimp only [μ]
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0≤W-(-W))]
    ring
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ : ℝ=>1) (g:=h) (ae_of_all μ (fun _=>zero_le_one)) (ae_of_all μ hn)
    (memLp_const 1) (by simpa using hh)
  simp only [one_mul,Real.rpow_two,one_pow] at hH
  rw [h0,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hH
  apply hH.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (calc
    _≤Real.sqrt (C*(∫ z, h z^2*gaussianWeight z ∂μ)) := Real.sqrt_le_sqrt hweight
    _=_ := by
      have hC : Real.sqrt C=Real.exp ((W+1)^2/4) := by
        change Real.sqrt (Real.exp ((W+1)^2/2))= _
        rw [Real.sqrt_eq_rpow,←Real.exp_mul]
        congr 1
        ring
      rw [Real.sqrt_mul (Real.exp_nonneg _),hC]) (Real.sqrt_nonneg _)

section
open scoped Matrix Matrix.Norms.Frobenius
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exterior_gaussian_integrated_gradient {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S Y : Matrix n n ℂ) (v : ℝ) {W : ℝ} (hW : 0≤W) :
    cutHSNorm (∫ z in Icc (-W) W, gaussianParentGradient Q S v z Y) ≤
      Real.sqrt (2*W) * Real.exp ((W+1)^2/4) *
        Real.sqrt (∫ z, gaussianParentGradientDensity Q S Y v z) := by
  let F (z : ℝ) := gaussianParentGradient Q S v z Y
  have hJ := continuous_gaussianJump_frequency hQ S
  have hR : Continuous (gaussianRightEndpoint Q S) := by
    unfold gaussianRightEndpoint
    fun_prop
  have hF : Continuous F := by
    unfold F gaussianParentGradient heisenbergTime
    fun_prop
  let μ : Measure ℝ := volume.restrict (Icc (-W) W)
  let g (z : ℝ) := ‖F z‖
  have hg : Continuous g := hF.norm
  have hsq : Integrable (fun z=>g z^2) μ := (hg.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hlp := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hsq
  have hh := exterior_gaussian_interval_holder g hW hlp (fun _=>norm_nonneg _)
  have hmon : (∫ z in Icc (-W) W,g z^2*gaussianWeight z)≤∫ z,gaussianParentGradientDensity Q S Y v z := by
    have he (z : ℝ) : g z^2*gaussianWeight z=gaussianParentGradientDensity Q S Y v z := by
      change cutHSNorm (F z)^2*gaussianWeight z=_
      rw [cutHSNorm_sq, gaussianParentGradientDensity, mul_comm]
    simp only [he]
    exact setIntegral_le_integral (integrable_gaussianParentGradientDensity hQ S Y v)
      (ae_of_all volume fun z=>mul_nonneg (gaussianWeight_pos z).le (gaussianHSNormSq_nonneg _))
  exact ((norm_integral_le_integral_norm F).trans hh).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmon) (by positivity))

end
end TFIMCKG
