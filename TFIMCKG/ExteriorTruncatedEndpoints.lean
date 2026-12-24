module
public import TFIMCKG.ExteriorTruncatedWord

/-! Explicit spectral bounds for both actual truncated endpoints,
including the shifted Gaussian right endpoint. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exterior_window_constant (h : ℝ) {W : ℝ} (hW : 0≤W) :
    (∫ z in Icc (-W) W,h)=2*W*h := by
  rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤W-(-W))]
  ring

theorem exteriorTruncated_right_exact {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (W : ℝ) :
    exteriorImaginaryHalf Q (exteriorTruncatedProposal Q S W)=
      (2*Real.pi*gaussianNormalization)⁻¹ • exteriorSpectralWindowIntegral (gaussianRightEndpoint Q S) W := by
  let T := (LinearMap.mulLeftRight ℝ
    (NormedSpace.exp ((1/2:ℂ) • Q),NormedSpace.exp ((-1/2:ℂ) • Q))).toContinuousLinearMap
  have hJ : IntegrableOn (gaussianJump Q S) (Icc (-W) W) :=
    (continuous_gaussianJump_frequency hQ S).continuousOn.integrableOn_compact isCompact_Icc
  unfold exteriorTruncatedProposal exteriorSpectralWindowIntegral
  change T (_ • (∫ z in Icc (-W) W,gaussianJump Q S z))=_
  rw [map_smul,←T.integral_comp_comm hJ]
  rfl

theorem exteriorTruncated_endpoints_bound {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) {W : ℝ} (hW : 0≤W) :
    let B := (‖(gaussianNormalization:ℂ)‖*‖S‖)*(∫ t : ℝ,Real.exp (-t^2))
    let c := |(2*Real.pi*gaussianNormalization)⁻¹| *(2*W)*B*Real.exp (W/2+1/4)
    ‖exteriorTruncatedProposal Q S W‖≤c ∧
      ‖exteriorImaginaryHalf Q (exteriorTruncatedProposal Q S W)‖≤c := by
  intro B c
  let μ : Measure ℝ := volume.restrict (Icc (-W) W)
  have hB : 0≤B := mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (integral_nonneg fun _=>Real.exp_nonneg _)
  have hL : ‖exteriorSpectralWindowIntegral (gaussianJump Q S) W‖≤2*W*B := by
    change ‖∫ z,gaussianJump Q S z ∂μ‖≤_
    rw [←exterior_window_constant B hW]
    apply norm_integral_le_of_norm_le (integrable_const _)
    exact ae_of_all _ fun z=>exterior_gaussianJump_norm_spectral hQ S z
  have hR : ‖exteriorSpectralWindowIntegral (gaussianRightEndpoint Q S) W‖≤2*W*(B*Real.exp (W/2+1/4)) := by
    change ‖∫ z,gaussianRightEndpoint Q S z ∂μ‖≤_
    rw [←exterior_window_constant (B*Real.exp (W/2+1/4)) hW]
    apply norm_integral_le_of_norm_le (integrable_const _)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with z hz
    rw [gaussianRightEndpoint_eq_shift hQ,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),mul_comm]
    exact mul_le_mul (exterior_gaussianJump_norm_spectral hQ S (z+1))
      (Real.exp_le_exp.mpr (by linarith [hz.2])) (Real.exp_nonneg _) hB
  constructor
  · unfold exteriorTruncatedProposal
    rw [norm_smul,Real.norm_eq_abs]
    have hex : 1≤Real.exp (W/2+1/4) := Real.one_le_exp (by positivity)
    apply (mul_le_mul_of_nonneg_left hL (abs_nonneg _)).trans
    change |(2*Real.pi*gaussianNormalization)⁻¹| *(2*W*B)≤c
    dsimp only [c]
    rw [←mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hex
  · rw [exteriorTruncated_right_exact hQ,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hR (abs_nonneg _)).trans_eq (by dsimp only [c];ring)

end TFIMCKG
