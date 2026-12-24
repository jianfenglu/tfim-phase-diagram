module
public import TFIMCKG.ExteriorTiltedPhysicalLowClock
public import TFIMCKG.GaussianCutWeights
import all TFIMCKG.ModularTanhCut

/-! Replace the variable Gaussian and sech moments in physical Lemma 5.2
by universal moments at π. The actual clipped κ=πν/(π+ν) is below π even
if β or the interaction bound is large. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix

private theorem exterior_tilt_far_κ_bounds (K g : ℝ) :
    let ν := exteriorFarVelocity K g
    let κ := exteriorFarVelocityFraction K g*ν
    0≤κ ∧ κ≤Real.pi := by
  intro ν κ
  have hν : 0≤ν := by unfold ν exteriorFarVelocity; positivity
  have h : 0<Real.pi+ν := add_pos_of_pos_of_nonneg Real.pi_pos hν
  change 0≤Real.pi/(Real.pi+ν)*ν ∧ Real.pi/(Real.pi+ν)*ν≤Real.pi
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  nlinarith only [sq_nonneg Real.pi]

private theorem exterior_tilt_gauss_moment_increase {a b : ℝ} (h : a≤b) :
    exteriorFarGaussianGrowth a≤exteriorFarGaussianGrowth b := by
  unfold exteriorFarGaussianGrowth
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply integral_mono (integrable_cutGaussianMoment a) (integrable_cutGaussianMoment b)
  intro t
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (abs_nonneg t))) (Real.exp_pos _).le

private theorem exterior_tilt_sech_moment_increase {a b : ℝ} (h : a≤b) (hb : b<2*Real.pi) :
    sechExpMoment a≤sechExpMoment b := by
  unfold sechExpMoment
  apply integral_mono (moment_integrable (h.trans_lt hb)) (moment_integrable hb)
  intro t
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (abs_nonneg t))) (gaussianParentTimeWeight_pos _).le

def exteriorTiltFarUniversalClockCoefficient : ℝ :=
  (2*exteriorFarGaussianZeroth*exteriorFarFrequencyMoment)*
    (2*(exteriorFarGaussianZeroth*(∫ v : ℝ,gaussianParentTimeWeight v)+
      exteriorFarGaussianGrowth Real.pi*sechExpMoment Real.pi))

theorem exterior_tilt_far_clock_coefficient_le (K g d e : ℝ) (hd : 0≤d) (he : 0≤e) :
    exteriorTiltFarFixedClockCoefficient K g d e≤exteriorTiltFarUniversalClockCoefficient*(d+e) := by
  let κ := exteriorFarVelocityFraction K g*exteriorFarVelocity K g
  obtain ⟨hκ,hπ⟩ := exterior_tilt_far_κ_bounds K g
  have hM := exterior_tilt_gauss_moment_increase hπ
  have hN := exterior_tilt_sech_moment_increase hπ (by linarith [Real.pi_pos])
  have h₀ := exterior_far_gaussian_zeroth_nonneg
  have h₁ (a : ℝ) := exterior_far_gaussian_growth_nonneg a
  have h₂ (a : ℝ) : 0≤sechExpMoment a :=
    integral_nonneg (fun v=>mul_nonneg (gaussianParentTimeWeight_pos v).le (Real.exp_pos _).le)
  have h₃ : 0≤∫ v : ℝ,gaussianParentTimeWeight v :=
    integral_nonneg (fun v=>(gaussianParentTimeWeight_pos v).le)
  have h₄ : 0≤exteriorFarFrequencyMoment :=
    integral_nonneg (fun z=>mul_nonneg (gaussianWeight_pos z).le (sq_nonneg _))
  let B := exteriorFarGaussianZeroth*(∫ v : ℝ,gaussianParentTimeWeight v)
  let N := exteriorFarGaussianGrowth Real.pi*sechExpMoment Real.pi
  have hB : 0≤B := by unfold B; positivity
  have hN' : 0≤N := mul_nonneg (h₁ _) (h₂ _)
  have hK : exteriorFarGaussianGrowth κ*sechExpMoment κ≤N :=
    mul_le_mul hM hN (h₂ κ) (h₁ _)
  have hm : exteriorFarGaussianClock κ (2*d) (2*e)≤2*(B+N)*(d+e) := by
    unfold exteriorFarGaussianClock
    calc
      _ = 2*B*d+2*(exteriorFarGaussianGrowth κ*sechExpMoment κ)*e := by unfold B;ring
      _ ≤ 2*B*d+2*N*e := by gcongr
      _ ≤ _ := by
        nlinarith only [mul_nonneg hB he,mul_nonneg hN' hd]
  have hCoeff : 0≤2*exteriorFarGaussianZeroth*exteriorFarFrequencyMoment := by positivity
  apply (mul_le_mul_of_nonneg_left hm hCoeff).trans_eq
  unfold exteriorTiltFarUniversalClockCoefficient B N
  ring

end TFIMCKG
