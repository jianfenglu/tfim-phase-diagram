module
public import TFIMCKG.EntropyFlowRotationCorrection
public import TFIMCKG.GaussianFormIdentity
/-! Fourier of the normalized squared-sech probability density for the
odd entropy rotation. The change of variables is the same logistic
chart as the verified Gaussian sech transform, with cancellation of
the entire Jacobian in this squared-weight case. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Topology

private def entropyFlowLogitTime (x : ℝ) : ℝ :=
  (Real.log x - Real.log (1 - x)) / (4 * Real.pi)

private theorem entropyFlowLogitTime_image :
    entropyFlowLogitTime '' Set.Ioo (0 : ℝ) 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  let a := Real.exp (4 * Real.pi * v)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < 1 + a := by positivity
  have hc : 1 - a / (1 + a) = 1 / (1 + a) := by
    field_simp
    ring
  refine ⟨a / (1 + a), ⟨by positivity, (div_lt_one hb).mpr (by linarith)⟩, ?_⟩
  unfold entropyFlowLogitTime
  rw [hc, Real.log_div ha.ne' hb.ne', Real.log_div one_ne_zero hb.ne',
    Real.log_one, zero_sub, sub_neg_eq_add, sub_add_cancel]
  dsimp only [a]
  rw [Real.log_exp, mul_div_cancel_left₀ _ (show 4 * Real.pi ≠ 0 by positivity)]

private theorem entropyFlowLogitTime_deriv {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt entropyFlowLogitTime (1 / (4 * Real.pi * x * (1 - x))) x := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hf : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    exact (hasDerivAt_id x).const_sub 1
  have hg := ((Real.hasDerivAt_log hx0.ne').sub ((Real.hasDerivAt_log hx1.ne').comp x hf)).div_const
      (4 * Real.pi)
  change HasDerivAt entropyFlowLogitTime ((x⁻¹ - (1-x)⁻¹ * -1) / (4 * Real.pi)) x at hg
  convert hg using 1
  field_simp [hx0.ne', hx1.ne', Real.pi_ne_zero]
  ring

private theorem entropyFlowLogitTime_injOn : Set.InjOn entropyFlowLogitTime (Set.Ioo (0 : ℝ) 1) := by
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun x hx => (entropyFlowLogitTime_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(entropyFlowLogitTime_deriv hx').deriv]
    have h1 : 0 < x := hx'.1
    have h2 : 0 < 1 - x := sub_pos.mpr hx'.2
    positivity

private theorem cosh_entropyFlowLogitTime {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.cosh (2 * Real.pi * entropyFlowLogitTime x) =
      Real.exp (-(Real.log x + Real.log (1-x)) / 2) / 2 := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hd : 2 * Real.pi * entropyFlowLogitTime x = (Real.log x - Real.log (1-x)) / 2 := by
    unfold entropyFlowLogitTime
    field_simp [Real.pi_ne_zero]
    ring
  let A := Real.log x
  let B := Real.log (1-x)
  have he₁ : Real.exp ((A-B)/2) = x * Real.exp (-(A+B)/2) := by
    calc
      _ = Real.exp (A + (-(A+B)/2)) := by congr 1; ring
      _ = _ := by rw [Real.exp_add]; dsimp only [A]; rw [Real.exp_log hx0]
  have he₂ : Real.exp (-((A-B)/2)) = (1-x) * Real.exp (-(A+B)/2) := by
    calc
      _ = Real.exp (B + (-(A+B)/2)) := by congr 1; ring
      _ = _ := by rw [Real.exp_add]; dsimp only [B]; rw [Real.exp_log hx1]
  rw [hd, Real.cosh_eq]
  change (Real.exp ((A-B)/2) + Real.exp (-((A-B)/2))) / 2 = _
  rw [he₁, he₂]
  change (x * _ + (1-x) * _) / 2 = Real.exp (-(A+B)/2) / 2
  ring


def entropyFlowRotationWeight (t : ℝ) : ℝ :=
  Real.pi * (Real.cosh (2*Real.pi*t)^2)⁻¹

def entropyFlowRotationWeightTransform (ω : ℝ) : ℂ :=
  ∫ t : ℝ, (entropyFlowRotationWeight t:ℂ)*Complex.exp (Complex.I*(ω:ℂ)*(t:ℂ))

set_option maxHeartbeats 1000000 in
/-- The only analytic change of variables needed for the rotation. -/
theorem entropyFlowRotationWeightTransform_eq_beta (ω : ℝ) :
    let a : ℂ := Complex.I*(ω:ℂ)/(4*(Real.pi:ℂ))
    entropyFlowRotationWeightTransform ω = Complex.betaIntegral (1+a) (1-a) := by
  intro a
  let F (v : ℝ) : ℂ := (entropyFlowRotationWeight v:ℂ)*
    Complex.exp (Complex.I*(ω:ℂ)*(v:ℂ))
  have h := integral_image_eq_integral_abs_deriv_smul (f:=entropyFlowLogitTime)
    (f':=fun x=>1/(4*Real.pi*x*(1-x))) measurableSet_Ioo
    (fun x hx=>(entropyFlowLogitTime_deriv hx).hasDerivWithinAt) entropyFlowLogitTime_injOn F
  rw [entropyFlowLogitTime_image,Measure.restrict_univ] at h
  unfold entropyFlowRotationWeightTransform Complex.betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  change (∫ v : ℝ,F v)=_
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hx₁ : 0<x := hx.1
  have hx₂ : 0<1-x := sub_pos.mpr hx.2
  have hxC : (x:ℂ)≠0 := by exact_mod_cast hx₁.ne'
  have hyC : 1-(x:ℂ)≠0 := by exact_mod_cast hx₂.ne'
  have hd : 0<1/(4*Real.pi*x*(1-x)) := by positivity
  dsimp only
  rw [abs_of_pos hd]
  unfold F entropyFlowRotationWeight
  rw [Complex.real_smul,←mul_assoc,←Complex.ofReal_mul]
  let A := Real.log x
  let B := Real.log (1-x)
  let P := Real.exp (-(A+B)/2)
  have hP : 0<P := Real.exp_pos _
  have hP₂ : x*(1-x)*P^2=1 := by
    have h₁ : x=Real.exp A := (Real.exp_log hx₁).symm
    have h₂ : 1-x=Real.exp B := (Real.exp_log hx₂).symm
    conv_lhs => rw [h₂,h₁]
    dsimp [P]
    rw [pow_two,←Real.exp_add,←Real.exp_add,←Real.exp_add,
      show A+B+(-(A+B)/2+ -(A+B)/2)=0 by ring,Real.exp_zero]
  rw [cosh_entropyFlowLogitTime hx]
  have hn : (1/(4*Real.pi*x*(1-x)))*(Real.pi*((P/2)^2)⁻¹)=1 := by
    field_simp [Real.pi_ne_zero,hx₁.ne',hx₂.ne',hP.ne']
    nlinarith only [hP₂]
  rw [hn,Complex.ofReal_one,one_mul,Complex.cpow_def_of_ne_zero hxC,
    Complex.cpow_def_of_ne_zero hyC,←Complex.exp_add]
  rw [←Complex.ofReal_log hx₁.le,
    show 1-(x:ℂ)=((1-x:ℝ):ℂ) by push_cast; rfl,←Complex.ofReal_log hx₂.le]
  congr 1
  unfold a entropyFlowLogitTime
  push_cast
  ring

/-- Exact squared-sech transform, with the correct removable value at
zero. The Beta evaluation requires only the already available Euler
reflection and Gamma recurrence. -/
theorem entropyFlowRotationWeightTransform_exact (ω : ℝ) :
    entropyFlowRotationWeightTransform ω=
      (if ω=0 then 1 else (ω/(4*Real.sinh (ω/4)):ℝ) : ℂ) := by
  rw [entropyFlowRotationWeightTransform_eq_beta]
  let a : ℂ := Complex.I*(ω:ℂ)/(4*(Real.pi:ℂ))
  have ha : a.re=0 := by
    unfold a
    simp [div_eq_mul_inv,Complex.mul_re,Complex.mul_im]
  have hPa : 0<(1+a).re := by rw [Complex.add_re,Complex.one_re,ha]; norm_num
  have hMa : 0<(1-a).re := by rw [Complex.sub_re,Complex.one_re,ha]; norm_num
  change Complex.betaIntegral (1+a) (1-a)=_
  have hGamma2 : Complex.Gamma (2:ℂ)=1 := by
    rw [show (2:ℂ)=1+1 by norm_num,Complex.Gamma_add_one 1 one_ne_zero,Complex.Gamma_one,one_mul]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hPa hMa,
    show 1+a+(1-a)=(2:ℂ) by ring,hGamma2,div_one]
  by_cases hω : ω=0
  · subst ω
    simp [a,Complex.Gamma_one]
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hωC : (ω:ℂ)≠0 := by exact_mod_cast hω
  have ha0 : a≠0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hωC) (mul_ne_zero (by norm_num) hp)
  rw [add_comm 1 a,Complex.Gamma_add_one a ha0,mul_assoc,Complex.Gamma_mul_Gamma_one_sub,
    ite_eq_right hω,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have he : (Real.pi:ℂ)*a = ((ω/4:ℝ):ℂ)*Complex.I := by
    unfold a
    push_cast
    field_simp [hp]
  rw [he,Complex.sin_mul_I,←Complex.ofReal_sinh]
  have hs : (Real.sinh (ω/4):ℂ)≠0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro hn
    have ht : ω/4=0 := Real.sinh_injective (hn.trans Real.sinh_zero.symm)
    apply hω
    linarith
  unfold a
  field_simp [hp,Complex.I_ne_zero,hs]

end TFIMCKG
