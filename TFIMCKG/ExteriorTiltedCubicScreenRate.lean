module
public import TFIMCKG.ExteriorTiltedCubicFarActive
import all TFIMCKG.ExteriorTiltedFarUniformCoefficient

/-! Uniform (6.7) instantaneous physical screen budget, distinguished
from the separate low Gaussian clock penalty in (6.6). -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

theorem exterior_tilt_cubic_screen_rate
    (M C α : ℝ) (hM : 0≤M) (hC : 0≤C) (hα : 0<α) :
    ∃ P a : ℝ,0≤P ∧ 0<a ∧ ∀ (R L : ℕ),80≤R → ∀ (b : Boundary) (i : Site L) (K g d : ℝ)
      (O₀ : SpinCutMatrix (Site L×Bool)),max |K| |g|≤M →
      0≤d → d≤C*Real.exp (-α*Real.sqrt (Real.sqrt ((R/40:ℕ):ℝ))) →
      ‖O₀‖≤1+d →
      exteriorTiltActualCentralScreen b i K g d (R/40) (R/8) O₀≤
        P*Real.exp (-a*Real.sqrt (Real.sqrt (R:ℝ))) := by
  let θ := exteriorTiltMinVelocityFraction M
  have hθ : 0<θ := (exterior_tilt_min_velocity_fraction M 0 0 hM (by simpa using hM)).1
  let E := ((2+10*M)*(1+2/(θ/4)+2/(θ/4)^2)*Real.exp θ)*(1+C)
  let b₀ := min (α/Real.sqrt (Real.sqrt 80)) (θ/64)
  have hb₀ : 0<b₀ := lt_min (by positivity) (by positivity)
  let P := C+(2*sechExpMoment Real.pi)^2*E
  refine ⟨P,b₀,by unfold P E; positivity,hb₀,?_⟩
  intro R L h80 b i K g d O₀ hKg hd hdCut hzCut
  let r := R/40
  let c := R/8
  let z := ‖O₀‖
  have hz : 0≤z := norm_nonneg _
  let e := (2+10*((spinLightConeBall b i r).card:ℝ)*max |K| |g|)*z*
    Real.exp (-(exteriorFarVelocityFraction K g)*((c-1-r:ℕ):ℝ))
  have hr : 2*r≤c := by unfold r c; omega
  have hden : (R:ℝ)/80≤(r:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<80)).mpr
    have h : R≤r*80 := by unfold r; omega
    exact_mod_cast h
  have hcc : (R:ℝ)/16≤(c:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    have h : R≤c*16 := by unfold c; omega
    exact_mod_cast h
  have hroot : Real.sqrt (Real.sqrt ((R:ℝ)/80))≤Real.sqrt (Real.sqrt (r:ℝ)) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hden)
  rw [Real.sqrt_div (by positivity : 0≤(R:ℝ)),Real.sqrt_div (Real.sqrt_nonneg _)] at hroot
  have hR₁ : 1≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have hRroot : Real.sqrt (Real.sqrt (R:ℝ))≤R := by
    have hRq : (R:ℝ)≤(R:ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0≤(R:ℝ)-1 by linarith only [hR₁]) (Nat.cast_nonneg (α:=ℝ) R)]
    have h : Real.sqrt (R:ℝ)≤(R:ℝ) := (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,hRq⟩
    exact (Real.sqrt_le_sqrt h).trans h
  have hz' : z≤1+C := by
    have hex : Real.exp (-α*Real.sqrt (Real.sqrt ((R/40:ℕ):ℝ)))≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (by positivity))
    have hh := mul_le_of_le_one_right hC hex
    exact hzCut.trans (add_le_add le_rfl (hdCut.trans hh))
  have he₀ : 0≤e := by unfold e; positivity
  have he₁ : e≤E*Real.exp (-(θ/4)*(c:ℝ)) := by
    have hθ' : θ≤exteriorFarVelocityFraction K g := (exterior_tilt_min_velocity_fraction M K g hM hKg).2
    have hexp : Real.exp (-(exteriorFarVelocityFraction K g)*((c-1-r:ℕ):ℝ))≤
        Real.exp (-θ*((c-1-r:ℕ):ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hθ' (Nat.cast_nonneg (α:=ℝ) (c-1-r))]
    calc
      _ ≤ (2+10*((spinLightConeBall b i r).card:ℝ)*M)*z*
          Real.exp (-θ*((c-1-r:ℕ):ℝ)) := by unfold e; gcongr
      _ ≤ ((2+10*M)*(1+2/(θ/4)+2/(θ/4)^2)*Real.exp θ)*z*
          Real.exp (-(θ/4)*(c:ℝ)) :=
        exterior_tilt_uniform_central_exponential hM hθ b i r c hr z hz
      _ ≤ _ := by unfold E; gcongr
  have hx₁ : -α*Real.sqrt (Real.sqrt (r:ℝ))≤-b₀*Real.sqrt (Real.sqrt (R:ℝ)) := by
    have hb := mul_le_mul_of_nonneg_right (min_le_left (α/Real.sqrt (Real.sqrt 80)) (θ/64))
      (Real.sqrt_nonneg (Real.sqrt (R:ℝ)))
    have ht := mul_le_mul_of_nonneg_left hroot hα.le
    rw [←mul_div_assoc] at ht
    rw [←div_mul_eq_mul_div] at ht
    linarith only [hb,ht]
  have hx₂ : -(θ/4)*(c:ℝ)≤-b₀*Real.sqrt (Real.sqrt (R:ℝ)) := by
    have hb := mul_le_mul_of_nonneg_right (min_le_right (α/Real.sqrt (Real.sqrt 80)) (θ/64))
      (Real.sqrt_nonneg (Real.sqrt (R:ℝ)))
    have hc := mul_le_mul_of_nonneg_left hcc (show 0≤θ/4 by positivity)
    have ht := mul_le_mul_of_nonneg_left hRroot (show 0≤θ/64 by positivity)
    nlinarith only [hb,hc,ht]
  have hd₁ : d≤C*Real.exp (-b₀*Real.sqrt (Real.sqrt (R:ℝ))) :=
    hdCut.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx₁) hC)
  have he₂ : e≤E*Real.exp (-b₀*Real.sqrt (Real.sqrt (R:ℝ))) :=
    he₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx₂) (by unfold E; positivity))
  let κ := exteriorFarVelocityFraction K g*exteriorFarVelocity K g
  have hSech : sechExpMoment κ≤sechExpMoment Real.pi :=
    exterior_tilt_sech_moment_increase (exterior_tilt_far_κ_bounds K g).2 (by linarith [Real.pi_pos])
  have hSech₀ : 0≤sechExpMoment κ :=
    integral_nonneg (fun t=>mul_nonneg (gaussianParentTimeWeight_pos t).le (Real.exp_pos _).le)
  have hBase : 0≤2*sechExpMoment κ := by positivity
  have hSq : (2*sechExpMoment κ)^2≤(2*sechExpMoment Real.pi)^2 :=
    pow_le_pow_left₀ hBase (mul_le_mul_of_nonneg_left hSech (by norm_num)) 2
  change d+(2*sechExpMoment κ)^2*e≤_
  calc
    _ ≤ C*Real.exp (-b₀*Real.sqrt (Real.sqrt (R:ℝ)))+
        (2*sechExpMoment Real.pi)^2*(E*Real.exp (-b₀*Real.sqrt (Real.sqrt (R:ℝ)))) :=
      add_le_add hd₁ (mul_le_mul hSq he₂ (by unfold e; positivity) (sq_nonneg _))
    _ = _ := by unfold P; ring

end TFIMCKG
