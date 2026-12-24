module
public import TFIMCKG.ExteriorTiltedSlabRadii
public import TFIMCKG.ExteriorTiltedUniformSourceCut
public import TFIMCKG.ExteriorTiltedUniformCollar
public import TFIMCKG.ExteriorTiltedFarUniformCoefficient

/-! Uniform central-cut input for the exact physical (6.6) far term.
The two errors are the actual LR approximant residual and the actual
central commutator boundary mismatch. The low-clock penalty is literal. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter Asymptotics
open scoped Matrix Matrix.Norms.L2Operator

theorem exterior_tilted_central_clock_budget
    (M C α A k D : ℝ) (hM : 0≤M) (hC : 0≤C) (hα : 0<α) (hk : 0≤k) (hD : 0<D) :
    ∃ P a : ℝ,0≤P ∧ 0<a ∧ ∃ Rlim : ℕ,∀ R≥Rlim,
    ∀ (L : ℕ) (b : Boundary) (i : Site L) (K g d z : ℝ),max |K| |g|≤M →
      0≤d → d≤C*Real.exp (-α*Real.sqrt (Real.sqrt ((R/40:ℕ):ℝ))) →
      0≤z → z≤1+d →
      let ℓ := exteriorTiltLogRadius A (R:ℝ)
      let r := R/40
      let c := R/8
      let e := (2+10*((spinLightConeBall b i r).card:ℝ)*max |K| |g|)*z*
        Real.exp (-(exteriorFarVelocityFraction K g)*((c-1-r:ℕ):ℝ))
      Real.exp (k*(ℓ:ℝ)/D)*(3*((ℓ:ℝ)+1)^2)*exteriorTiltFarFixedClockCoefficient K g d e≤
        P*Real.exp (-a*Real.sqrt (Real.sqrt (R:ℝ))) := by
  let θ := exteriorTiltMinVelocityFraction M
  have hθ : 0<θ := (exterior_tilt_min_velocity_fraction M 0 0 hM (by simpa using hM)).1
  let E := ((2+10*M)*(1+2/(θ/4)+2/(θ/4)^2)*Real.exp θ)*(1+C)
  let b₀ := min (α/Real.sqrt (Real.sqrt 80)) (θ/64)
  have hb₀ : 0<b₀ := lt_min (by positivity) (by positivity)
  let Q := |exteriorTiltFarUniversalClockCoefficient| *(C+E)
  have hQ : 0≤Q := by unfold Q E; positivity
  have hlog := exterior_tilt_low_clock_absorbs_polylog (k/D) (A^4+1) Q b₀ (1/4)
    (div_nonneg hk hD.le) (by positivity) hQ hb₀ (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.1 hlog
  let Rlim := max 80 ⌈max T (Real.exp 1)⌉₊
  refine ⟨3*Q,b₀/2,by positivity,by positivity,Rlim,?_⟩
  intro R hR L b i K g d z hKg hd hdCut hz hzCut ell r c e
  have h80 : 80≤R := (le_max_left _ _).trans hR
  have hRbound : max T (Real.exp 1)≤(R:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 80 ⌈max T (Real.exp 1)⌉₊).trans hR)
  have hT' : T≤(R:ℝ) := (le_max_left _ _).trans hRbound
  have hlog' : Real.exp 1≤(R:ℝ) := (le_max_right _ _).trans hRbound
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
  have hF : exteriorTiltFarFixedClockCoefficient K g d e≤
      Q*Real.exp (-b₀*Real.sqrt (Real.sqrt (R:ℝ))) := by
    calc
      _ ≤ exteriorTiltFarUniversalClockCoefficient*(d+e) := exterior_tilt_far_clock_coefficient_le K g d e hd he₀
      _ ≤ |exteriorTiltFarUniversalClockCoefficient| *(d+e) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hd he₀)
      _ ≤ |exteriorTiltFarUniversalClockCoefficient| *
        (C*Real.exp (-b₀*Real.sqrt (Real.sqrt (R:ℝ)))+E*Real.exp (-b₀*Real.sqrt (Real.sqrt (R:ℝ)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hd₁ he₂) (abs_nonneg _)
      _ = _ := by unfold Q; ring
  have hRoot : Real.sqrt (Real.sqrt (R:ℝ))=(R:ℝ)^(1/4:ℝ) := by
    simp only [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg (α:=ℝ) R)]
    norm_num
  have hb := hT (R:ℝ) hT' (ell:ℝ) (Nat.cast_nonneg _)
    (exterior_tilt_log_radius_upper A (R:ℝ) hlog') (exteriorTiltFarFixedClockCoefficient K g d e)
    (by simpa only [hRoot] using hF)
  rw [←hRoot] at hb
  rw [div_mul_eq_mul_div] at hb
  exact hb

end TFIMCKG
