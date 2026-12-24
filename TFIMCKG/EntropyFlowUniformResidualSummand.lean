module
public import TFIMCKG.EntropyFlowUniformResidualPhysicalCut

/-! A common polynomial-prefactored exponential cutoff before summing the
centered residual terms. Every constant is chosen on the coupling box. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 2200000 in
theorem entropyFlow_uniform_residual_summand_cut (M A : ℝ) (hM : 0≤M) :
    ∃ D C a : ℝ, 1≤D ∧ 0≤C ∧ 0<a ∧ ∀ (K g : ℝ),max |K| |g|≤M →
      ∀ (L : ℕ) (b : Boundary) (x : Site L) (r₀ : ℕ), 2≤r₀ →
    ∀ (o : SpinCutMatrix (Site L)),o∈spinCutAlgebra (spinLightConeBall b x r₀:Set _) →
    ∀ j ℓ : ℕ, D*(1+(regionalExpansionScale r₀ j:ℝ))^4≤(ℓ:ℝ) →
    ∃ U : EntropyFlowSpinOp L, exteriorDoubledLocalCLM (spinLightConeBall b x ℓ:Set _) U ∧
      ‖entropyFlowTFIMResidualOperator L b K g A x r₀ j o-U‖≤
        C*‖o‖*(1+(ℓ:ℝ))^2*Real.exp (-a*(ℓ:ℝ)) := by
  obtain ⟨θ,D₀,C₀,c,hθ,hD₀,hC₀,hc,hCut⟩ := entropyFlow_uniform_residual_physical_cut M A hM
  let ν := 1+20*M*Real.exp 1
  let η := Real.pi/(Real.pi+ν)
  have hη : 0<η := by unfold η ν; positivity
  let a := min (θ/16) (min (η/2) (c/2))
  have ha : 0<a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha₁ : a≤θ/16 := min_le_left ..
  have ha₂ : a≤η/2 := (min_le_right ..).trans (min_le_left ..)
  have ha₃ : a≤c/2 := (min_le_right ..).trans (min_le_right ..)
  let D := entropyFlowQuarticCollar θ c A
  have hD : 1≤D := by
    unfold D entropyFlowQuarticCollar
    have hA : 0≤|A|+4 := by positivity
    linarith only [div_nonneg hA hθ.le, div_nonneg hA (show 0≤c/4 by positivity)]
  let m := sechExpMoment (η*ν)
  have hm : 0≤m := by
    unfold m sechExpMoment
    exact MeasureTheory.integral_nonneg fun u=>mul_nonneg (gaussianParentTimeWeight_pos _).le (Real.exp_pos _).le
  let C₁ := D₀*Real.exp (θ/8)
  let C₂ := 2*(2+10*M)*Real.exp η*m
  let C := C₁+C₂+C₀
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hC₂ : 0≤C₂ := by unfold C₂; positivity
  have hC : 0≤C := by unfold C; positivity
  refine ⟨D,C,a,hD,hC,ha,?_⟩
  intro K g hKg L b x r₀ hr₀ o ho j ℓ hℓ
  let r := ℓ/2
  let R := regionalExpansionScale r₀ j
  let W := spinLightConeBall b x r
  let B := spinLightConeBall b x R
  let t := Real.exp (A*(1+(R:ℝ))^4)
  let s := (1+(ℓ:ℝ))^2
  have hs : 1≤s := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) ℓ])
  have hell : 0≤(ℓ:ℝ) := Nat.cast_nonneg _
  obtain ⟨hr,hR,_,_⟩ := entropyFlowQuarticCollar_admissible θ c A hθ hc r₀ j ℓ hℓ
  obtain ⟨U,hU,hE⟩ := hCut K g hKg L b x r₀ hr₀ o ho j ℓ hr hR
  have hru : 2*(r:ℝ)≤(ℓ:ℝ) := by
    have h : 2*r≤ℓ := by unfold r; omega
    exact_mod_cast h
  have hrl : (ℓ:ℝ)≤2*(r:ℝ)+1 := by
    have h : ℓ≤2*r+1 := by unfold r; omega
    exact_mod_cast h
  have hCard : (W.card:ℝ)≤s := by
    have hh : (W.card:ℝ)≤(2*(r:ℝ)+1)^2 := by
      exact_mod_cast card_spinLightConeBall_le_square b x r
    exact hh.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have h₁ : Real.exp (-(θ/8)*(r:ℝ))≤Real.exp (θ/8)*Real.exp (-a*(ℓ:ℝ)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hθ, mul_nonneg hθ.le (sub_nonneg.mpr hrl),
      mul_nonneg (sub_nonneg.mpr ha₁) hell]
  have h₂ : Real.exp (-η*((ℓ:ℝ)-1-(r:ℝ)))≤Real.exp η*Real.exp (-a*(ℓ:ℝ)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hru),
      mul_nonneg (sub_nonneg.mpr ha₂) hell]
  have h₃ : t*(B.card:ℝ)*C₀*Real.exp (-c*((ℓ:ℝ)-(R:ℝ)-1))≤
      C₀*Real.exp (-a*(ℓ:ℝ)) := by
    apply (entropyFlow_quartic_heat_paid θ c A hθ hc r₀ j ℓ hℓ L b x C₀ hC₀).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha₃) hell]
  have hCard' : 2+10*(W.card:ℝ)*M≤(2+10*M)*s := by
    calc
      _ ≤ 2+10*s*M :=
        add_le_add (le_refl (2:ℝ)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard (show (0:ℝ)≤10 by norm_num)) hM)
      _ ≤ _ := by nlinarith only [hs]
  refine ⟨U,hU,hE.trans ?_⟩
  change D₀*‖o‖*Real.exp (-(θ/8)*(r:ℝ))+
      2*((2+10*(W.card:ℝ)*M)*‖o‖)*Real.exp (-η*((ℓ:ℝ)-1-(r:ℝ)))*m+
      ‖o‖*(t*(B.card:ℝ)*C₀*Real.exp (-c*((ℓ:ℝ)-(R:ℝ)-1))) ≤ _
  calc
    _ ≤ D₀*‖o‖*(Real.exp (θ/8)*Real.exp (-a*(ℓ:ℝ)))+
        2*(((2+10*M)*s)*‖o‖)*(Real.exp η*Real.exp (-a*(ℓ:ℝ)))*m+
        ‖o‖*(C₀*Real.exp (-a*(ℓ:ℝ))) := by
      gcongr
    _ = (C₁+C₂*s+C₀)*‖o‖*Real.exp (-a*(ℓ:ℝ)) := by unfold C₁ C₂; ring
    _ ≤ C*‖o‖*s*Real.exp (-a*(ℓ:ℝ)) := by
      rw [mul_assoc C ‖o‖ s,mul_comm ‖o‖ s,←mul_assoc C]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp only [C]
      nlinarith only [mul_nonneg hC₁ (sub_nonneg.mpr hs),mul_nonneg hC₀ (sub_nonneg.mpr hs)]

end TFIMCKG
