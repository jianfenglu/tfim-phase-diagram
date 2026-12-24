module
public import TFIMCKG.ExteriorRegionalEntropyShift
public import TFIMCKG.RegionalCutDimensions

/-! Fourth-power radius pays the actual Gaussian square-root energy
perturbation at eta=e^(-R). In two dimensions the cut then has only
eighth-power-many physical sites. -/
@[expose] public noncomputable section
namespace TFIMCKG

def exteriorRegionalSelectedRadius (C c k : ℝ) (R : ℕ) : ℕ :=
  1+⌈(2/c)*(49*k+Real.sqrt C+6)*(1+(R:ℝ))^4⌉₊

theorem exterior_regional_selected_cut_clock (C c k m : ℝ) (hC : 0≤C)
    (hc : 0<c) (hk : 0≤k) (hm : 0≤m) (R : ℕ) (hR : 1≤R)
    (hM : m≤4*(1+(R:ℝ))^2) :
    let r := exteriorRegionalSelectedRadius C c k R
    let η := Real.exp (-(R:ℝ))
    let B := 1+m+Real.log (1/(η/2))
    let Δ := m*C*Real.exp (-c*(r:ℝ))
    0<r ∧ 0<η ∧ η<1/2 ∧
      Real.exp (k*B^2)*Real.sqrt Δ≤η/2 ∧
      Real.exp (k*B^2)≤Real.exp ((4*k)*(1+m+(R:ℝ))^2) := by
  intro r η B Δ
  let u : ℝ := R
  have hU : 1≤u := by unfold u; exact_mod_cast hR
  have hU₀ := zero_le_one.trans hU
  have hB : B=1+m+u+Real.log 2 := by
    unfold B η u
    rw [show 1/(Real.exp (-(R:ℝ))/2)=2*Real.exp (R:ℝ) by
      rw [Real.exp_neg]; field_simp,
      Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos _).ne',Real.log_exp]
    ring
  have hln : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hln₀ : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hu₂ : 1+u≤(1+u)^2 := le_self_pow₀ (by linarith only [hU₀]) (by decide)
  have hB₀ : 0≤B := by rw [hB]; linarith only [hU₀,hm,hln₀]
  have hB₁ : B≤7*(1+u)^2 := by
    rw [hB]
    change m≤4*(1+u)^2 at hM
    have hQ : 1≤(1+u)^2 := (by linarith only [hU₀] : 1≤1+u).trans hu₂
    linarith only [hM,hu₂,hln,hQ]
  have hB₂ : B^2≤49*(1+u)^4 := by
    have h := pow_le_pow_left₀ hB₀ hB₁ 2
    nlinarith only [h]
  have hrad : (2/c)*(49*k+Real.sqrt C+6)*(1+u)^4≤(r:ℝ) := by
    let A : ℝ := (2/c)*(49*k+Real.sqrt C+6)*(1+u)^4
    change A≤((1+⌈A⌉₊:ℕ):ℝ)
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈A⌉₊≤1+⌈A⌉₊ by omega))
  have hhalf : (49*k+Real.sqrt C+6)*(1+u)^4≤c*(r:ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have h := mul_le_mul_of_nonneg_left hrad hc.le
    have hh : c*((2/c)*(49*k+Real.sqrt C+6)*(1+u)^4)=
        2*((49*k+Real.sqrt C+6)*(1+u)^4) := by field_simp
    rw [hh] at h
    linarith only [h]
  have hp4 : 1+u≤(1+u)^4 := le_self_pow₀ (by linarith only [hU₀]) (by decide)
  have hp₁ : 1≤(1+u)^4 := (by linarith only [hU₀] : 1≤1+u).trans hp4
  have hmSq : Real.sqrt m≤2*(1+u) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    change m≤4*(1+u)^2 at hM
    nlinarith only [hM]
  have he2 : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hpoly : 2*(1+u)*Real.sqrt C≤Real.exp (1+u+Real.sqrt C) := by
    rw [Real.exp_add (1+u),Real.exp_add 1 u]
    exact mul_le_mul (mul_le_mul he2 (show 1+u≤Real.exp u from by linarith only [Real.add_one_le_exp u])
      (by positivity) (by positivity))
      (by linarith only [Real.add_one_le_exp (Real.sqrt C)]) (Real.sqrt_nonneg _) (by positivity)
  have hΔ : Real.sqrt Δ=Real.sqrt m*Real.sqrt C*Real.exp (-(c*(r:ℝ))/2) := by
    unfold Δ
    rw [Real.sqrt_mul (mul_nonneg hm hC),Real.sqrt_mul hm,←Real.exp_half]
    ring_nf
  have hCalc : k*B^2+(1+u+Real.sqrt C)-c*(r:ℝ)/2≤ -u-1 := by
    have h1 := mul_le_mul_of_nonneg_left hB₂ hk
    have h2 := le_mul_of_one_le_right (Real.sqrt_nonneg C) hp₁
    have h3 := mul_le_mul_of_nonneg_left hp4 (show 0≤(2:ℝ) by norm_num)
    have h4 := mul_le_mul_of_nonneg_left hp₁ (show 0≤(2:ℝ) by norm_num)
    nlinarith only [h1,h2,h3,h4,hhalf]
  refine ⟨by unfold r exteriorRegionalSelectedRadius; omega,Real.exp_pos _,?_,?_,?_⟩
  · change Real.exp (-u)<1/2
    rw [Real.exp_neg,one_div,inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<2)]
    have hu : 0<u := zero_lt_one.trans_le hU
    have hh : u+1<Real.exp u := Real.add_one_lt_exp hu.ne'
    linarith only [hU,hh]
  · rw [hΔ]
    calc
      _ ≤ Real.exp (k*B^2)*(Real.exp (1+u+Real.sqrt C)*Real.exp (-(c*(r:ℝ))/2)) := by
        gcongr
        exact (mul_le_mul_of_nonneg_right hmSq (Real.sqrt_nonneg C)).trans hpoly
      _ ≤ Real.exp (-u-1) := by
        rw [←Real.exp_add,←Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hCalc])
      _ ≤ η/2 := by
        change Real.exp (-u-1)≤Real.exp (-u)/2
        rw [Real.exp_sub,div_le_div_iff_of_pos_left (Real.exp_pos _) (Real.exp_pos _) (by norm_num)]
        exact he2
  · apply Real.exp_le_exp.mpr
    have hBig : B≤2*(1+m+u) := by rw [hB]; linarith only [hm,hU₀,hln]
    have hsq := pow_le_pow_left₀ hB₀ hBig 2
    nlinarith only [mul_le_mul_of_nonneg_left hsq hk]

theorem exterior_regional_selected_cut_radius_upper (C c k : ℝ) (hC : 0≤C)
    (hc : 0<c) (hk : 0≤k) :
    ∃ N : ℕ,∀ R : ℕ,exteriorRegionalSelectedRadius C c k R+1≤N*(1+R)^4 := by
  let A := (2/c)*(49*k+Real.sqrt C+6)
  let N := ⌈A+3⌉₊
  refine ⟨N,fun R=>?_⟩
  have hA : 0≤A := by unfold A; positivity
  have hq : (1:ℝ)≤(1+(R:ℝ))^4 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) R])
  have hh := Nat.ceil_lt_add_one (mul_nonneg hA (by positivity : 0≤(1+(R:ℝ))^4))
  have hs : A+3≤(N:ℝ) := Nat.le_ceil _
  have h₁ := mul_le_mul_of_nonneg_right hs (by positivity : 0≤(1+(R:ℝ))^4)
  have h₂ := mul_le_mul_of_nonneg_left hq (show 0≤(3:ℝ) by norm_num)
  have h : ((exteriorRegionalSelectedRadius C c k R+1:ℕ):ℝ)≤(N:ℝ)*(1+(R:ℝ))^4 := by
    unfold exteriorRegionalSelectedRadius
    push_cast
    change 1+(⌈A*(1+(R:ℝ))^4⌉₊:ℝ)+1≤_
    nlinarith only [hh,h₁,h₂]
  exact_mod_cast h

end TFIMCKG
