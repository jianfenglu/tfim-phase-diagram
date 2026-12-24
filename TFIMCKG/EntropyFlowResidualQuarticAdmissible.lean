module
public import TFIMCKG.EntropyFlowResidualFifthShell

/-! Fixed physical thermal clock and raw residual core are both paid by
one quartic cut. The exponents are computed before summing the V hierarchy. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators

def entropyFlowQuarticCollar (θ c A : ℝ) : ℝ :=
  16+8*(2+(|A|+4)/θ)+(2+(|A|+4)/(c/4))

theorem entropyFlowQuarticCollar_admissible (θ c A : ℝ) (hθ : 0<θ) (hc : 0<c)
    (r₀ j ℓ : ℕ)
    (h : entropyFlowQuarticCollar θ c A*(1+(regionalExpansionScale r₀ j:ℝ))^4 ≤ (ℓ:ℝ)) :
    let R := regionalExpansionScale r₀ j
    let k := c/4
    regionalResidualCore θ A r₀ j≤ℓ/2 ∧
    R+1<ℓ ∧
    (R:ℝ)+1≤(ℓ:ℝ)/4 ∧
    (regionalClockRadius k A R:ℝ)≤(ℓ:ℝ) := by
  intro R k
  let T : ℝ := (1+(R:ℝ))^4
  let B := 2+(|A|+4)/θ
  let D := 2+(|A|+4)/k
  have hk : 0<k := div_pos hc (by norm_num)
  have hB : 0≤B := by unfold B; positivity
  have hD : 0≤D := by unfold D; positivity
  have hR : 0≤(R:ℝ) := by positivity
  have h1 : 1≤1+(R:ℝ) := by linarith
  have hT : 1≤T := one_le_pow₀ h1
  have hTR : 1+(R:ℝ)≤T := le_self_pow₀ h1 (by norm_num)
  change (16+8*B+D)*T≤(ℓ:ℝ) at h
  have hraw := (regionalClockRadius_controls θ A hθ R).2.1
  have hw := (regionalClockRadius_controls k A hk R).2.1
  change (regionalClockRadius θ A R:ℝ)≤B*T at hraw
  change (regionalClockRadius k A R:ℝ)≤D*T at hw
  have hS : (4:ℝ)*(1+(R:ℝ))≤(ℓ:ℝ) := by
    nlinarith only [h,hTR,hT,mul_nonneg hB (show 0≤T by positivity),
      mul_nonneg hD (show 0≤T by positivity)]
  have rCast : (R:ℝ)+1≤(ℓ:ℝ)/4 := by linarith
  have hStrict : (R:ℝ)+1<(ℓ:ℝ) := by linarith
  refine ⟨?_,by exact_mod_cast hStrict,rCast,?_⟩
  · apply (Nat.le_div_iff_mul_le (by norm_num : 0 < (2:ℕ))).2
    change (4*(regionalClockRadius θ A R+1)+1)*2 ≤ ℓ
    have hh : (4*((regionalClockRadius θ A R:ℝ)+1)+1)*2≤(ℓ:ℝ) := by
      nlinarith only [h,hT,hraw,mul_nonneg hD (show 0≤T by positivity)]
    exact_mod_cast hh
  · nlinarith only [h,hw,hT,mul_nonneg hB (show 0≤T by positivity)]

theorem entropyFlow_quartic_heat_paid (θ c A : ℝ) (hθ : 0<θ) (hc : 0<c)
    (r₀ j ℓ : ℕ)
    (h : entropyFlowQuarticCollar θ c A*(1+(regionalExpansionScale r₀ j:ℝ))^4≤(ℓ:ℝ))
    (L : ℕ) (b : Boundary) (x : Site L) (C : ℝ) (hC : 0≤C) :
    let R := regionalExpansionScale r₀ j
    Real.exp (A*(1+(R:ℝ))^4)*((spinLightConeBall b x R).card:ℝ)*C*
      Real.exp (-c*((ℓ:ℝ)-(R:ℝ)-1)) ≤ C*Real.exp (-(c/2)*(ℓ:ℝ)) := by
  intro R
  obtain ⟨_,_,hR,hs⟩ := entropyFlowQuarticCollar_admissible θ c A hθ hc r₀ j ℓ h
  have h₁ := (regionalClockRadius_controls (c/4) A (div_pos hc (by norm_num)) R).2.2 L b x
  have h₂ : Real.exp ((c/4)*(regionalClockRadius (c/4) A R:ℝ))≤Real.exp ((c/4)*(ℓ:ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by positivity))
  calc
    _ ≤ Real.exp ((c/4)*(ℓ:ℝ))*C*Real.exp (-c*((ℓ:ℝ)-(R:ℝ)-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₁.trans h₂) hC) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm (Real.exp _) C,mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hR)]

/-- Remove the linear bookkeeping loss from the exact ordered residual decay
while retaining the previous scale and half of the exponent. -/
theorem entropyFlow_linear_scale_absorb (c D E M : ℝ) (hc : 0<c)
    (hD : 0≤D) (hE : 0≤E) (hM : 0≤M) (r₀ : ℕ) (hr : 2≤r₀) (j : ℕ) :
    let r := (regionalExpansionScale r₀ j:ℝ)
    (D+(j:ℝ)*E*M)*Real.exp (-c*r) ≤
      (D+(2/c)*E*M)*Real.exp (-(c/2)*r) := by
  intro r
  have hR : (j:ℝ)≤r := by
    have h := regionalExpansionScale_lower r₀ hr j
    change (j:ℝ)≤(regionalExpansionScale r₀ j:ℝ)
    exact_mod_cast (show j≤regionalExpansionScale r₀ j by omega)
  have hr₀ : 0≤r := (Nat.cast_nonneg j).trans hR
  let a := c/2
  have ha : 0<a := div_pos hc (by norm_num)
  have hx : (a*(j:ℝ))*Real.exp (-a*r)≤1 := by
    have h₁ : a*(j:ℝ)≤Real.exp (a*r) := by
      have := Real.add_one_le_exp (a*r)
      linarith only [this,mul_le_mul_of_nonneg_left hR ha.le]
    apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add,show a*r+(-a)*r=(0:ℝ) by ring,Real.exp_zero]
  have hE' : (j:ℝ)*Real.exp (-a*r)≤2/c := by
    have h : a*((j:ℝ)*Real.exp (-a*r))≤(1:ℝ) := by simpa only [mul_assoc] using hx
    have h' : (j:ℝ)*Real.exp (-a*r)≤1/a := (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using h)
    convert h' using 1
    unfold a
    field_simp [hc.ne']
  have hex : Real.exp (-a*r)≤1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hr₀)
  have hsplit : Real.exp (-c*r)=Real.exp (-a*r)*Real.exp (-a*r) := by
    rw [←Real.exp_add]; congr 1; unfold a; ring
  rw [hsplit,←mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ = D*Real.exp (-a*r)+((j:ℝ)*Real.exp (-a*r))*E*M := by ring
    _ ≤ D*1+(2/c)*E*M := add_le_add (mul_le_mul_of_nonneg_left hex hD)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE' hE) hM)
    _ = _ := by rw [mul_one]

end TFIMCKG
