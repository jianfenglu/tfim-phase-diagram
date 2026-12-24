module
public import TFIMCKG.ExteriorTransportLocalTail

/-! Scalar optimization converting the quartic-clock cut budget to a genuine
stretched exponential in the physical cut radius. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem exterior_quartic_rule_bounds (D : ℝ) (hD : 2≤D) (r ℓ : ℕ)
    (h : D*(1+(r:ℝ))^4≤(ℓ:ℝ)) :
    r+1<ℓ ∧ 2*((r:ℝ)+1)≤(ℓ:ℝ) ∧ (1+(r:ℝ))^4≤(ℓ:ℝ) := by
  have hr : (1:ℝ)≤1+(r:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hp : 1+(r:ℝ)≤(1+(r:ℝ))^4 := le_self_pow₀ hr (by norm_num)
  have hb : 2*(1+(r:ℝ))^4≤(ℓ:ℝ) :=
    (mul_le_mul_of_nonneg_right hD (by positivity)).trans h
  have he : 2*((r:ℝ)+1)≤(ℓ:ℝ) := by linarith
  refine ⟨?_,he,by linarith only [hb,show (0:ℝ)≤(1+(r:ℝ))^4 by positivity]⟩
  exact_mod_cast (show (r:ℝ)+1<(ℓ:ℝ) by linarith only [he,Nat.cast_nonneg (α:=ℝ) r])

theorem exterior_heat_clock_cut_scalar (k c D : ℝ) (hk : 0≤k) (hc : 0<c) (hD : 2≤D)
    (hD' : 2*(k+c)≤c*D) (r ℓ : ℕ) (h : D*(1+(r:ℝ))^4≤(ℓ:ℝ)) :
    Real.exp (k*(1+(r:ℝ))^4)*Real.exp (-c*((ℓ:ℝ)-(r:ℝ)-1))≤
      Real.exp (-c*(ℓ:ℝ)/2) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hr : (1:ℝ)≤1+(r:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hp : 1+(r:ℝ)≤(1+(r:ℝ))^4 := le_self_pow₀ hr (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left hp hc.le
  have h₂ := mul_le_mul_of_nonneg_right hD' (show (0:ℝ)≤(1+(r:ℝ))^4 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h hc.le
  nlinarith only [h₁,h₂,h₃]
 
theorem exterior_quartic_root_le_succ (ℓ : ℕ) (D : ℝ) (hD : 1≤D) :
    Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))≤(ℓ:ℝ)+1 := by
  have hD' : 0<D := by linarith
  have hl : (ℓ:ℝ)/D≤(ℓ:ℝ) := div_le_self (Nat.cast_nonneg _) hD
  have hs : Real.sqrt ((ℓ:ℝ)/D)≤(ℓ:ℝ)+1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith only [hl,Nat.cast_nonneg (α:=ℝ) ℓ,sq_nonneg (ℓ:ℝ)]⟩
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith only [hs,Nat.cast_nonneg (α:=ℝ) ℓ,sq_nonneg (ℓ:ℝ)]⟩

theorem exterior_prefix_poly_exp_absorb (ν D : ℝ) (hν : 0<ν) (hD : 1≤D) (ℓ : ℕ) :
    let y := Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))
    ((ℓ:ℝ)+1)^4*Real.exp (-ν*(ℓ:ℝ))≤
      (1+8/ν)^4*Real.exp (ν/2)*Real.exp (-(ν/2)*y) := by
  intro y
  let x := (ℓ:ℝ)
  have hx : 0≤x := by unfold x; positivity
  have hν' : 0<1+8/ν := by positivity
  have hlin : x+1≤(1+8/ν)*(1+ν*x/8) := by
    have h : (8/ν)*(ν*x/8)=x := by field_simp
    nlinarith only [h,hx,show 0≤8/ν by positivity,show 0≤ν*x/8 by positivity]
  have h₁ := (pow_le_pow_left₀ (show 0≤x+1 by positivity) hlin 4).trans
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (ν*x/8)) hν'.le) 4)
  rw [mul_pow,←Real.exp_nat_mul] at h₁
  norm_num at h₁
  have h₂ : Real.exp (4*(ν*x/8))*Real.exp (-ν*x)≤Real.exp (ν/2)*Real.exp (-(ν/2)*y) := by
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := exterior_quartic_root_le_succ ℓ D hD
    change y≤x+1 at h
    nlinarith only [mul_nonneg hν.le (sub_nonneg.mpr h)]
  change (x+1)^4*Real.exp (-ν*x)≤_
  calc
    _ ≤ ((1+8/ν)^4*Real.exp (4*(ν*x/8)))*Real.exp (-ν*x) :=
      mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ ≤ _ := by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end TFIMCKG
