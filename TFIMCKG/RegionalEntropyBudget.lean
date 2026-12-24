module
public import TFIMCKG.RegionalEntropyEndpoints
public import TFIMCKG.RegionalResidualLocality

/-! Quantitative decay and scale summability of the actual C-partner budget:
a product of two collective norm bounds, not a worst-coordinate estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

set_option maxHeartbeats 1400000 in
/-- Explicit conversion of the fourth-root-dressed C budget into the
scale-decaying form in Lemma 7.2. At worst the source decay exponent is
halved twice; fixed polynomial factors in the effective core are harmless. -/
theorem regionalCBudget_decay (p : ℕ) (K g c b A G₀ V₀ W D M₀ : ℝ) (hc : 0<c) (hb : 0<b)
    (hA : 0≤A) (hG₀ : 0≤G₀) (hV₀ : 0≤V₀) (hW : 0≤W) (hD : 0≤D) (hM₀ : 0≤M₀) :
    ∃ a B : ℝ, 0<a ∧ 0≤B ∧ ∀(ℓ s j r : ℕ), r≤ℓ → ℓ≤s → ∀o : ℝ, 0≤o →
    o≤M₀*(1+(j:ℝ))*Real.exp (-b*(r:ℝ)) →
    regionalCBudget p K g c A G₀ V₀ W D o ℓ s ≤
      B*(1+(s:ℝ))^(p+2)*(1+(j:ℝ))*Real.exp (-a*(r:ℝ)) := by
  let m := max |K| |g|
  have hm : 0≤m := (abs_nonneg K).trans (le_max_left ..)
  let k := min (c/2) b
  let u := (1/2+5*m)*(M₀+D)+A*D
  let z := G₀*(D+M₀)
  let v := z+(u+z)*V₀
  have hk : 0<k := lt_min (half_pos hc) hb
  have hu : 0≤u := by dsimp only [u]; positivity
  have hz : 0≤z := by dsimp only [z]; positivity
  have hv : 0≤v := by dsimp only [v]; positivity
  refine ⟨k/2,9^p*u+W*Real.sqrt (u*v),half_pos hk,by positivity,?_⟩
  intro ℓ s j r hr hℓ o ho hsmall
  let T : ℝ := 1+(s:ℝ)
  let J : ℝ := 1+(j:ℝ)
  let e := Real.exp (-k*(r:ℝ))
  let e' := Real.exp (-(k/2)*(r:ℝ))
  have hT : 1≤T := by dsimp only [T]; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hJ : 1≤J := by dsimp only [J]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hT₀ : 0≤T := zero_le_one.trans hT
  have hJ₀ : 0≤J := zero_le_one.trans hJ
  have hT₂ : 1≤T^2 := one_le_pow₀ hT
  have he₀ : 0≤e := (Real.exp_pos _).le
  have he'₀ : 0≤e' := (Real.exp_pos _).le
  have he₁ : e≤1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) r])
  have he' : e≤e' := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hk.le (Nat.cast_nonneg (α:=ℝ) r)])
  have heq : e=e'^2 := by dsimp only [e,e']; rw [pow_two,←Real.exp_add]; congr 1; ring
  have hcore (β : ℝ) (hβ : k≤β) : Real.exp (-β*(ℓ:ℝ))≤e := by
    apply Real.exp_le_exp.mpr
    have hh : k*(r:ℝ)≤β*(ℓ:ℝ) := mul_le_mul hβ (by exact_mod_cast hr) (Nat.cast_nonneg _) (hk.le.trans hβ)
    linarith
  have hbo : Real.exp (-b*(r:ℝ))≤e := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right (c/2) b) (Nat.cast_nonneg (α:=ℝ) r)]
  have h₀ : o≤M₀*J*e := hsmall.trans (mul_le_mul_of_nonneg_left hbo (mul_nonneg hM₀ hJ₀))
  have hc' : Real.exp (-c*(ℓ:ℝ))≤e := hcore c ((min_le_left _ _).trans (by linarith))
  have hch := hcore (c/2) (min_le_left ..)
  have hJ' : 1≤T^2*J := one_le_mul_of_one_le_of_one_le hT₂ hJ
  let w := T^2*J
  have hw : 0≤w := zero_le_one.trans hJ'
  let U := (1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*m)*(o+D*Real.exp (-c*(ℓ:ℝ)))+
    A*D*Real.exp (-(c/2)*(ℓ:ℝ))
  let G := G₀*(D+o)
  let V := G+(U+G)*V₀
  have hU₀ : 0≤U := by dsimp only [U]; positivity
  have hG : 0≤G := mul_nonneg hG₀ (add_nonneg hD ho)
  have hV : 0≤V := by dsimp only [V]; positivity
  have hU : U≤u*w*e := by
    have h₁ : 1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*m ≤ (1/2+5*m)*T^2 := by
      have h₂ : 2*(ℓ:ℝ)+1≤2*T := by
        dsimp only [T]
        have hle : (ℓ:ℝ)≤(s:ℝ) := by exact_mod_cast hℓ
        linarith only [hle]
      have hs₂ := pow_le_pow_left₀ (by positivity) h₂ 2
      nlinarith only [mul_le_mul_of_nonneg_right hs₂ hm,hT₂]
    have h₂ : o+D*Real.exp (-c*(ℓ:ℝ))≤(M₀+D)*J*e := by
      have hDE := mul_le_mul_of_nonneg_left hc' hD
      have hJDE : D*e≤D*J*e := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD hJ) he₀
      nlinarith only [hDE.trans hJDE,h₀]
    have h₃ : A*D*Real.exp (-(c/2)*(ℓ:ℝ))≤A*D*w*e :=
      (mul_le_mul_of_nonneg_left hch (mul_nonneg hA hD)).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hA hD) hJ') he₀)
    calc
      _ ≤ ((1/2+5*m)*T^2)*((M₀+D)*J*e)+A*D*w*e := add_le_add (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
      _ = _ := by dsimp only [w,u]; ring
  have hU' : U≤u*w := hU.trans (mul_le_of_le_one_right (mul_nonneg hu hw) he₁)
  have hGB : G≤z*w := by
    have h4 : o≤M₀*J := h₀.trans (mul_le_of_le_one_right (mul_nonneg hM₀ hJ₀) he₁)
    have h5 : D+o≤(D+M₀)*J := by nlinarith only [le_mul_of_one_le_right hD hJ,h4]
    have h6 : J≤w := le_mul_of_one_le_left hJ₀ hT₂
    calc
      _ ≤ G₀*((D+M₀)*J) := mul_le_mul_of_nonneg_left h5 hG₀
      _ = z*J := by dsimp only [z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 hz
  have hVB : V≤v*w := by
    dsimp only [V,v]
    exact (add_le_add hGB (mul_le_mul_of_nonneg_right (add_le_add hU' hGB) hV₀)).trans_eq (by ring)
  have hS : Real.sqrt (U*V)≤Real.sqrt (u*v)*w*e' := by
    apply (Real.sqrt_le_sqrt (mul_le_mul hU hVB hV (mul_nonneg (mul_nonneg hu hw) he₀))).trans_eq
    rw [heq,show u*w*e'^2*(v*w)=(u*v)*(w*e')^2 by ring,
      Real.sqrt_mul (mul_nonneg hu hv),Real.sqrt_sq (mul_nonneg hw he'₀)]; ring
  have hsum₁ : (1+8*T)^p*U ≤ 9^p*u*T^(p+2)*J*e' := by
    have h8 : 1+8*T≤9*T := by linarith
    calc
      _ ≤ (9*T)^p*(u*w*e) := mul_le_mul (pow_le_pow_left₀ (by positivity) h8 p) hU hU₀ (by positivity)
      _ = 9^p*u*T^(p+2)*J*e := by dsimp only [w]; rw [pow_add,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he' (by positivity)
  have hwbig : w≤T^(p+2)*J := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by omega)) hJ₀
  unfold regionalCBudget
  rw [add_comm (s:ℝ) 1]
  change (1+8*T)^p*U+W*Real.sqrt (U*V)≤_
  calc
    _ ≤ (9^p*u)*T^(p+2)*J*e'+W*(Real.sqrt (u*v)*w*e') := add_le_add hsum₁ (mul_le_mul_of_nonneg_left hS hW)
    _ ≤ (9^p*u)*T^(p+2)*J*e'+W*(Real.sqrt (u*v)*(T^(p+2)*J)*e') := by gcongr
    _ = _ := by change _=(9^p*u+W*Real.sqrt (u*v))*T^(p+2)*J*e'; ring

end TFIMCKG
