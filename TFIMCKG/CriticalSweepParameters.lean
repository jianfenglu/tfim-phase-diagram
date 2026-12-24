module
public import TFIMCKG.CriticalQuantitativeFees
/-! # Radius and Chebyshev degree at an extensive magnetic separation
For u=L+2, t=log u, the literal choices are r=ceil(Rt) and m=floor(dL/r).
All estimates here are scalar, including the integer-rounding costs. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem critical_sweep_parameters (L : ℕ) (t R d : ℝ) (ht : 1≤t) (hR : 1≤R)
    (hd : 0<d) (hd1 : d≤1) (hscale : 100*(R+1)*t^2≤d*(L:ℝ)) :
    let r := ⌈R*t⌉₊
    let m := ⌊d*(L:ℝ)/(r:ℝ)⌋₊
    let κ := (4*t/(m:ℝ))^2
    0<r ∧ r≤L ∧ 0<m ∧ m≤L ∧ R*t≤(r:ℝ) ∧ (r:ℝ)≤(R+1)*t ∧
    (m:ℝ)*(2*842+2)*(10*r)+5*r≤17000*d*L ∧
    0≤κ ∧ κ≤1/8 ∧ (1/((L:ℝ)+2))^2≤κ ∧
    (m:ℝ)*Real.sqrt κ=4*t ∧
    (r:ℝ)^2*κ≤ (64*(R+1)^4/d^2)*t^6/(L:ℝ)^2 := by
  let r := ⌈R*t⌉₊
  let m := ⌊d*(L:ℝ)/(r:ℝ)⌋₊
  let p := (4*t/(m:ℝ))
  have ht0 : 0<t := by linarith
  have hR0 : 0<R := by linarith
  have hrlo : R*t≤(r:ℝ) := Nat.le_ceil _
  have hrhi : (r:ℝ)≤(R+1)*t := by linarith [Nat.ceil_lt_add_one (mul_nonneg hR0.le ht0.le)]
  have hr0 : 0<(r:ℝ) := lt_of_lt_of_le (mul_pos hR0 ht0) hrlo
  have hdL : d*(L:ℝ)≤L := by simpa using mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg L : 0≤(L:ℝ))
  have hs : 100*(r:ℝ)*t≤d*L := (by gcongr : 100*(r:ℝ)*t≤100*((R+1)*t)*t).trans (by linarith only [hscale])
  have hrg : 100*(r:ℝ)≤d*L := by nlinarith [mul_le_mul_of_nonneg_left ht hr0.le]
  have hrL : (r:ℝ)≤L := by linarith
  have hL0 : 0<(L:ℝ) := hr0.trans_le hrL
  have hq0 : 0≤ d*(L:ℝ)/(r:ℝ) := by positivity
  have hmlo := Nat.lt_floor_add_one (d*(L:ℝ)/(r:ℝ))
  change d*(L:ℝ)/(r:ℝ)<(m:ℝ)+1 at hmlo
  have hmhi : (m:ℝ)≤d*(L:ℝ)/(r:ℝ) := Nat.floor_le hq0
  have hms : 100*t ≤ d*(L:ℝ)/(r:ℝ) := (le_div_iff₀ hr0).mpr (by linarith only [hs])
  have hm0 : 0<(m:ℝ) := by linarith
  have hmℕ : 0<m := by exact_mod_cast hm0
  have hrℕ : 0<r := by exact_mod_cast hr0
  have hrge1 : (1:ℝ)≤r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hrℕ.ne'
  have hmL : (m:ℝ)≤L := hmhi.trans ((div_le_iff₀ hr0).mpr (by nlinarith [mul_le_mul_of_nonneg_left hrge1 hL0.le]))
  have hmr := (le_div_iff₀ hr0).mp hmhi
  have hdLmr : d*(L:ℝ)≤2*(m:ℝ)*r := by
    have h' := (div_lt_iff₀ hr0).mp hmlo
    have hmge1 : (1:ℝ)≤m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmℕ.ne'
    nlinarith [mul_le_mul_of_nonneg_right hmge1 hr0.le]
  have hp : 0≤p := by dsimp [p]; positivity
  have hpSmall : p≤1/4 := (div_le_iff₀ hm0).mpr (by linarith)
  have hpBig : 1/((L:ℝ)+2)≤p := by
    dsimp [p]; apply (div_le_div_iff₀ (by positivity) hm0).mpr; nlinarith [mul_le_mul_of_nonneg_right ht hL0.le]
  refine ⟨hrℕ,by exact_mod_cast hrL,hmℕ,by exact_mod_cast hmL,hrlo,hrhi,?_,sq_nonneg _,?_,?_,?_,?_⟩
  · nlinarith only [hmr,hrg]
  · have h := (sq_le_sq₀ hp (by norm_num : (0:ℝ)≤1/4)).mpr hpSmall
    change p^2≤_; nlinarith
  · exact (sq_le_sq₀ (by positivity) hp).mpr hpBig
  · change (m:ℝ)*Real.sqrt (p^2)=4*t
    rw [Real.sqrt_sq hp]; dsimp [p]; field_simp
  · have hb : (r:ℝ)*p ≤ 8*(R+1)^2*t^3/(d*(L:ℝ)) := by
      apply (le_div_iff₀ (mul_pos hd hL0)).mpr
      have h1 : (r:ℝ)*p*(d*L)≤(r:ℝ)*p*(2*m*r) := mul_le_mul_of_nonneg_left hdLmr (mul_nonneg hr0.le hp)
      have h2 : (r:ℝ)*p*(2*m*r)=8*(r:ℝ)^2*t := by dsimp [p]; field_simp; ring
      have h3 := (sq_le_sq₀ hr0.le (by positivity : 0≤(R+1)*t)).mpr hrhi
      nlinarith [h1,h2,mul_le_mul_of_nonneg_right h3 ht0.le]
    have h2 := (sq_le_sq₀ (mul_nonneg hr0.le hp) (by positivity)).mpr hb
    change (r:ℝ)^2*p^2≤_
    convert h2 using 1 <;> ring
end TFIMCKG
