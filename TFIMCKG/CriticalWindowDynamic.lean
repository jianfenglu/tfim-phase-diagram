module
public import TFIMCKG.CriticalWindowUniformLocality
public import TFIMCKG.CriticalLogWindow
/-! The compact-uniform gap estimate for an arbitrary fixed inverse-polynomial
signal. The effective variable is (L+2)^p; the spatial separation and floor
for the sweep length still use the actual lattice side L. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Real
theorem criticalWindow_polynomial_signal_eventually (M c0 s0 : ℝ) (p : ℕ) (hp : 1≤p) (hM : 0≤M) (hc0 : 0<c0) (hs0 : 0<s0) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ L : ℕ in atTop, ∀ (K g : ℝ), max |K| |g|≤M → ∀ (b : Boundary) (x y : Site L),
      c0*L ≤ ((tfimCutGraph L b).dist y x:ℝ) →
      s0/((L:ℝ)+2)^p ≤ |criticalBornCorrelation L b K g x y| →
      tfimGaussianKMSGap L b K g ≤ A*Real.log ((L:ℝ)+2)^6/(L:ℝ)^2 := by
  obtain ⟨B,C,a,hB,hC,ha,H⟩ := criticalWindow_uniform_gap_test M hM
  let R := 1+18/a
  let d := min 1 c0/100000
  have hR : 1≤R := by dsimp [R]; linarith [show 0≤18/a by positivity]
  have hd : 0<d := div_pos (lt_min zero_lt_one hc0) (by norm_num)
  have hd1 : d≤1 := by dsimp [d]; linarith [min_le_left (1:ℝ) c0]
  have hdc : 17000*d≤c0 := by dsimp [d]; linarith [min_le_right (1:ℝ) c0]
  let A := 64*B*(2*842^2+1)*(64*(R+1)^4/d^2)*(p:ℝ)^6
  have hpR : 1≤(p:ℝ) := by exact_mod_cast hp
  have hpp : 0<(p:ℝ) := by linarith
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  filter_upwards [critical_scales_eventually C R (d/(p:ℝ)^2) s0 hR (by positivity) hs0] with L hlarge
  intro K g hmax b x y hdist hs
  let u := ((L:ℝ)+2)^p
  let t := Real.log u
  let r := ⌈R*t⌉₊
  let m := ⌊d*(L:ℝ)/(r:ℝ)⌋₊
  let κ := (4*t/(m:ℝ))^2
  let η := C*Real.exp (-a*(r:ℝ))
  let N := (L/r)^2
  let s := tfimSeparatedSignal L b K g x y
  have hbase : 2≤(L:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hbu : (L:ℝ)+2≤u := by simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1≤(L:ℝ)+2) hp)
  have hu : 2≤u := hbase.trans hbu
  have hu0 : 0<u := by linarith
  obtain ⟨_,ht₀,hCu₀,hsu₀,hscale₀⟩ := hlarge
  have htEq : t=(p:ℝ)*Real.log ((L:ℝ)+2) := Real.log_pow ..
  have ht : 1≤t := by rw [htEq]; exact one_le_mul_of_one_le_of_one_le hpR ht₀
  have hCu : C≤u^2 := hCu₀.trans (pow_le_pow_left₀ (by positivity) hbu 2)
  have hsu : 512/u≤s0 := (div_le_div_of_nonneg_left (by norm_num) (by positivity) hbu).trans hsu₀
  have hscale : 100*(R+1)*t^2≤d*(L:ℝ) := by
    change 100*(R+1)*Real.log ((L:ℝ)+2)^2 ≤ d/(p:ℝ)^2*(L:ℝ) at hscale₀
    have Hs:=mul_le_mul_of_nonneg_right hscale₀ (sq_nonneg (p:ℝ))
    rw [show d/(p:ℝ)^2*(L:ℝ)*(p:ℝ)^2=d*(L:ℝ) by field_simp] at Hs
    rw [htEq];linarith only [Hs]
  have hs' : s0/u≤s := hs.trans_eq (tfimSeparatedSignal_eq_abs_born L b K g x y).symm
  have hspos : 0<s := (div_pos hs0 hu0).trans_le hs'
  obtain ⟨hr,hrL,hm,hmL,hrlo,_,hsep,hκ,hκSmall,hκBig,hsqrt,hrκ⟩ :=
    critical_sweep_parameters L t R d ht hR hd hd1 hscale
  have sep : m*(2*842+2)*(10*r)+5*r≤(tfimCutGraph L b).dist y x := by
    have hh := hsep.trans ((mul_le_mul_of_nonneg_right hdc (Nat.cast_nonneg L : 0≤(L:ℝ))).trans hdist)
    exact_mod_cast hh
  have hN : (N:ℝ)≤u^2 := by
    dsimp [N]; rw [Nat.cast_pow]; apply pow_le_pow_left₀ (by positivity)
    exact (show ((L/r:ℕ):ℝ)≤L by exact_mod_cast Nat.div_le_self L r).trans ((by linarith : (L:ℝ)≤L+2).trans hbu)
  have hm' : (m:ℝ)+1≤u := by
    have hh : (m:ℝ)≤L := by exact_mod_cast hmL
    exact (by linarith : (m:ℝ)+1≤(L:ℝ)+2).trans hbu
  have hrStrong : 18*t≤a*(r:ℝ) := by
    have hr' := mul_le_mul_of_nonneg_left hrlo ha.le
    have he : a*(R*t)=(a+18)*t := by dsimp [R]; field_simp
    rw [he] at hr'
    nlinarith [mul_nonneg ha.le (by linarith : 0≤t)]
  have hexp (j : ℕ) : Real.exp (-(j:ℝ)*t)=(1/u)^j := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hu0]; simp
  have hη : η≤(1/u)^16 := by
    have hraw : Real.exp (-a*(r:ℝ))≤(1/u)^18 := by
      rw [←hexp]; apply Real.exp_le_exp.mpr; norm_num; linarith
    change C≤u^2 at hCu
    have hh' := mul_le_mul hCu hraw (Real.exp_pos _).le (sq_nonneg u)
    exact hh'.trans_eq (by field_simp)
  let ε := 2*Real.exp (-(m:ℝ)*Real.sqrt κ)
  have he : ε=2*(1/u)^4 := by
    change (m:ℝ)*Real.sqrt κ=4*t at hsqrt
    dsimp [ε]; rw [neg_mul,hsqrt,←neg_mul]; exact congrArg (2*·) (hexp 4)
  have hκBig' : (1/u)^2≤κ := (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by positivity) hbu) 2).trans hκBig
  obtain ⟨hfee,hfee',hfee'',heps⟩ := critical_filter_fee_payment hu hsu hs' hN hm' hη hκBig'
    (by dsimp [ε]; positivity : 0≤ε) he.le
  have hbound := H K g hmax b hr hrL x y m κ hκ hκSmall hspos sep hfee hfee' heps
  change tfimGaussianKMSGap L b K g ≤16*(B*(((2*r)^2:ℕ):ℝ))*(2*842^2*κ+(N:ℝ)*η) at hbound
  have hfin : tfimGaussianKMSGap L b K g≤64*B*(2*842^2+1)*((r:ℝ)^2*κ) := hbound.trans (by
    push_cast
    calc
      _ ≤16*(B*(2*(r:ℝ))^2)*(2*842^2*κ+κ) := by gcongr
      _ = _ := by ring)
  exact (hfin.trans (mul_le_mul_of_nonneg_left hrκ (by positivity))).trans_eq (by dsimp only [A];rw [htEq];ring)
end TFIMCKG

