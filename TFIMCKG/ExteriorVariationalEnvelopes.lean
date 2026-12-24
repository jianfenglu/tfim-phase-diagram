module
public import TFIMCKG.ExteriorVariationalScalarMajorant
public import TFIMCKG.ExteriorFaithfulVariational

/-! Deterministic local spectral and entropy envelopes for the choice
of (delta,t,zeta), without any global Hilbert-space norm. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem exterior_var_dim_exp (N : ℕ) {b : ℝ} (hN : (N:ℝ)≤b) :
    (2:ℝ)^N≤Real.exp b := by
  have he : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (Real.exp 1)^N := pow_le_pow_left₀ (by norm_num) he _
    _ = Real.exp (N:ℝ) := by rw [←Real.exp_nat_mul,mul_one]
    _ ≤ _ := Real.exp_le_exp.mpr hN

theorem exterior_var_prefactor_exp (N : ℕ) {b : ℝ} (hb : 1≤b) (hN : (N:ℝ)≤b) :
    (1+(2:ℝ)^N)*(2*((2:ℝ)^N)^2)≤Real.exp (5*b) := by
  let d := (2:ℝ)^N
  have hd : 0≤d := by unfold d;positivity
  have hD : d≤Real.exp b := exterior_var_dim_exp N hN
  have hb0 : 0≤b := zero_le_one.trans hb
  have hE : 1≤Real.exp b := Real.one_le_exp hb0
  have h4 : (4:ℝ)≤Real.exp 2 := by
    have h2 : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    calc
      _ = (2:ℝ)^2 := by norm_num
      _ ≤ (Real.exp 1)^2 := pow_le_pow_left₀ (by norm_num) h2 2
      _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  change (1+d)*(2*d^2)≤_
  calc
    _ ≤ (2*Real.exp b)*(2*(Real.exp b)^2) :=
      mul_le_mul (by linarith only [hD,hE])
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hD 2) (by norm_num)) (by positivity) (by positivity)
    _ = 4*Real.exp (3*b) := by
      rw [show 3*b=(b+b)+b by ring,Real.exp_add (b+b) b,Real.exp_add b b]
      ring
    _ ≤ Real.exp 2*Real.exp (3*b) := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    _ ≤ _ := by rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith)

theorem exterior_var_modular_log_bound (N : ℕ) {b a : ℝ}
    (hb : 1≤b) (hN : (N:ℝ)≤b) (ha : 0≤a) :
    let M := Real.exp a
    let δ := Real.exp (-M*b^2)
    0≤Real.log (2+((2:ℝ)^N)^2/δ) ∧ Real.log (2+((2:ℝ)^N)^2/δ)≤6*M*b^2 := by
  intro M δ
  let d := (2:ℝ)^N
  let x := M*b^2
  have hM : 1≤M := Real.one_le_exp ha
  have hx : 0≤x := by unfold x;positivity
  have hD : d≤Real.exp b := exterior_var_dim_exp N hN
  have hd : 0≤d := by unfold d;positivity
  have hb2 : b≤b^2 := by nlinarith only [mul_nonneg (zero_le_one.trans hb) (sub_nonneg.mpr hb)]
  have hxx : b^2≤x := le_mul_of_one_le_left (sq_nonneg b) hM
  have hde : d^2/δ≤Real.exp (2*b+x) := by
    have he := pow_le_pow_left₀ hd hD 2
    rw [←Real.exp_nat_mul] at he
    have hδ : δ=Real.exp (-x) := by unfold δ x; congr 1;ring
    rw [hδ]
    rw [div_eq_mul_inv,←Real.exp_neg,neg_neg,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (Real.exp_nonneg _)
  have hm : 1≤Real.exp (2*b+x) := Real.one_le_exp (by linarith)
  have hδ₀ : 0≤δ := Real.exp_nonneg _
  refine ⟨Real.log_nonneg (by change 1≤2+d^2/δ; linarith only [div_nonneg (sq_nonneg d) hδ₀]),?_⟩
  have hh : 2+d^2/δ≤3*Real.exp (2*b+x) := by linarith only [hde,hm]
  calc
    _ ≤ Real.log (3*Real.exp (2*b+x)) := Real.log_le_log (by positivity) hh
    _ = Real.log 3+2*b+x := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp];ring
    _ ≤ _ := by
      rw [show 6*M*b^2=6*x by unfold x;ring]
      nlinarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),hb,hb2,hxx]

theorem exterior_var_remainder_exp (N : ℕ) {b a U C : ℝ}
    (hb : 1≤b) (hN : 1+(N:ℝ)≤b) (ha : 0≤a) (hU : 0≤U) (hC : 400+U≤C) :
    let M := Real.exp a
    let δ := Real.exp (-M*b^2)
    let d := (2:ℝ)^N
    let v := 2*Real.sqrt (16*(Real.log (2+d^2/δ))^4+384)
    U*(N:ℝ)*((N:ℝ)+1)+v ≤Real.exp (C+2*a+4*b) := by
  intro M δ d v
  let x := Real.log (2+d^2/δ)
  have hN₀ : 0≤(N:ℝ) := Nat.cast_nonneg _
  have hN' : (N:ℝ)≤b := by linarith only [hN]
  obtain ⟨hx₀,hx⟩ := exterior_var_modular_log_bound N hb hN' ha
  have hV : v≤8*x^2+40 := by
    unfold v
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 16*x^4+384≤(4*x^2+20)^2 by
      nlinarith only [sq_nonneg x])) (by norm_num : (0:ℝ)≤2)).trans_eq
    rw [Real.sqrt_sq (by positivity)]
    ring
  have hX := pow_le_pow_left₀ hx₀ hx 2
  have hM : 1≤M := Real.one_le_exp ha
  have hMb : 1≤M^2*b^4 := by
    exact (one_le_pow₀ (n:=4) hb).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM))
  have hb4 : b^2≤b^4 := by
    have hb2 : 1≤b^2 := one_le_pow₀ hb
    convert le_mul_of_one_le_right (sq_nonneg b) hb2 using 1 <;> ring
  have hMb' : b^2≤M^2*b^4 := hb4.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM))
  have hUterm : U*(N:ℝ)*((N:ℝ)+1)≤U*(M^2*b^4) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (show (N:ℝ)*((N:ℝ)+1)≤M^2*b^4 from
        (mul_le_mul hN' (show (N:ℝ)+1≤b by linarith only [hN]) (by positivity) (zero_le_one.trans hb)).trans (by simpa [pow_two] using hMb')) hU
  have ht : U*(N:ℝ)*((N:ℝ)+1)+v≤(400+U)*(M^2*b^4) := by
    change x^2≤(6*M*b^2)^2 at hX
    nlinarith only [hX,hV,hMb,hUterm]
  calc
    _ ≤ _ := ht
    _ ≤ Real.exp C * ((Real.exp a)^2*(Real.exp b)^4) := by
      apply mul_le_mul ((exterior_clock_le_exp _).trans (Real.exp_le_exp.mpr hC))
      · exact mul_le_mul le_rfl (pow_le_pow_left₀ (zero_le_one.trans hb) (exterior_clock_le_exp _) 4)
          (by positivity) (by positivity)
      · positivity
      · positivity
    _ = _ := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
      apply congrArg Real.exp
      push_cast
      ring

theorem exterior_var_mixing_exp (N : ℕ) {b a H C : ℝ}
    (hb : 1≤b) (hN : (N:ℝ)≤b) (ha : 0≤a) (hH : 0≤H) (hC : 4+2*H≤C) :
    let M := Real.exp a
    let δ := Real.exp (-M*b^2)
    let d := (2:ℝ)^N
    (-(1-δ)*Real.log (1-δ)-δ*Real.log δ+2*δ*Real.log d+2*δ*(H*(N:ℝ))) ≤
      Real.exp (C+a+2*b-M*b^2) := by
  intro M δ d
  let x := M*b^2
  have hb0 : 0≤b := zero_le_one.trans hb
  have hM : 1≤M := Real.one_le_exp ha
  have hb2 : b≤b^2 := by nlinarith only [mul_nonneg hb0 (sub_nonneg.mpr hb)]
  have hbx : b≤x := hb2.trans (le_mul_of_one_le_left (sq_nonneg b) hM)
  have hx : 1≤x := hb.trans hbx
  have hδ : 0<δ := Real.exp_pos _
  have hδ₁ : δ≤1 := Real.exp_le_one_iff.mpr (by unfold x at hx; nlinarith only [hx])
  have hEnt := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hδ₁)
  rw [Real.negMulLog_eq_neg] at hEnt
  have hL : Real.log d≤b := by
    have hh := Real.log_le_log (show 0<d by unfold d;positivity) (exterior_var_dim_exp N hN)
    rwa [Real.log_exp] at hh
  have hve : δ=Real.exp (-x) := by unfold δ x;congr 1;ring
  have hlog : Real.log δ= -x := by rw [hve,Real.log_exp]
  calc
    _ ≤ δ*(1+x+2*b+2*(H*b)) := by
      rw [hlog]
      have h₂ := mul_le_mul_of_nonneg_left hL (by positivity : 0≤2*δ)
      have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN hH) (by positivity : 0≤2*δ)
      linarith only [hEnt,h₂,h₃]
    _ ≤ δ*((4+2*H)*x) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      nlinarith only [hx,hbx,mul_le_mul_of_nonneg_left hbx hH]
    _ ≤ δ*(Real.exp C*(Real.exp a*(Real.exp b)^2)) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      apply mul_le_mul ((exterior_clock_le_exp _).trans (Real.exp_le_exp.mpr hC))
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 (exterior_clock_le_exp _) 2) (Real.exp_nonneg _)
      · unfold x;positivity
      · positivity
    _ = _ := by
      rw [hve]
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add]
      apply congrArg Real.exp
      push_cast
      unfold x
      ring

end TFIMCKG
