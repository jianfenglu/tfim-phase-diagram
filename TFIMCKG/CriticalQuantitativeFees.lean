module
public import TFIMCKG.CriticalSeparatedGap
/-! # Explicit polynomial fee payment at the critical sweep scale
Let u=L+2 and z=1/u. A tail η≤z^16 and a filter rejection ε≤2z^4
suffice for a 1/L signal; no unspecified small-o absorbs any operator error. -/
@[expose] public noncomputable section
namespace TFIMCKG
theorem critical_filter_fee_payment {u s0 s η κ ε : ℝ} {N m : ℕ}
    (hu : 2≤u) (hs0 : 512/u≤s0) (hs : s0/u≤s) (hn : (N:ℝ)≤u^2)
    (hm : (m:ℝ)+1≤u) (heta : η≤(1/u)^16) (hk : (1/u)^2≤κ)
    (he0 : 0≤ε) (he : ε≤2*(1/u)^4) :
    sweepFilterFee N m η≤s/16 ∧ (N:ℝ)*η≤1/16 ∧ (N:ℝ)*η≤κ ∧ ε^2≤κ*(s/2)^2 := by
  let z := 1/u
  have hup : 0<u := by linarith
  have hz : 0<z := by dsimp [z]; positivity
  have hz1 : z≤1 := by dsimp [z]; exact (div_le_one hup).mpr (by linarith)
  have huz : u*z=1 := by dsimp [z]; field_simp
  have hsz : s0*z≤s := by simpa [z,div_eq_mul_inv] using hs
  have hs0z : 512*z≤s0 := by simpa [z,div_eq_mul_inv] using hs0
  have hsroot : Real.sqrt (2*η)≤2*z^8 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [show η≤z^16 from heta,sq_nonneg (z^8)]⟩
  have hN : 2*(N:ℝ)+2≤4*u^2 := by nlinarith [sq_nonneg (u-1)]
  have hδ : sweepFilterFee N m η ≤16*u^4*(2*z^8) := by
    dsimp [sweepFilterFee]
    calc
      _ ≤4*u*u*(4*u^2)*(2*z^8) := by gcongr; linarith
      _ = _ := by ring
  have hshort : u^4*z^8=z^4 := by calc
    _ = (u*z)^4*z^4 := by ring
    _ = _ := by rw [huz]; ring
  have hsuff : 32*z^4≤s/16 := by
    have hh : z^4≤z^2 := pow_le_pow_of_le_one hz.le hz1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hs0z hz.le]
  have hnη : (N:ℝ)*η≤z^14 := calc
    _ ≤u^2*z^16 := (mul_le_mul_of_nonneg_left (show η≤z^16 from heta) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hn (by positivity))
    _ = (u*z)^2 * z^14 := by ring
    _ = _ := by rw [huz]; ring
  have hzhalf : z≤1/2 := by dsimp [z]; apply (div_le_iff₀ hup).mpr; linarith
  have h14 : z^14≤(1/2:ℝ)^4 := (pow_le_pow_of_le_one hz.le hz1 (show 4≤14 by decide)).trans
    (pow_le_pow_left₀ hz.le hzhalf 4)
  refine ⟨hδ.trans (by nlinarith [hshort]),hnη.trans (by norm_num at h14 ⊢; exact h14),
    hnη.trans ((pow_le_pow_of_le_one hz.le hz1 (show 2≤14 by decide)).trans hk),?_⟩
  have hspos : 0≤s := (mul_nonneg (by linarith : 0≤s0) hz.le).trans hsz
  have hsm : 2*z^4 ≤ z*(s/2) := by
    have hh1 : z^4≤z^3 := pow_le_pow_of_le_one hz.le hz1 (by norm_num)
    have hh2 : 512*z^2 ≤ s := by nlinarith [mul_le_mul_of_nonneg_right hs0z hz.le]
    nlinarith [mul_le_mul_of_nonneg_right hh2 hz.le, pow_nonneg hz.le 3]
  have hquad := (sq_le_sq₀ he0 (mul_nonneg hz.le (by positivity))).mpr (he.trans hsm)
  exact hquad.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hk (sq_nonneg _))
end TFIMCKG
