module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Finite scalar Rayleigh payment for the filtered critical witness
v,z,t are the norms before the last sweep, after it, and after centering
against the true ground vector. The packet retains the actual signal s. -/
@[expose] public noncomputable section
namespace TFIMCKG
theorem critical_filter_quotient {s Δ κ ε D n v z t G : ℝ}
    (hs : 0<s) (hd : Δ≤s/16) (hκ0 : 0≤κ) (hκ : κ≤1/8)
    (hε : ε^2≤κ*(s/2)^2) (hn0 : 0≤n) (hn : n≤1/16) (hD : 0≤D)
    (hsv : s≤v+Δ) (hz0 : 0≤z) (hzv : z≤v)
    (hctr : z≤t+(n*v+Δ))
    (hl : v^2-z^2≤κ*v^2+ε^2)
    (hR : G*t^2 ≤ D*(v^2-z^2)+n*z^2) :
    G ≤ 16*(2*D*κ+n) := by
  have hv : 0<v := by linarith
  have hes : ε^2≤κ*v^2 := hε.trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (by positivity : 0≤s/2) hv.le).mpr (by linarith)) hκ0)
  have hl' : v^2-z^2≤2*κ*v^2 := by linarith
  have hstrong : v^2-z^2≤v^2/4 := hl'.trans (by nlinarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg v)])
  have hz : v/2≤z := by
    apply (sq_le_sq₀ (by positivity) hz0).mp
    nlinarith [sq_nonneg v]
  have hn' : n*v≤v/16 := by nlinarith [mul_le_mul_of_nonneg_right hn hv.le]
  have ht : v/4≤t := by linarith
  have hR' : G*t^2≤(2*D*κ+n)*v^2 := hR.trans (by
    nlinarith [mul_le_mul_of_nonneg_left hl' hD,mul_le_mul_of_nonneg_left ((sq_le_sq₀ hz0 hv.le).mpr hzv) hn0])
  by_cases hg : 0≤G
  · have hG := (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity : 0≤v/4) (by linarith : 0≤t)).mpr ht) hg).trans hR'
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hv)).mp
    nlinarith
  · exact (le_of_lt (lt_of_not_ge hg)).trans (by positivity)
end TFIMCKG
