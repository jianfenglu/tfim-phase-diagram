module
public import TFIMCKG.DisorderedResamplingSurvival
public import Mathlib.Analysis.Complex.ExponentialBounds
/-! An explicit, easily achievable choice of exponential-moment gate
for a rare branching probability. Both parameters are strictly above 1. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem disorderedGW_expGate_exists (b : ℕ) (p : ℝ)
    (hp : 0≤p) (hsmall : p≤1/(4*((b:ℝ)+1))) :
    ∃ z v : ℝ, 1<z ∧ z≤v ∧ z*((1-p)+p*v^b)≤v := by
  let d : ℝ := (b:ℝ)+1
  let v : ℝ := 1+1/d
  have hd : 0<d := by dsimp [d]; positivity
  have hV : 1<v := lt_add_of_pos_right 1 (div_pos zero_lt_one hd)
  have hv3 : v^b≤3 := by
    have he : v≤Real.exp (1/d) := by simpa only [v,add_comm] using Real.add_one_le_exp (1/d)
    calc
      _ ≤ (Real.exp (1/d))^b := pow_le_pow_left₀ (zero_lt_one.trans hV).le he _
      _ = Real.exp ((b:ℝ)*(1/d)) := (Real.exp_nat_mul (1/d) b).symm
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div]
        exact (div_le_one hd).mpr (by dsimp [d]; linarith)
      _ ≤ _ := Real.exp_one_lt_three.le
  let A := (1-p)+p*v^b
  have hpHalf : p<1 := by
    have hh : 1/(4*d)≤1/4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : 1≤d := by dsimp [d]; linarith [Nat.cast_nonneg (α:=ℝ) b]
      linarith
    exact (hsmall.trans hh).trans_lt (by norm_num)
  have hA : 0<A := by
    dsimp [A]
    exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hp (by positivity))
  have hAV : A<v := by
    have hP : 2*p≤1/(2*d) := by
      have h := mul_le_mul_of_nonneg_left hsmall (by norm_num : 0≤(2:ℝ))
      have heq : (2:ℝ)*(1/(4*d))=1/(2*d) := by field_simp [hd.ne']; ring
      change 2*p≤2*(1/(4*d)) at h
      exact h.trans_eq heq
    have hbound : A≤1+1/(2*d) := by
      have h := mul_le_mul_of_nonneg_left hv3 hp
      dsimp [A]
      linarith only [h,hP]
    apply hbound.trans_lt
    dsimp [v]
    have h : 1/(2*d)<1/d := by exact one_div_lt_one_div_of_lt hd (by linarith)
    linarith
  let z := min ((1+v)/2) ((1+v/A)/2)
  have hR : 1<v/A := (lt_div_iff₀ hA).mpr (by simpa using hAV)
  refine ⟨z,v,?_,?_,?_⟩
  · dsimp [z]; exact lt_min (by linarith) (by linarith)
  · exact (min_le_left _ _).trans (by linarith)
  · exact (le_div_iff₀ hA).mp ((min_le_right _ _).trans (by linarith))

end TFIMCKG
