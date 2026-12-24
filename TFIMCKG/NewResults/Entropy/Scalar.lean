module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TFIMCKG.EntropyTraceSquareLogScalar

/-!
# Scalar entropy bound for Proposition 2.6(vi)

The difference between the quadratic bound and the entropy term has its minimum
at one. The two logarithm inequalities below give the signs of its derivative on
either side of one. See Chen, Ding and Lu, p. 13, L0530–L0535.
-/

public section

namespace TFIMCKG

/-- The scalar bound of p. 13, L0535 with the coefficient `2 + B`. -/
theorem scalar_entropy_le_mul_sub_one_sq {x B : ℝ} (hx : 0 < x) (hB : 0 ≤ B)
    (hlog : Real.log (x ^ 2) ≤ B) :
    x ^ 2 * Real.log (x ^ 2) - x ^ 2 + 1 ≤ (2 + B) * (x - 1) ^ 2 := by
  let g (t : ℝ) := (2 + B) * (t - 1) ^ 2 - (entropyTraceSquareLog t - t ^ 2 + 1)
  let g' (t : ℝ) := 2 * ((2 + B) * (t - 1) - 2 * t * Real.log t)
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    have hf := ((entropyTraceSquareLog_hasDeriv t).sub ((hasDerivAt_id' t).pow 2)).add_const 1
    have hq := (((hasDerivAt_id' t).sub_const 1).pow 2).const_mul (2 + B)
    convert! hq.sub hf using 1
    simp only [g', entropyTraceSquareLogD, Nat.cast_ofNat]
    ring
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  suffices g 1 ≤ g x by
    have h1 : g 1 = 0 := by simp [g, entropyTraceSquareLog]
    rw [h1] at this
    exact sub_nonneg.mp this
  rcases le_total x 1 with hx1 | h1x
  · have hanti : AntitoneOn g (Set.Icc x 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc _ _) hc.continuousOn
        (fun t _ ↦ (hd t).hasDerivWithinAt) ?_
      intro t ht
      obtain ⟨hxt, ht1⟩ := interior_subset ht
      dsimp only [g']
      linarith only [Real.self_sub_one_le_mul_log (hx.le.trans hxt),
        mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr ht1)]
    exact hanti (Set.left_mem_Icc.mpr hx1) (Set.right_mem_Icc.mpr hx1) hx1
  · have hmono : MonotoneOn g (Set.Icc 1 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc _ _) hc.continuousOn
        (fun t _ ↦ (hd t).hasDerivWithinAt) ?_
      intro t ht
      obtain ⟨h1t, htx⟩ := interior_subset ht
      have htpos := one_pos.trans_le h1t
      have htlog : 2 * Real.log t ≤ B := by
        rw [Real.log_pow, Nat.cast_ofNat] at hlog
        exact (mul_le_mul_of_nonneg_left (Real.log_le_log htpos htx) zero_le_two).trans hlog
      dsimp only [g']
      linarith only [Real.log_le_sub_one_of_pos htpos,
        mul_le_mul_of_nonneg_right htlog (sub_nonneg.mpr h1t)]
    exact hmono (Set.left_mem_Icc.mpr h1x) (Set.right_mem_Icc.mpr h1x) h1x

/-- Apply the scalar bound to a pair of eigenvalues with a lower bound on `s`. -/
theorem scalar_relative_entropy_le_mul_sqrt_sub_sq {p s m : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hm : 0 < m) (hms : m ≤ s) (hm1 : m ≤ 1) :
    p * (Real.log p - Real.log s) - p + s ≤
      (2 + Real.log m⁻¹) * (Real.sqrt p - Real.sqrt s) ^ 2 := by
  have hs := hm.trans_le hms
  have hs' := Real.sqrt_pos.mpr hs
  have hB := Real.log_nonneg ((one_le_inv₀ hm).mpr hm1)
  have hratio : (Real.sqrt p / Real.sqrt s) ^ 2 = p / s := by
    rw [div_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hs.le]
  have hlog : Real.log ((Real.sqrt p / Real.sqrt s) ^ 2) ≤ Real.log m⁻¹ := by
    rw [hratio, ← one_div]
    exact Real.log_le_log (div_pos hp hs) (div_le_div₀ zero_le_one hp1 hm hms)
  have h := scalar_entropy_le_mul_sub_one_sq (div_pos (Real.sqrt_pos.mpr hp) hs') hB hlog
  rw [hratio, Real.log_div hp.ne' hs.ne', div_sub_one hs'.ne', div_pow, Real.sq_sqrt hs.le] at h
  calc
    _ = s * (p / s * (Real.log p - Real.log s) - p / s + 1) := by field_simp
    _ ≤ s * ((2 + Real.log m⁻¹) * ((Real.sqrt p - Real.sqrt s) ^ 2 / s)) :=
      mul_le_mul_of_nonneg_left h hs.le
    _ = _ := by field_simp

end TFIMCKG
