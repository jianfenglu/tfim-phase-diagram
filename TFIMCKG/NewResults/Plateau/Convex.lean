module

public import TFIMCKG.NewResults.Plateau.Rate

/-!
# Convexity and doubling of the cylinder rate

Appendix I.7, L4790–4815. Rotating the rectangle puts the height into
the trace power. Cauchy–Schwarz gives the midpoint inequality before
taking the longitudinal limit. Two consecutive midpoints suffice to
compare pressure drops.
-/

public noncomputable section
namespace TFIMCKG

variable {a b c : ℕ}

namespace TransferSpectrum

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ} (S : TransferSpectrum T)

/-- Include the leading eigenvalue as one extra normalized ratio. -/
theorem excess_midpoint (habc : a + c = b + b) :
    2 * S.excess b ≤ S.excess a + S.excess c := by
  let u : Option X → ℝ := fun i => i.elim 1 S.ratio
  have hu (i : Option X) : 0 ≤ u i := by
    cases i with
    | none => exact zero_le_one
    | some j => exact (S.ratio_mem j).1
  have he (n : ℕ) : (∑ i, u i ^ n) = 1 + ∑ i, S.ratio i ^ n := by
    rw [Fintype.sum_option]
    simp [u]
  have hs : (∑ i, u i ^ b)^2 ≤ (∑ i, u i ^ a) * ∑ i, u i ^ c := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => pow_nonneg (hu i) _) (fun i _ => pow_nonneg (hu i) _) ?_
    intro i _
    rw [← pow_add, habc, pow_add,sq]
  rw [he,he,he] at hs
  have hp (n : ℕ) : 0 < 1 + ∑ i, S.ratio i ^ n :=
    add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg n)
  have hl := Real.log_le_log (pow_pos (hp b) 2) hs
  rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul (hp a).ne' (hp c).ne'] at hl
  exact hl

include S in
theorem log_trace_midpoint (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (habc : a + c = b + b) :
    2 * Real.log (T ^ b).trace ≤ Real.log (T ^ a).trace + Real.log (T ^ c).trace := by
  rw [S.log_trace ha,S.log_trace hb,S.log_trace hc]
  have he : (a:ℝ) + c = b + (b:ℝ) := by exact_mod_cast habc
  linarith only [S.excess_midpoint habc,congrArg (· * Real.log S.root) he]

end TransferSpectrum

variable {K : ℝ}

/-- The rate is convex along integer transverse midpoints. -/
theorem cylinderRate_midpoint (hK : 0 ≤ K) (g : ℝ) (M : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (habc : a + c = b + b) :
    2 * cylinderRate hK g M b ≤ cylinderRate hK g M a + cylinderRate hK g M c := by
  refine le_of_tendsto_of_tendsto' ((cylinderLogZ_div_tendsto_rate hK g M b).const_mul 2)
    ((cylinderLogZ_div_tendsto_rate hK g M a).add (cylinderLogZ_div_tendsto_rate hK g M c)) ?_
  intro n
  rw [← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [cylinderLogZ_swap K g K K M n b,cylinderLogZ_swap K g K K M n a,
    cylinderLogZ_swap K g K K M n c,cylinderLogZ_eq_log_trace ha,cylinderLogZ_eq_log_trace hb,
    cylinderLogZ_eq_log_trace hc]
  exact (cylinderSpectrumOf hK g K M n).log_trace_midpoint ha hb hc habc

theorem pressureDrop_nonneg (hK : 0 ≤ K) (g : ℝ) (M h : ℕ) :
    0 ≤ pressureDrop hK g M h := by
  by_cases hh : 1 ≤ h
  swap
  · have hz : h = 0 := by omega
    simp [pressureDrop,hz,cylinderRate_zero]
  refine sub_nonneg.mpr (le_of_tendsto_of_tendsto'
    (cylinderLogZ_div_tendsto_rate hK g M (h+h))
    ((cylinderLogZ_div_tendsto_rate hK g M h).const_mul 2) ?_)
  intro n
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [cylinderLogZ_swap K g K K M n h,cylinderLogZ_swap K g K K M n (h+h),
    cylinderLogZ_eq_log_trace hh,cylinderLogZ_eq_log_trace (by omega : 1 ≤ h+h)]
  let S := cylinderSpectrumOf hK g K M n
  exact sub_nonneg.mp ((S.excess_nonneg h).trans (S.excess_le_doubling hh))

theorem pressureDrop_double_le (hK : 0 ≤ K) (g : ℝ) (M h : ℕ) :
    pressureDrop hK g M (h+h) ≤ pressureDrop hK g M h := by
  by_cases hh : 1 ≤ h
  swap
  · have hz : h = 0 := by omega
    simp [hz]
  have h₂ := cylinderRate_midpoint hK g M hh (by omega : 1 ≤ h+h)
    (by omega : 1 ≤ h+h+h) (by omega)
  have h₃ := cylinderRate_midpoint hK g M (by omega : 1 ≤ h+h)
    (by omega : 1 ≤ h+h+h) (by omega : 1 ≤ (h+h)+(h+h)) (by omega)
  unfold pressureDrop
  linarith only [h₂,h₃]

end TFIMCKG
