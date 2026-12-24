module

public import TFIMCKG.NewResults.Plateau.Rate
public import TFIMCKG.NewResults.Plateau.Round

/-!
# Strict separation forces a trace drop

Appendix I.7, L4772–4790. A small drop on doubling places the total
and odd masses near integers. The normalized twisted trace is the
total mass minus twice the odd mass. The strict square bound keeps
this trace away from both endpoints of the unit interval.
-/

public section
namespace TFIMCKG

open Filter

/-- The candidate integer `1 + m - 2 * j` is either at least one or at
most zero. The two rounding errors cost at most six times the drop. -/
private theorem integer_drop {x y o d δ : ℝ} {m j : ℕ}
    (hx : |x - m| ≤ 2 * (x - y)) (ho : |o - j| ≤ 2 * (x - y))
    (hl : d ≤ 1 + x - 2 * o) (hr : 1 + x - 2 * o + δ ≤ 1) :
    min d δ / 6 ≤ x - y := by
  rcases le_or_gt (2 * j) m with h | h
  · have hn : 2 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    linarith only [hn, (abs_le.mp hx).1, (abs_le.mp ho).2, hr, min_le_right d δ]
  · have hn : (m : ℝ) + 1 ≤ 2 * (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hn, (abs_le.mp hx).2, (abs_le.mp ho).1, hl, min_le_left d δ]

private theorem log_drop {x y o d δ D R : ℝ} {m j : ℕ}
    (hd : 0 < d) (hδ : 0 < δ) (hy : 0 ≤ y) (hm : y ≤ x)
    (hl : d ≤ D) (hr : D + δ ≤ R) (hc : R * (1 + x) ≤ 1)
    (hs : o = (1 - D) * (1 + x) / 2)
    (hx : |x - m| ≤ 2 * (x - y)) (ho : |o - j| ≤ 2 * (x - y)) :
    Real.log (1 + d * (min d δ / 6)) ≤ Real.log (1 + x) - Real.log (1 + y) := by
  have hu : 1 ≤ 1 + x := le_add_of_nonneg_right (hy.trans hm)
  have huv : 0 < 1 + x := zero_lt_one.trans_le hu
  have ht : 1 + x - 2 * o = D * (1 + x) := by
    rw [hs]
    ring
  have ht₁ : d ≤ 1 + x - 2 * o := by
    rw [ht]
    exact hl.trans (le_mul_of_one_le_right (hd.le.trans hl) hu)
  have ht₂ : 1 + x - 2 * o + δ ≤ 1 := by
    rw [ht]
    refine le_trans (add_le_add le_rfl (le_mul_of_one_le_right hδ.le hu)) ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right hr huv.le).trans hc
  have hdy : d * (1 + y) ≤ 1 := by
    have h : d ≤ R := hl.trans ((le_add_of_nonneg_right hδ.le).trans hr)
    exact (mul_le_mul h (add_le_add_right hm _) (by positivity) (hd.le.trans h)).trans hc
  rw [← Real.log_div huv.ne' (by positivity)]
  refine Real.log_le_log (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
  have h := mul_le_mul_of_nonneg_right hdy (by positivity : 0 ≤ min d δ / 6)
  linarith only [integer_drop hx ho ht₁ ht₂, h]

variable {K g : ℝ} {h M : ℕ}

/-- A strict gap between the cover ratio and twist ratio on a square
forces a quantitative decrease of the normalized logarithmic trace. -/
theorem TransferSpectrum.drop_of_strict
    (S : TransferSpectrum (cylinderTransfer K g K h M)) (hh : 1 ≤ h)
    {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hl : d ≤ Real.exp (-seamLoss K g K M h h))
    (hr : Real.exp (-seamLoss K g K M h h) + δ ≤ Real.exp (-coverLoss K g M h h)) :
    Real.log (1 + d * (min d δ / 6)) ≤ S.excess h - S.excess (h+h) := by
  have hu : 0 < 1 + ∑ i, S.ratio i ^ h :=
    add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg h)
  have hc : Real.exp (-coverLoss K g M h h) * (1 + ∑ i, S.ratio i ^ h) ≤ 1 := by
    rw [← Real.exp_log hu, ← Real.exp_add, Real.exp_le_one_iff, add_comm,
      ← sub_eq_add_neg, sub_nonpos]
    exact S.excess_le_coverLoss hh
  obtain ⟨m, hm⟩ := exists_nat_near_sum_pow S.ratio S.ratio_mem h
  obtain ⟨j, hj⟩ := S.exists_nat_near_oddMass (reverseColumn_involutive h M)
    (cylinderTransfer_power_reverse K g K) hh
  exact log_drop hd hδ (S.mass_nonneg (h+h)) (S.mass_antitone (Nat.le_add_right h h))
    hl hr hc (S.oddMass_eq hh) hm hj

/-- Uniform separation on all sufficiently fine meshes at each height
gives a single positive trace-drop bound independent of that height. -/
theorem traceDropBound_of_strict (hK : 0 ≤ K) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (h : ∀ n : ℕ, 3 ≤ n → ∀ᶠ M in atTop,
      d ≤ Real.exp (-seamLoss K g K M n n) ∧
        Real.exp (-seamLoss K g K M n n) + δ ≤ Real.exp (-coverLoss K g M n n)) :
    ∃ a : ℝ, 0 < a ∧ TraceDropBound hK g a := by
  refine ⟨Real.log (1 + d * (min d δ / 6)), Real.log_pos (lt_add_of_pos_right _ (by positivity)),
    fun n hn => ?_⟩
  filter_upwards [h n hn] with M hm
  exact (cylinderSpectrumOf hK g K M n).drop_of_strict (by omega) hd hδ hm.1 hm.2

end TFIMCKG
