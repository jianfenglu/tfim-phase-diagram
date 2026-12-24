module

public import TFIMCKG.NewResults.Plateau.Telescope

/-!
# Suppression of the transverse twist

Appendix I.7.3, p. 117, L4807–4815. The unsigned transverse double
cover controls the signed trace at every length. On long rectangles
the remainder at doubled height costs at most the square seam loss.
The same comparison in the length limit bounds the signed Perron root.
-/

public noncomputable section
namespace TFIMCKG

open Filter

variable {K g C : ℝ} {M n h : ℕ}

theorem coverLoss_eq_pressureDrop (hK : 0 ≤ K) (g : ℝ) (M h : ℕ) (hn : 1 ≤ n) :
    coverLoss K g M n h = n * pressureDrop hK g M h +
      2 * (cylinderSpectrumOf hK g K M h).excess n -
        (cylinderSpectrumOf hK g K M (h+h)).excess n := by
  rw [coverLoss,cylinderLogZ_eq_rate hK g M h hn,cylinderLogZ_eq_rate hK g M (h+h) hn,
    pressureDrop]
  ring

private theorem coverLoss_lower (hK : 0 ≤ K) (hn : 1 ≤ n)
    (he : (cylinderSpectrumOf hK g K M (h+h)).excess n ≤ C) :
    n * pressureDrop hK g M h - C ≤ coverLoss K g M n h := by
  rw [coverLoss_eq_pressureDrop hK g M h hn]
  linarith only [he,(cylinderSpectrumOf hK g K M h).excess_nonneg n]

/-- At length at least twice the height only the doubled square is needed. -/
theorem pressureDrop_le_coverLoss (hK : 0 ≤ K) (hg : 0 < g) (hn : h+h ≤ n)
    (ht : seamLoss K g K M (h+h) (h+h) ≤ C) :
    n * pressureDrop hK g M h - C ≤ coverLoss K g M n h := by
  by_cases hh : 1 ≤ h+h
  · let S := cylinderSpectrumOf hK g K M (h+h)
    exact coverLoss_lower hK (hh.trans hn)
      ((S.excess_antitone hn).trans ((S.excess_le_seamLoss hK hg hh).trans ht))
  · have hc := (seamLoss_nonneg hK hg hK M _ _).trans ht
    have hz : h = 0 := by omega
    simp [hz,pressureDrop,cylinderRate_zero,coverLoss,cylinderLogZ,fieldLogZ,
      disorderedIsingWeight,fkSpinWeight,hc]

/-- The bounded aspect trace comparison also gives a bound starting at
one square length, at the cost of the additional square defect. -/
theorem pressureDrop_le_coverLoss_of_square (hK : 0 ≤ K) (hg : 0 < g) (hC : 0 ≤ C)
    (hh : 1 ≤ h) (hn : h ≤ n) (hd : squareDefect K g M h ≤ C)
    (ht : seamLoss K g K M (h+h) (h+h) ≤ C) :
    n * pressureDrop hK g M h - 2*C ≤ coverLoss K g M n h := by
  let S := cylinderSpectrumOf hK g K M (h+h)
  exact coverLoss_lower hK (hh.trans hn) ((S.excess_antitone hn).trans
    (S.excess_le_of_square hK hg hC hh (by omega) le_rfl hd ht))

/-- The leading growth of any transfer with negative transverse seam
is suppressed by the full unsigned pressure loss. -/
theorem signedRoot_add_pressureDrop_le (hK : 0 ≤ K) (hg : 0 < g) (hh : 1 ≤ h)
    (P : TransferSpectrum (cylinderTransfer K g (-K) h M)) :
    Real.log P.root + pressureDrop hK g M h ≤ cylinderRate hK g M h := by
  rw [add_comm,← le_sub_iff_add_le,pressureDrop]
  have ht := cylinderLogZ_div_tendsto_rate hK g M h
  refine le_of_tendsto_of_tendsto'
    ((ht.const_mul 2).sub (cylinderLogZ_div_tendsto_rate hK g M (h+h)))
    (ht.sub P.cylinderLogZ_div_tendsto) ?_
  intro w
  rw [← mul_div_assoc,← sub_div,← sub_div]
  exact div_le_div_of_nonneg_right (cylinderLogZ_twist_le_double hK hg M w hh)
    (Nat.cast_nonneg w)

/-- At each fixed height the same mesh threshold works for every
longitudinal length at least that height. -/
theorem exists_transverse_suppression (hK : 0 ≤ K) (hg : 0 < g) {a : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hd : TraceDropBound hK g a)
    (hs : ∀ L, ∀ᶠ M in atTop, SquareEstimates K g M L C) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℕ, 3 ≤ h → ∀ᶠ M in atTop, ∀ n : ℕ, h ≤ n →
      Real.exp (-seamLoss K g K M n h) ≤ Real.exp (-coverLoss K g M n h) ∧
      Real.exp (-coverLoss K g M n h) ≤ Real.exp (2*C) * Real.exp (-c * (n / (h:ℝ))) := by
  obtain ⟨c,_,hc,_,hb⟩ := exists_pressureDrop_bounds hK hg ha hC hd hs
  refine ⟨c,hc,fun h hh => ?_⟩
  filter_upwards [hb h hh,hs (h+h)] with M hM hS
  intro n hn
  have hp : 1 ≤ h := by omega
  refine ⟨Real.exp_le_exp.mpr (neg_le_neg (cylinderLogZ_twist_le_double hK hg M n hp)),?_⟩
  have hl := pressureDrop_le_coverLoss_of_square hK hg hC.le hp hn
    (hS h hh (by omega)).1 (hS (h+h) (by omega) le_rfl).2
  have he := mul_le_mul_of_nonneg_right hM.1
    (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg h) : (0:ℝ) ≤ n / (h:ℝ))
  rw [mul_comm (h:ℝ),mul_assoc,mul_div_cancel₀ _ (by positivity : (h:ℝ) ≠ 0)] at he
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [he,hl]

end TFIMCKG
