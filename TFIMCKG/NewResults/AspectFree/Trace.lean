module

public import TFIMCKG.NewResults.Winding.Critical
import TFIMCKG.NewResults.Packing.Power
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Free transverse traces at bounded aspect

Appendix J.3.6, p. 126, L5048–5053. The square estimates apply at both
the height and its rounded-up half once the height is at least five.
For narrow strips we widen to a square before restoring the wrap.
-/

public section
namespace TFIMCKG
open Filter

/-- Log cost of the height twist under a bound on the width-to-height ratio. -/
theorem SquareEstimates.seamLoss_free_le_aspect {K g C : ℝ} {M h w A : ℕ}
    (hs : SquareEstimates K g M h C) (hK : 0 ≤ K) (hg : 0 < g) (hC : 0 ≤ C)
    (hh : 5 ≤ h) (hw : w ≤ A * h) :
    seamLoss K g 0 M w h ≤ 9 * C * (1 + A) := by
  have ht := (hs h (by omega) le_rfl).2
  rcases le_total w h with hwh | hhw
  · refine ((seamLoss_free_mono hK hg M h hwh).trans
      ((seamLoss_free_le hK hg M h h).trans ht)).trans ?_
    linarith only [hC, mul_nonneg hC (Nat.cast_nonneg A)]
  · have hd := (hs ((h+1)/2) (by omega) (by omega)).1
    have hr : (w : ℝ) / h ≤ A := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hw
    exact (seamLoss_free_le hK hg M w h).trans
      ((seamLoss_periodic_long hK hg hC (by omega) hhw hd ht).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right hr _) (by positivity)))

/-- The normalized free trace is bounded uniformly in both spatial sizes
and the choice of spectrum. The mesh threshold may depend on the height. -/
theorem critical_free_trace_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (A : ℕ) :
    let K := tfimThermalCriticalCoupling g
    ∃ C : ℝ, 0 < C ∧ ∀ w h : ℕ, 5 ≤ h → w ≤ A * h →
      ∀ᶠ M in atTop, ∀ S : TransferSpectrum (cylinderTransfer K g 0 w M),
        1 + ∑ i, S.ratio i ^ h ≤ C := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨C, hC, hs⟩ := critical_square_estimates hBG g hg
  refine ⟨Real.exp (9 * C * (1 + A)), Real.exp_pos _, fun w h hh hw => ?_⟩
  filter_upwards [hs h] with M hM
  intro S
  exact Real.le_exp_of_log_le ((S.free_excess_le hK hg (by omega : 1 ≤ h)).trans
    (hM.seamLoss_free_le_aspect hK hg hC.le hh hw))

end TFIMCKG
