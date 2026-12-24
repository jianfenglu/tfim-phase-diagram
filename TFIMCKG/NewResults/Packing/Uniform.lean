module

public import TFIMCKG.NewResults.Packing.Tail
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# One free packing factor for a bounded interval of transverse fields

Appendix J.1.2, p. 118. The width and the field may affect the
mesh cutoff. The same integer B works for the entire interval, for
all positive widths, and with arbitrary nonnegative face fields.
-/

public section
namespace TFIMCKG
open Filter

theorem critical_uniform_square_estimates (hBG : DisorderedBGPoissonFreeSharpness)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ G → ∀ L, ∀ᶠ M in atTop,
      SquareEstimates (tfimThermalCriticalCoupling g) g M L C := by
  obtain ⟨C,hC,h⟩ := exists_uniform_squareDefect hG
  refine ⟨C+2, by positivity, fun g hg hG' => ?_⟩
  have hp : SquarePressureBound (tfimThermalCriticalCoupling g) g C :=
    fun k hk _ L hL => Eventually.of_forall fun M => (h g hg hG' k hk M L (by omega)).2
  exact hp.critical hBG hC hg

theorem critical_uniform_free_packing (hBG : DisorderedBGPoissonFreeSharpness)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ g : ℝ, 0 < g → g ≤ G → ∀ w : ℕ, 1 ≤ w → ∀ᶠ M in atTop,
      seamLoss (tfimThermalCriticalCoupling g) g 0 M w (w*B) ≤ Real.log (4/3) := by
  obtain ⟨C,hC,h⟩ := critical_uniform_square_estimates hBG hG
  have hl : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  obtain ⟨b,hb⟩ := exists_nat_gt (C / Real.log (4/3) + 3)
  have hb' : 3 ≤ b := by exact_mod_cast (show (3:ℝ) ≤ b by linarith [div_pos hC hl])
  have he : C / b ≤ Real.log (4/3) := by
    rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hl]
    linarith only [hb]
  refine ⟨b,hb',fun g hg hg' w hw => ?_⟩
  have hn : 3 ≤ w*b := hb'.trans (Nat.le_mul_of_pos_left _ hw)
  filter_upwards [h g hg hg' (w*b)] with M hM
  exact (seamLoss_free_le_div (tfim_thermalCriticalCoupling_pos hg.le).le hg
    (by omega : 1 ≤ b) le_rfl (hM _ hn le_rfl).2).trans he

theorem critical_uniform_free_tail (hBG : DisorderedBGPoissonFreeSharpness)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ g : ℝ, 0 < g → g ≤ G → ∀ w : ℕ, 1 ≤ w → ∀ᶠ M in atTop,
      let K := tfimThermalCriticalCoupling g
      (∀ a r : ℝ, 0 ≤ a → 0 ≤ r →
        ∀ S : TransferSpectrum (openKernel (rowEnergy (w := w) (M := M) K g a r) (columnPair K)),
          (∀ i, S.ratio i ^ w ≤ Real.exp (-Real.log 3 / B)) ∧
          ∀ k n : ℕ, 1 ≤ k → w*B*k ≤ n → (∑ i, S.ratio i ^ n) ≤ (1/3:ℝ)^k) ∧
      (∀ S : TransferSpectrum (cylinderTransfer K g 0 w M),
        ∀ k n : ℕ, 1 ≤ k → w*B*k ≤ n →
          S.oddMass (reverseColumn w M) n ≤ (1/6:ℝ)^k ∧
          1 - Real.exp (-seamLoss K g 0 M w n) ≤ 2 * (1/6:ℝ)^k) := by
  obtain ⟨B,hB,h⟩ := critical_uniform_free_packing hBG hG
  refine ⟨B,hB,fun g hg hg' w hw => ?_⟩
  have hK := (tfim_thermalCriticalCoupling_pos hg.le).le
  filter_upwards [h g hg hg' w hw] with M hm
  refine ⟨fun a r ha hr S => ?_, fun S _ _ hk hn =>
    S.free_odd_powers hK hg hw (by omega) hm hk hn⟩
  have ht := (S.free_field_powers hK hg ha hr hw (by omega) hm).2
  refine ⟨fun i => ?_,ht⟩
  apply (pow_le_pow_iff_left₀ (pow_nonneg (S.ratio_mem i).1 _) (Real.exp_pos _).le
    (by omega : B ≠ 0)).mp
  rw [← pow_mul,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (B:ℝ) ≠ 0),
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 3),← one_div]
  simpa only [pow_one] using (S.ratio_pow_le_mass (w*B) i).trans
    (ht 1 _ le_rfl (by rw [Nat.mul_one]))

end TFIMCKG
