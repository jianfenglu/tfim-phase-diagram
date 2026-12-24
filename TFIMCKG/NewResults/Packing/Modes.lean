module

public import TFIMCKG.NewResults.Packing.Free
public import TFIMCKG.NewResults.Packing.Power
public import TFIMCKG.NewResults.Winding.Critical
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# A uniform transfer gap with free sides

Appendix J.1, L4839–4854. The threshold in the mesh may depend on
the spatial width. Once that threshold is met, all longer transfer
powers and both nonnegative face fields are covered at the same time.
-/

public section
namespace TFIMCKG
open Filter

variable {K g C a r : ℝ} {M w n m B : ℕ}

theorem seamLoss_free_le_div (hK : 0 ≤ K) (hg : 0 < g) (hm : 1 ≤ m) (hp : w*m ≤ n)
    (hs : seamLoss K g K M n n ≤ C) :
    seamLoss K g 0 M w n ≤ C / m := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (seamLoss_free_pack hK hg M w n m hp).trans hs

/-- One square bound for each fixed width gives the same packing
factor B across widths. The mesh need only work at side length wB. -/
theorem critical_free_packing (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ w : ℕ, 1 ≤ w → ∀ᶠ M in atTop,
      seamLoss (tfimThermalCriticalCoupling g) g 0 M w (w*B) ≤ Real.log (4/3) := by
  obtain ⟨C,hC,hs⟩ := critical_square_estimates hBG g hg
  have hl : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  obtain ⟨b,hb⟩ := exists_nat_gt (C / Real.log (4/3))
  let B := max 3 b
  have hB : 3 ≤ B := le_max_left _ _
  have he : C / B ≤ Real.log (4/3) := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ hl).mp hb).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 3 b) hl.le)
  refine ⟨B,hB,fun w hw => ?_⟩
  have hn : 3 ≤ w*B := hB.trans (Nat.le_mul_of_pos_left _ hw)
  filter_upwards [hs (w*B)] with M hM
  exact (seamLoss_free_le_div (tfim_thermalCriticalCoupling_pos hg.le).le hg
    (by omega : 1 ≤ B) le_rfl (hM _ hn le_rfl).2).trans he

theorem TransferSpectrum.free_field_powers
    (S : TransferSpectrum (openKernel (rowEnergy (w := w) (M := M) K g a r) (columnPair K)))
    (hK : 0 ≤ K) (hg : 0 < g) (ha : 0 ≤ a) (hr : 0 ≤ r) (hw : 1 ≤ w) (hB : 1 ≤ B)
    (hs : seamLoss K g 0 M w (w*B) ≤ Real.log (4/3)) :
    (∀ i, S.ratio i ^ w ≤ 1 - (2/3) / B) ∧
    ∀ k n : ℕ, 1 ≤ k → w*B*k ≤ n → (∑ i, S.ratio i ^ n) ≤ (1/3:ℝ)^k := by
  have hm : (∑ i, S.ratio i ^ (w*B)) ≤ 1/3 := by
    apply S.mass_le_of_excess _ (by norm_num)
    rw [show (1:ℝ)+1/3 = 4/3 by norm_num]
    exact (S.field_excess_le hK hg ha hr (Nat.mul_pos hw hB)).trans hs
  refine ⟨fun i => ?_,fun _ _ hk hn => S.mass_power_le hm hk hn⟩
  rw [show (2:ℝ)/3 = 1-1/3 by norm_num]
  exact S.ratio_at_scale hm hB i

theorem TransferSpectrum.free_powers (S : TransferSpectrum (cylinderTransfer K g 0 w M))
    (hK : 0 ≤ K) (hg : 0 < g) (hw : 1 ≤ w) (hB : 1 ≤ B)
    (hs : seamLoss K g 0 M w (w*B) ≤ Real.log (4/3)) :
    (∀ i, S.ratio i ^ w ≤ 1 - (2/3) / B) ∧
    ∀ k n : ℕ, 1 ≤ k → w*B*k ≤ n → (∑ i, S.ratio i ^ n) ≤ (1/3:ℝ)^k := by
  have he : (rowEnergy K g 0 0 : RodColumn w M → ℝ) = columnEnergy K g 0 := by
    funext x
    simp [rowEnergy]
  have h := TransferSpectrum.free_field_powers (M := M) (K := K) (g := g) (w := w)
    (B := B) (a := 0) (r := 0)
  rw [he] at h
  exact h S hK hg le_rfl le_rfl hw hB hs

theorem critical_free_field_gap (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ B : ℕ, 3 ≤ B ∧ ∀ w : ℕ, 1 ≤ w → ∀ᶠ M in atTop, ∀ a r : ℝ, 0 ≤ a → 0 ≤ r →
      ∀ S : TransferSpectrum (openKernel (rowEnergy (w := w) (M := M) K g a r) (columnPair K)),
        (∀ i, S.ratio i ^ w ≤ 1 - (2/3) / B) ∧
        ∀ k n : ℕ, 1 ≤ k → w*B*k ≤ n → (∑ i, S.ratio i ^ n) ≤ (1/3:ℝ)^k := by
  intro K
  obtain ⟨B,hB,h⟩ := critical_free_packing hBG g hg
  refine ⟨B,hB,fun w hw => ?_⟩
  filter_upwards [h w hw] with M hm
  exact fun _ _ ha hr S => S.free_field_powers (tfim_thermalCriticalCoupling_pos hg.le).le
    hg ha hr hw (by omega) hm

end TFIMCKG
