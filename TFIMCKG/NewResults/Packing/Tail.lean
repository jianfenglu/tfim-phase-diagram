module

public import TFIMCKG.NewResults.Packing.Modes
public import TFIMCKG.NewResults.Packing.Flip
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Spin reversal in a long open strip

Appendix J.1.2, p. 118, L4846–4854. The calibrated block has total
nonleading mass at most 1/3 and odd mass at most 1/6. Use powers of
the odd sector for the improved exponential rate in the twist.
-/

public section
namespace TFIMCKG
open Filter

variable {K g Y : ℝ} {w M n B k : ℕ}

theorem TransferSpectrum.twist_le_odd (S : TransferSpectrum (cylinderTransfer K g Y w M))
    (hn : 1 ≤ n) :
    1 - Real.exp (-seamLoss K g Y M w n) ≤ 2 * S.oddMass (reverseColumn w M) n := by
  have hp := S.oddMass_nonneg (reverseColumn_involutive w M)
    (cylinderTransfer_power_reverse K g Y) n
  apply (mul_le_mul_iff_left₀ (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg n))).mp
  calc
    _ = 2 * S.oddMass (reverseColumn w M) n := by rw [S.oddMass_eq hn]; ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (S.mass_nonneg n))

theorem TransferSpectrum.oddMass_le (S : TransferSpectrum (cylinderTransfer K g Y w M))
    (hn : 1 ≤ n) :
    S.oddMass (reverseColumn w M) n ≤ ∑ i, S.ratio i ^ n := by
  let T := cylinderTransfer K g Y w M
  let P := reverseColumn w M
  have hp := S.root_pos
  have hrev := cylinderTransfer_power_reverse K g Y (h := w) (M := M)
  have he (x) : 2 * S.root^n * S.vec x ^ 2 ≤ (T^n) x x + (T^n) x (P x) := by
    have hv : S.vec (P x) = S.vec x := S.vec_eq_of_diag (fun m => hrev m x x)
    have hpos : 0 ≤ ∑ i, (S.mode i x + S.mode i (P x))^2 * S.ratio i ^ n :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg (S.ratio_mem i).1 _)
    have heq : (T^n) (P x) (P x) = (T^n) x x := hrev n x x
    unfold T at heq ⊢
    rw [S.power,S.power,hv] at heq ⊢
    simp only [pow_two, add_mul, mul_add, Finset.sum_add_distrib] at hpos
    simp only [mul_comm (S.mode _ (P x)) (S.mode _ x)] at hpos
    linarith only [heq,mul_nonneg (pow_nonneg hp.le n) hpos]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun x _ => he x
  rw [← Finset.mul_sum,S.unit,mul_one,Finset.sum_add_distrib] at ht
  unfold oddMass
  rw [div_le_iff₀ (by positivity)]
  change 2 * S.root ^ n ≤ (T^n).trace + ∑ x, (T^n) x (P x) at ht
  unfold T P at ht
  linarith only [ht, S.trace n hn]

theorem TransferSpectrum.free_odd_block (S : TransferSpectrum (cylinderTransfer K g 0 w M))
    (hK : 0 ≤ K) (hg : 0 < g) (hn : 1 ≤ n)
    (hs : seamLoss K g 0 M w n ≤ Real.log (4/3)) :
    S.oddMass (reverseColumn w M) n ≤ 1/6 := by
  have ht := (S.free_excess_le hK hg hn).trans hs
  have hz : (∑ i, S.ratio i ^ n) ≤ 1/3 :=
    S.mass_le_of_excess (by rw [show (1:ℝ)+1/3 = 4/3 by norm_num]; exact ht) (by norm_num)
  have hu := Real.exp_le_exp.mpr (neg_le_neg hs)
  rw [Real.exp_neg (Real.log _), Real.exp_log (by norm_num : (0:ℝ) < 4/3)] at hu
  rw [S.oddMass_eq hn]
  have h := mul_le_mul_of_nonneg_right (sub_le_sub_left hu 1)
    (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg n)).le
  linarith only [h,hz]

theorem TransferSpectrum.free_odd_powers (S : TransferSpectrum (cylinderTransfer K g 0 w M))
    (hK : 0 ≤ K) (hg : 0 < g) (hw : 1 ≤ w) (hB : 1 ≤ B)
    (hs : seamLoss K g 0 M w (w*B) ≤ Real.log (4/3))
    (hk : 1 ≤ k) (hn : w*B*k ≤ n) :
    S.oddMass (reverseColumn w M) n ≤ (1/6:ℝ)^k ∧
      1 - Real.exp (-seamLoss K g 0 M w n) ≤ 2 * (1/6:ℝ)^k := by
  have hp := reverseColumn_involutive w M
  have ht := cylinderTransfer_power_reverse K g 0 (M := M) (h := w)
  have h₁ := (S.oddMass_power_le hp ht (Nat.mul_pos hw hB) hk hn).trans
    (pow_le_pow_left₀ (S.oddMass_nonneg hp ht _) (S.free_odd_block hK hg (Nat.mul_pos hw hB) hs) k)
  exact ⟨h₁,(S.twist_le_odd ((Nat.mul_pos (Nat.mul_pos hw hB) hk).trans_le hn)).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num))⟩

/-- The three conclusions of (J.2), on the same mesh. -/
theorem critical_free_tail (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ B : ℕ, 3 ≤ B ∧ ∀ w : ℕ, 1 ≤ w → ∀ᶠ M in atTop,
      ∀ S : TransferSpectrum (cylinderTransfer K g 0 w M),
        ∀ k n : ℕ, 1 ≤ k → w*B*k ≤ n →
          (∑ i, S.ratio i ^ n) ≤ (1/3:ℝ)^k ∧
          S.oddMass (reverseColumn w M) n ≤ (1/6:ℝ)^k ∧
          1 - Real.exp (-seamLoss K g 0 M w n) ≤ 2 * (1/6:ℝ)^k := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨B,hB,h⟩ := critical_free_packing hBG g hg
  refine ⟨B,hB,fun w hw => ?_⟩
  filter_upwards [h w hw] with M hm
  exact fun S k n hk hn => ⟨(S.free_powers hK hg hw (by omega) hm).2 k n hk hn,
    S.free_odd_powers hK hg hw (by omega) hm hk hn⟩

end TFIMCKG
