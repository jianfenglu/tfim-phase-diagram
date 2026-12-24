module

public import TFIMCKG.NewResults.Thermal.Defect
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Free transverse sides in the thermal trace

Appendix J.1, L4839–4855. A single constant governs the whole
field interval. The spatial partition ratios have finite-volume
quantum limits, with the transverse seam deleted in both traces.
-/

public section
namespace TFIMCKG
open Filter

variable {K g : ℝ} {n w : ℕ}

theorem thermalSeamLoss_free_pack (hK : 0 ≤ K) (hg : 0 < g) (w n m : ℕ)
    (hp : w*m ≤ n) :
    m * thermalSeamLoss K g 0 w n ≤ thermalSeamLoss K g K n n :=
  le_of_tendsto_of_tendsto' ((seamLoss_tendsto K g 0 hg w n).const_mul (m:ℝ))
    (seamLoss_tendsto K g K hg n n) fun M => seamLoss_free_pack hK hg M w n m hp

theorem thermalSeamLoss_free_cover (hK : 0 ≤ K) (hg : 0 < g) (w : ℕ) (hn : 1 ≤ n) :
    Real.exp (-thermalSeamLoss K g 0 w n) ≤
      Real.exp (thermalCylinderLogZ K g K 0 (n+n) w) /
        Real.exp (thermalCylinderLogZ K g K 0 n w)^2 := by
  rw [sq,← Real.exp_add,← Real.exp_sub,← two_mul (thermalCylinderLogZ K g K 0 n w),Real.exp_le_exp]
  refine le_of_tendsto_of_tendsto' (seamLoss_tendsto K g 0 hg w n).neg
    (cylinderLogZ_double_tendsto K g K 0 hg n w) fun M => ?_
  have he : (rowEnergy K g 0 0 : RodColumn w M → ℝ) = columnEnergy K g 0 := by
    funext x
    simp [rowEnergy]
  have hc := row_cover_le_seamLoss hK hg hn M w le_rfl le_rfl
  simp only [he] at hc
  change 2 * Real.log (cylinderTransfer K g 0 w M ^ n).trace -
    Real.log (cylinderTransfer K g 0 w M ^ (n+n)).trace ≤ _ at hc
  rw [← cylinderLogZ_eq_log_trace hn,← cylinderLogZ_eq_log_trace (by omega : 1 ≤ n+n)] at hc
  linarith only [hc]

/-- The floor and all four inequalities in (J.1). -/
theorem critical_thermal_free_packing_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ g : ℝ, 0 < g → g ≤ G → ∀ n w : ℕ,
      3 ≤ n → 1 ≤ w → w ≤ n →
      let K := tfimThermalCriticalCoupling g
      let D := Real.exp (-thermalSeamLoss K g 0 w n)
      let C := -Real.log c
      let m := n/w
      c ≤ Real.exp (-thermalSeamLoss K g K n n) ∧
      Real.exp (-thermalSeamLoss K g K n n) ≤ D^m ∧
      Real.exp (-C/m) ≤ D ∧ 1-D ≤ C/m := by
  obtain ⟨C,hC,h⟩ := exists_uniform_thermalSeamLoss_of_inputs hBG hG
  refine ⟨Real.exp (-C),Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hC.le),
    fun g hg hgG n w hn hw hwn => ?_⟩
  have hk := (tfim_thermalCriticalCoupling_pos hg.le).le
  have hs := (h g hg.le hgG _ hk le_rfl n hn).2
  have hp := thermalSeamLoss_free_pack hk hg w n (n/w) (Nat.mul_div_le _ _)
  have hm : 1 ≤ n/w := Nat.div_pos hwn hw
  have hu := (le_div_iff₀' (by positivity : (0:ℝ) < (n/w : ℕ))).mpr (hp.trans hs)
  dsimp only
  simp only [Real.log_exp,neg_neg]
  refine ⟨Real.exp_le_exp.mpr (neg_le_neg hs),?_,?_,?_⟩
  · rw [← Real.exp_nat_mul,mul_neg,Real.exp_le_exp,neg_le_neg_iff]
    exact hp
  · rw [Real.exp_le_exp,neg_div,neg_le_neg_iff]
    exact hu
  · linarith only [Real.add_one_le_exp (-thermalSeamLoss (tfimThermalCriticalCoupling g) g 0 w n),hu]

theorem critical_thermal_free_decay_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ g : ℝ, 0 < g → g ≤ G → ∀ w k n : ℕ,
      1 ≤ w → 1 ≤ k → w*B*k ≤ n →
      1 - Real.exp (-thermalSeamLoss (tfimThermalCriticalCoupling g) g 0 w n) ≤
        2 * (1/6:ℝ)^k := by
  obtain ⟨B,hB,h⟩ := critical_uniform_free_tail hBG hG
  refine ⟨B,hB,fun g hg hgG w k n hw hk hn => ?_⟩
  have hK := (tfim_thermalCriticalCoupling_pos hg.le).le
  refine le_of_tendsto ((seamLoss_tendsto _ g 0 hg w n).neg.rexp.const_sub 1) ?_
  filter_upwards [h g hg hgG w hw] with M hM
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g 0 w M
  exact (hM.2 S k n hk hn).2

end TFIMCKG
