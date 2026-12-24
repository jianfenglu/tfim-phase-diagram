module

public import TFIMCKG.NewResults.Surface.Physical
import TFIMCKG.NewResults.AspectFree.Bounded
import TFIMCKG.NewResults.Transfer.Extend
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Thermal free traces at opposite aspects

Appendix J.4.2, p. 127, L5101–5105. At large circumference the
nonleading trace is bounded by a geometric series estimate on each
mesh. At heights at least the circumference, winding on a square and
monotonicity under widening give a lower bound on the odd contribution.
Both estimates pass to the same physical trace.
-/

public section
namespace TFIMCKG
open Filter Topology

/-- The nonleading spectral mass converges to the physical trace minus one. -/
theorem thermalCylinderLogZ_mass_tendsto {K g Y p : ℝ} {W h : ℕ} (hK : 0 ≤ K) (hg : 0 < g)
    (hp : Tendsto (fun n : ℕ => thermalCylinderLogZ K g K Y n h / n) atTop (𝓝 p))
    (hW : 1 ≤ W) (S : ∀ M, TransferSpectrum (cylinderTransfer K g Y h M)) :
    Tendsto (fun M => ∑ i, (S M).ratio i ^ W)
      atTop (𝓝 (Real.exp (thermalCylinderLogZ K g K Y W h - W * p) - 1)) := by
  refine ((thermalCylinderLogZ_excess_tendsto hK hg hp hW S).rexp.sub_const 1).congr
    fun M => ?_
  rw [TransferSpectrum.excess, Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one
    ((S M).mass_nonneg W)), add_sub_cancel_left]

private theorem third_pow_div_le_exp {B h : ℕ} (hB : 1 ≤ B) (hh : 1 ≤ h) (W : ℕ) :
    (1 / 3 : ℝ) ^ (W / (h * B)) ≤ 3 * Real.exp (-(Real.log 3 / B) * W / h) := by
  let k := W / (h * B)
  have hu : (W : ℝ) / h / B ≤ (k : ℝ) + 1 := by
    rw [div_div, div_le_iff₀' (by positivity)]
    exact_mod_cast (Nat.lt_mul_div_succ W (Nat.mul_pos hh hB)).le
  have hl := mul_le_mul_of_nonneg_left hu (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  calc
    (1 / 3 : ℝ) ^ k = Real.exp ((k : ℝ) * -Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]
    _ ≤ Real.exp (Real.log 3 + -(Real.log 3 / B) * W / h) := by
      apply Real.exp_le_exp.mpr
      simp only [div_eq_mul_inv] at hl ⊢
      linarith only [hl]
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- Equations (J.19) and (J.20), including the extension from a square to
all taller strips and the upper bound for heights up to three times the
circumference. The lower bound holds for every admissible circumference. -/
theorem critical_thermal_free_tail_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ p : ℕ → ℝ,
      (∀ h : ℕ, 1 ≤ h →
        Tendsto (fun W : ℕ => thermalCylinderLogZ K g K 0 W h / W) atTop (𝓝 (p h))) ∧
      let s (W h : ℕ) := Real.exp (thermalCylinderLogZ K g K 0 W h - W * p h)
      ∃ b c C η D : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧ 0 < η ∧ 0 < D ∧
        (∀ W h : ℕ, 1 ≤ h → b * h ≤ W → s W h - 1 ∈ Set.Icc 0 (C * Real.exp (-c * W / h))) ∧
        (∀ W h : ℕ, 3 ≤ W → W ≤ h → 1 + η ≤ s W h) ∧
        (∀ W h : ℕ, 3 ≤ W → W ≤ h → h ≤ 3 * W → s W h ≤ D) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨p, hp, ht, _⟩ := critical_thermal_free_trace_of_inputs hBG g hg
  obtain ⟨D, hD, hu⟩ := ht 3 (by norm_num)
  obtain ⟨B, hB, htail⟩ := critical_free_tail hBG g hg
  obtain ⟨δ, hδ, hwind⟩ := critical_free_winding_of_inputs hBG g hg 1
  have hB' : 1 ≤ B := by omega
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  refine ⟨p, hp, ?_⟩
  intro s
  refine ⟨B, Real.log 3 / B, 3, δ / 2, D, by positivity, by positivity, by norm_num,
    half_pos hδ, hD, ?_, ?_, ?_⟩
  · intro W h hh hW
    have hw : h * B ≤ W := by
      rw [Nat.mul_comm]
      exact_mod_cast hW
    have hpos : 1 ≤ W := (Nat.mul_pos hh hB').trans_le hw
    have hk : 1 ≤ W / (h * B) := Nat.div_pos hw (Nat.mul_pos hh hB')
    let S (M : ℕ) := cylinderSpectrumOf hK g 0 M h
    have hm := thermalCylinderLogZ_mass_tendsto hK hg (hp h hh) hpos S
    refine ⟨ge_of_tendsto' hm (fun M => (S M).mass_nonneg W), ?_⟩
    refine (le_of_tendsto hm ?_).trans (third_pow_div_le_exp hB' hh W)
    filter_upwards [htail h hh] with M hM
    exact (hM (S M) _ W hk (Nat.mul_div_le W (h * B))).1
  · intro W h hW hh
    have hpos : 1 ≤ W := by omega
    let S (M : ℕ) := cylinderSpectrumOf hK g 0 M h
    have hlow : δ / 2 ≤ s W h - 1 := by
      refine ge_of_tendsto (thermalCylinderLogZ_mass_tendsto hK hg (hp h (hpos.trans hh))
        hpos S) ?_
      filter_upwards [(hwind W W hpos hpos (by omega) (by omega)).1] with M hM
      have hw := hM.trans (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
        (seamLoss_free_mono hK hg M W hh))) 1)
      linarith only [hw.trans ((S M).twist_le_odd hpos), (S M).oddMass_le hpos]
    linarith only [hlow]
  · intro W h hW hh h3
    apply hu W h hW (by omega)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h3

end TFIMCKG
