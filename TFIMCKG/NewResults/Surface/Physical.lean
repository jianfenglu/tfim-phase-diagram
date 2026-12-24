module

public import TFIMCKG.NewResults.Surface.Limit
public import TFIMCKG.NewResults.Surface.Trace
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Normalized traces in the thermal limit

Appendix J.4.1, p. 127, L5082–5094. Subtracting the physical growth
rate cancels the same site correction in the partition and the leading
eigenvalue. Thus the scalar trace in (J.17) is the limit of the normalized
mesh traces. The growth rate is fixed before choosing an aspect bound.
-/

public section
namespace TFIMCKG
open Filter Topology

variable {K g Y p : ℝ} {W h : ℕ}

/-- Convergence of the logarithmic trace remainder at each fixed geometry. -/
theorem thermalCylinderLogZ_excess_tendsto (hK : 0 ≤ K) (hg : 0 < g)
    (hp : Tendsto (fun n : ℕ => thermalCylinderLogZ K g K Y n h / n) atTop (𝓝 p))
    (hW : 1 ≤ W) (S : ∀ M, TransferSpectrum (cylinderTransfer K g Y h M)) :
    Tendsto (fun M => (S M).excess W) atTop (𝓝 (thermalCylinderLogZ K g K Y W h - W * p)) := by
  obtain ⟨q, hq, _, hs⟩ := thermalCylinderLogZ_div_limit hK hg Y
  rw [← tendsto_nhds_unique (hq h) hp]
  refine ((cylinderLogZ_tendsto K g K Y hg W h).sub ((hs h S).const_mul (W : ℝ))).congr
    fun M => ?_
  rw [(S M).cylinderLogZ_eq hW]
  ring

/-- The physical trace factor in (J.17) is independent of the chosen mesh spectra. -/
theorem thermalCylinderLogZ_normalized_trace_tendsto (hK : 0 ≤ K) (hg : 0 < g)
    (hp : Tendsto (fun n : ℕ => thermalCylinderLogZ K g K Y n h / n) atTop (𝓝 p))
    (hW : 1 ≤ W) (S : ∀ M, TransferSpectrum (cylinderTransfer K g Y h M)) :
    Tendsto (fun M => (cylinderTransfer K g Y h M ^ W).trace / (S M).root ^ W)
      atTop (𝓝 (Real.exp (thermalCylinderLogZ K g K Y W h - W * p))) := by
  refine (thermalCylinderLogZ_excess_tendsto hK hg hp hW S).rexp.congr fun M => ?_
  rw [(S M).trace W hW, mul_div_cancel_left₀ _ (pow_ne_zero W (S M).root_pos.ne'),
    TransferSpectrum.excess, Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one
      ((S M).mass_nonneg W))]

/-- The leading term is a lower bound at every positive circumference. -/
theorem mul_limit_le_thermalCylinderLogZ (hK : 0 ≤ K) (hg : 0 < g)
    (hp : Tendsto (fun n : ℕ => thermalCylinderLogZ K g K Y n h / n) atTop (𝓝 p))
    (hW : 1 ≤ W) : W * p ≤ thermalCylinderLogZ K g K Y W h := by
  obtain ⟨q, hq, hl, _⟩ := thermalCylinderLogZ_div_limit hK hg Y
  rw [← tendsto_nhds_unique (hq h) hp]
  exact hl W h hW

/-- Critical free-height normalization and convexity, with a common rate
for all aspect bounds. The log partition here uses the physical TFIM trace. -/
theorem critical_thermal_free_trace_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ p : ℕ → ℝ,
      (∀ h : ℕ, 1 ≤ h →
        Tendsto (fun W : ℕ => thermalCylinderLogZ K g K 0 W h / W) atTop (𝓝 (p h))) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ W h : ℕ, 3 ≤ W → 1 ≤ h → (h : ℝ) / W ≤ A →
        Real.exp (thermalCylinderLogZ K g K 0 W h - W * p h) ≤ C) ∧
      (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + c = b + b → 2 * p b ≤ p a + p c) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨p, hp, _, _⟩ := thermalCylinderLogZ_div_limit hK hg 0
  refine ⟨p, fun h _ => hp h, ?_, fun _ _ _ =>
    thermalCylinderLogZ_free_limit_midpoint hK hg (fun h _ => hp h)⟩
  intro A _
  obtain ⟨C, hC, ht⟩ := critical_mesh_free_trace_of_inputs hBG g hg A
  refine ⟨C, hC, fun W h hW hh hr => ?_⟩
  let S (M : ℕ) := cylinderSpectrumOf hK g 0 M h
  exact le_of_tendsto (thermalCylinderLogZ_normalized_trace_tendsto hK hg (hp h)
    (by omega : 1 ≤ W) S) ((ht W h hW hh hr).mono fun M hM => hM.2 (S M))

end TFIMCKG
