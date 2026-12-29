module

public import TFIMCKG.Unconditional.Plus.Square
public import TFIMCKG.OrderedBGWiredPlusRegistration

/-!
# The plus-wall order parameter

For the lower bound we first take the outer volume to infinity at fixed
positive field. For the upper bound we choose a small positive field, then
a large test square that makes the perimeter error negligible. Every
sufficiently large ambient box contains all the translates we need.
-/

public section
namespace TFIMCKG
open Filter
open scoped NNReal Topology

namespace Plus

theorem center_tendsto {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) :
    Tendsto (fun R => boxMean R K g 0 K (criticalBoxCenter R)) atTop
      (𝓝 (tfimThermalMagnetization K g)) := by
  obtain ⟨Q, hQ, hQ₀⟩ := tfimThermalMagnetization_limit hK hg.le
  have lower (r : ℕ) : tfimThermalMagnetization K g ≤ boxMean r K g 0 K (criticalBoxCenter r) := by
    refine le_of_tendsto_of_tendsto hQ₀
      ((continuous_boxMean r K g K _).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    apply le_of_tendsto (hQ v hv)
    filter_upwards [eventually_gt_atTop (2*r)] with R hR
    exact thermal_le_box hR hK hg hv
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun r => ha.trans_le (lower r), ?_⟩
  intro b hb
  obtain ⟨v, hv, hb'⟩ :=
    (Eventually.and (self_mem_nhdsWithin : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v)
      (hQ₀.eventually_lt_const hb)).exists
  have ht : Tendsto (fun r : ℕ => r+r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_add_right r r) tendsto_id
  have hfar : Tendsto (fun r : ℕ => 2*(r:ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro r
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have herr : Tendsto (fun r : ℕ => (4*K/v)/(2*(r:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfar
  have hh := ((hQ v hv).comp ht).add herr
  rw [add_zero] at hh
  obtain ⟨r, hr⟩ := (hh.eventually_lt_const hb').exists
  filter_upwards [eventually_gt_atTop (2*r)] with R hR
  exact (large_le hR hK hg hv).trans_lt hr

end Plus

/-- The finite plus-ghost mean converges to the one-sided thermal
magnetization for all nonnegative couplings at positive transverse field. -/
theorem orderedBGFinitePlusGhostMean_tendsto (g : ℝ≥0) (hg : 0 < (g : ℝ))
    (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun R => orderedBGFinitePlusGhostMean R K g) atTop
      (𝓝 (tfimThermalMagnetization K (g : ℝ))) := by
  refine (Plus.center_tendsto hK hg).congr fun R => ?_
  exact Plus.boxMean_zero_bulk R K g K hg (criticalBoxCenter R)

end TFIMCKG
