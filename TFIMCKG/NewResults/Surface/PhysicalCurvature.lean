module

public import TFIMCKG.NewResults.Surface.Physical
import TFIMCKG.NewResults.Surface.Thermal
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Local curvature at infinite circumference

Appendix J.4, pp. 126–128, L5076–5078 and L5109–5131. Divide the
finite-circumference estimate by the circumference, then let it tend
to infinity at each prescribed height. The additive error disappears.
Subtracting any bulk term linear in the height preserves the curvature.
-/

public section
namespace TFIMCKG
open Filter Topology

/-- Equation (J.16). Both the integer scale and the lower constant are
chosen before the bulk normalization and the initial height. -/
theorem critical_thermal_free_limit_curvature_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ p : ℕ → ℝ,
      (∀ h : ℕ, 1 ≤ h →
        Tendsto (fun W : ℕ => thermalCylinderLogZ K g K 0 W h / W) atTop (𝓝 (p h))) ∧
      ∃ (m : ℕ) (c : ℝ), 5 ≤ m ∧ 0 < c ∧ ∀ P : ℝ,
        let α (h : ℕ) := p h - h * P
        ∀ d : ℕ, 1 ≤ d → c / d ≤ α d + α ((2*m+1)*d) - 2 * α ((m+1)*d) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨p, hp, _, _⟩ := thermalCylinderLogZ_div_limit hK hg 0
  obtain ⟨m, c, C, hm, hc, _, hu⟩ := critical_thermal_free_curvature_of_inputs hBG g hg
  refine ⟨p, fun h _ => hp h, m, c, hm, hc, ?_⟩
  intro P α d hd
  have he : Tendsto (fun W : ℕ => C / W) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := he.const_sub (c / d)
  rw [sub_zero] at hl
  have hcyl : c / d ≤ p d + p ((2*m+1)*d) - 2 * p ((m+1)*d) := by
    refine le_of_tendsto_of_tendsto hl
      (((hp d).add (hp ((2*m+1)*d))).sub ((hp ((m+1)*d)).const_mul 2)) ?_
    filter_upwards [eventually_ge_atTop (m*d), eventually_ge_atTop 1] with W hW hW'
    rw [sub_div' (by positivity : (W : ℝ) ≠ 0), div_mul_eq_mul_div,
      ← add_div, ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (hu d W hd hW) (Nat.cast_nonneg W)
  refine hcyl.trans_eq ?_
  dsimp only [α]
  push_cast
  ring

end TFIMCKG
