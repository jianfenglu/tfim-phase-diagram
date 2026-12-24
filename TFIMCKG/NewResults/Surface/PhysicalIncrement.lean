module

public import TFIMCKG.NewResults.Surface.PhysicalSurface
public import TFIMCKG.NewResults.Surface.PhysicalCurvature
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Critical free-height pressure increments

Appendix J.4, pp. 126–128, L5069–5078, L5094–5097 and L5131.
The local curvature is bounded above by the drop to the middle height.
The secant estimate controls that drop by a fixed multiple of the first
dyadic drop. Monotonicity gives the same lower bound down to the limit.
-/

public section
namespace TFIMCKG
open Filter Topology

/-- Equations (J.15), (J.16) and (J.18) with one common constant and
the same bulk pressure as on the periodic thermal squares. -/
theorem critical_surface_increment_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (p : ℕ → ℝ) (P t : ℝ),
      (∀ h : ℕ, 1 ≤ h →
        Tendsto (fun W : ℕ => thermalCylinderLogZ K g K 0 W h / W) atTop (𝓝 (p h))) ∧
      Tendsto (fun n : ℕ => thermalCylinderLogZ K g K K n n / (n : ℝ)^2) atTop (𝓝 P) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ)^2 * P ≤ thermalCylinderLogZ K g K K n n) ∧
      let α (h : ℕ) := p h - h * P
      AntitoneOn α (Set.Ici 1) ∧ Tendsto α atTop (𝓝 t) ∧ t ∈ Set.Icc (-K) 0 ∧
      (∀ d j : ℕ, 1 ≤ d → 1 ≤ j →
        α d - α (j*d) ∈ Set.Icc 0 (((j : ℝ) - 1) * (α d - α (2*d)))) ∧
      ∃ (m : ℕ) (c : ℝ), 5 ≤ m ∧ 0 < c ∧ ∀ d : ℕ, 1 ≤ d →
        c / d ≤ α d - α (2*d) ∧ c / d ≤ α d - t ∧
        c / d ≤ α d + α ((2*m+1)*d) - 2 * α ((m+1)*d) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨p, _, P, t, _, hp, _, hP, _, hlo, _, hanti, ht, ht', hsec⟩ :=
    thermalCylinderLogZ_free_surface hK hg
  obtain ⟨q, hq, m, c, hm, hc, hcurv⟩ := critical_thermal_free_limit_curvature_of_inputs hBG g hg
  have he (h : ℕ) (hh : 1 ≤ h) : q h = p h := tendsto_nhds_unique (hq h hh) (hp h)
  refine ⟨p, P, t, fun h _ => hp h, hP, fun n hn => sub_nonneg.mp (hlo n hn).1,
    hanti, ht, ht', hsec, m, c / m, hm, by positivity, fun d hd => ?_⟩
  let α (h : ℕ) := p h - h * P
  have hmid : 1 ≤ (m+1)*d := Nat.mul_pos (Nat.succ_pos m) hd
  have hlast : (m+1)*d ≤ (2*m+1)*d := Nat.mul_le_mul_right d (by omega)
  have hlocal : c / d ≤ α d + α ((2*m+1)*d) - 2 * α ((m+1)*d) := by
    have h := hcurv P d hd
    dsimp only at h
    rw [he d hd, he _ (hmid.trans hlast), he _ hmid] at h
    exact h
  have hs := (hsec d (m+1) hd (Nat.succ_pos m)).2
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hs
  have hh : α ((2*m+1)*d) ≤ α ((m+1)*d) := hanti hmid (hmid.trans hlast) hlast
  have hdbl : c / m / d ≤ α d - α (2*d) := by
    rw [div_right_comm, div_le_iff₀' (by positivity)]
    change α d - α ((m+1)*d) ≤ m * (α d - α (2*d)) at hs
    linarith only [hlocal, hh, hs]
  have hl : t ≤ α (2*d) := by
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (2*d)] with n hn
    have h2 : 1 ≤ 2*d := by omega
    exact hanti h2 (h2.trans hn) hn
  have hcm : c / m ≤ c := div_le_self hc.le (by exact_mod_cast (show 1 ≤ m by omega))
  exact ⟨hdbl, hdbl.trans (sub_le_sub_left hl _),
    (div_le_div_of_nonneg_right hcm (Nat.cast_nonneg d)).trans hlocal⟩

end TFIMCKG
