module

public import TFIMCKG.NewResults.Surface.PhysicalIncrement
public import TFIMCKG.NewResults.Surface.Physical
public import TFIMCKG.NewResults.Surface.Thermal

/-!
# Seam interaction through the free pressure correction

Appendix J.8.2, L5300–5303. All positive separations up to half the
side are allowed. The pressure here is the limit along thermal squares.
Subtracting a constant per site changes neither the free correction
nor the seam interaction.
-/

public noncomputable section
namespace TFIMCKG
open Filter Topology

/-- The full inequality chain in (J.33), with a uniform additive
constant from the normalized free-height square trace. -/
theorem critical_surface_seam_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (p : ℕ → ℝ) (P c C : ℝ), 0 < c ∧ 0 < C ∧
      (∀ h : ℕ, 1 ≤ h →
        Tendsto (fun W : ℕ => thermalCylinderLogZ K g K 0 W h / W) atTop (𝓝 (p h))) ∧
      Tendsto (fun n : ℕ => thermalCylinderLogZ K g K K n n / (n : ℝ)^2) atTop (𝓝 P) ∧
      let α (h : ℕ) := p h - h * P
      ∀ L d : ℕ, 3 ≤ L → 1 ≤ d → 2*d ≤ L →
        c * L / d - C ≤ L * (α d - α L) - C ∧
        L * (α d - α L) - C ≤ thermalSeamDeletionInteraction K g L d := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨p,P,_,hp,hP,hlo,hanti,_,_,_,_,c,_,hc,hinc⟩ :=
    critical_surface_increment_of_inputs hBG g hg
  obtain ⟨q,hq,htrace,_⟩ := critical_thermal_free_trace_of_inputs hBG g hg
  obtain ⟨D,_,hD⟩ := htrace 1 zero_lt_one
  refine ⟨p,P,c,2*(|Real.log D|+1),hc,by positivity,hp,hP,?_⟩
  intro α L d hL hd hdl
  have hl : 1 ≤ L := by omega
  have hd' : 1 ≤ L-d := by omega
  have h₁ : α L ≤ α (2*d) := hanti (by change 1 ≤ _; omega) hl hdl
  have h₂ : α L ≤ α (L-d) := hanti hd' hl (Nat.sub_le L d)
  constructor
  · refine sub_le_sub ?_ le_rfl
    rw [mul_comm c, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hinc d hd).1.trans (sub_le_sub_left h₁ _)) (Nat.cast_nonneg _)
  have hs := hD L L hL hl (by rw [div_self (by positivity)])
  rw [tendsto_nhds_unique (hq L hl) (hp L hl)] at hs
  have ht := (Real.log_le_log (Real.exp_pos _) hs).trans (le_abs_self _)
  rw [Real.log_exp] at ht
  have hg₁ := mul_limit_le_thermalCylinderLogZ hK hg (hp d hd) hl
  have hg₂ := mul_limit_le_thermalCylinderLogZ hK hg (hp _ hd') hl
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg L)
  dsimp only [α] at h₃ ⊢
  rw [Nat.cast_sub (by omega : d ≤ L)] at h₃
  rw [thermalSeamDeletionInteraction]
  linarith only [hlo L hl,ht,hg₁,hg₂,h₃]

end TFIMCKG
