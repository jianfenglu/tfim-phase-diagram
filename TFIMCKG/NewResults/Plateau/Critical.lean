module

public import TFIMCKG.NewResults.Charge.Lower
public import TFIMCKG.NewResults.Plateau.Nonflat
public import TFIMCKG.NewResults.Plateau.Suppress
public import TFIMCKG.NewResults.Thermal.Cylinder

/-!
# Transverse suppression at the critical point

Appendix I.7, L4761–4815. Pass to the physical ratios at fixed sizes.
The finite-grid trace drop and pressure estimates are uniform in height,
with a fine-mesh threshold that may depend on the chosen height.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

/-- The physical log loss for a double cover in the second direction. -/
def thermalCoverLoss (K g : ℝ) (w h : ℕ) :=
  2 * thermalCylinderLogZ K g K K w h - thermalCylinderLogZ K g K K w (h+h)

theorem coverLoss_tendsto (K g : ℝ) (hg : 0 < g) (w h : ℕ) :
    Tendsto (fun M => coverLoss K g M w h) atTop (𝓝 (thermalCoverLoss K g w h)) := by
  refine (((cylinderLogZ_tendsto K g K K hg w h).const_mul 2).sub
    (cylinderLogZ_tendsto K g K K hg w (h+h))).congr fun M => ?_
  dsimp only [coverLoss]
  rw [Nat.cast_add]
  ring

/-- Mesh trace drop (I.18), with a single positive constant. -/
theorem critical_traceDrop_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    ∃ a : ℝ, 0 < a ∧ TraceDropBound (tfim_thermalCriticalCoupling_pos hg.le).le g a := by
  obtain ⟨d,δ,hd,hδ,hs⟩ := critical_strict_square hBG g hg
  exact traceDropBound_of_strict _ hd hδ hs

/-- Critical suppression on every fixed-mesh long torus above the
height-dependent threshold. -/
theorem critical_mesh_suppression_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h : ℕ, 3 ≤ h → ∀ᶠ M in atTop, ∀ n : ℕ, h ≤ n →
      Real.exp (-seamLoss K g K M n h) ≤ Real.exp (-coverLoss K g M n h) ∧
      Real.exp (-coverLoss K g M n h) ≤ C * Real.exp (-c * (n / (h:ℝ))) := by
  obtain ⟨C,hC,hs⟩ := critical_square_estimates hBG g hg
  obtain ⟨a,ha,hd⟩ := critical_traceDrop_of_inputs hBG g hg
  obtain ⟨c,hc,h⟩ := exists_transverse_suppression _ hg ha hC hd hs
  exact ⟨c,_,hc,Real.exp_pos _,h⟩

/-- Both bounds of (I.16) for physical periodic TFIM traces at positive field. -/
theorem critical_thermal_suppression_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h n : ℕ, 3 ≤ h → h ≤ n →
      Real.exp (-thermalSeamLoss K g K n h) ≤ Real.exp (-thermalCoverLoss K g n h) ∧
      Real.exp (-thermalCoverLoss K g n h) ≤ C * Real.exp (-c * (n / (h:ℝ))) := by
  intro K
  obtain ⟨c,C,hc,hC,ht⟩ := critical_mesh_suppression_of_inputs hBG g hg
  refine ⟨c,C,hc,hC,fun h n hh hn => ?_⟩
  have hl := (coverLoss_tendsto K g hg n h).neg.rexp
  exact ⟨le_of_tendsto_of_tendsto ((seamLoss_tendsto K g K hg n h).neg.rexp) hl
    ((ht h hh).mono fun _ hM => (hM n hn).1),
    le_of_tendsto hl ((ht h hh).mono fun _ hM => (hM n hn).2)⟩

end TFIMCKG
