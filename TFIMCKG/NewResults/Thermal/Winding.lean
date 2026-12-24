module

public import TFIMCKG.NewResults.Bootstrap.Seed
public import TFIMCKG.NewResults.Thermal.Defect
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Winding at and above the thermal threshold

Appendix I.5, pp. 112–114, L4654–4659 and L4708–4712. For each
fixed square the mesh convergence recovers the full constant 1/32.
The signed partition uses the actual transverse-field Hamiltonian
and one reversed spatial seam.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

def thermalWinding (K g : ℝ) (n : ℕ) := 1 - Real.exp (-thermalSeamLoss K g K n n)

theorem squareWinding_tendsto (K g : ℝ) (hg : 0 < g) (n : ℕ) :
    Tendsto (fun M => squareWinding K g M n) atTop (𝓝 (thermalWinding K g n)) :=
  (seamLoss_tendsto K g K hg n n).neg.rexp.const_sub _

variable {K g : ℝ} {n : ℕ}

theorem thermalWinding_nonneg (hK : 0 ≤ K) (hg : 0 ≤ g) (n : ℕ) :
    0 ≤ thermalWinding K g n :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (thermalSeamLoss_nonneg hK hg hK n n)))

theorem thermalWinding_mono {P : ℝ} (hK : 0 ≤ K) (hk : K ≤ P) (hg : 0 < g) (n : ℕ) :
    thermalWinding K g n ≤ thermalWinding P g n := by
  refine le_of_tendsto_of_tendsto' (squareWinding_tendsto K g hg n)
    (squareWinding_tendsto P g hg n) fun M => ?_
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (seamLoss_mono_coupling hK hk hg M n n))) _

theorem critical_thermalWinding (g : ℝ) (hg : 0 < g) (hn : 2 ≤ n) :
    1/32 ≤ thermalWinding (tfimThermalCriticalCoupling g) g n := by
  by_contra! h
  obtain ⟨δ,hd,hδ⟩ := exists_between h
  exact hd.not_ge (ge_of_tendsto (squareWinding_tendsto _ g hg n)
    ((critical_squareWinding g hg hn hδ).mono fun _ hm => hm.le))

/-- The physical trace inequality in (I.8), expressed directly with the
original Hamiltonian in the denominator. -/
theorem thermal_winding_ratio (hg : 0 < g) (hK : tfimThermalCriticalCoupling g ≤ K)
    (hn : 3 ≤ n) :
    1/32 ≤ 1 - partitionFunction (graphTFIM (cylinderSrc (w := n) (h := n)) cylinderDst
      (cylinderCoupling K (-K) K) g) / partitionFunction (hamiltonian n .periodic K g) := by
  rw [← exp_neg_thermalSeamLoss_square hn K g hg.le]
  exact (critical_thermalWinding g hg (by omega : 2 ≤ n)).trans
    (thermalWinding_mono (tfim_thermalCriticalCoupling_pos hg.le).le hK hg n)

/-- Both bounds at criticality. The free sharpness assumption is needed
only to keep the signed ratio away from zero. -/
theorem critical_thermal_winding_two_sided_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ, 0 < g → g ≤ G → ∀ n : ℕ, 3 ≤ n →
      let K := tfimThermalCriticalCoupling g
      1/32 ≤ thermalWinding K g n ∧ thermalWinding K g n ≤ 1-c := by
  obtain ⟨C,_,h⟩ := exists_uniform_thermalSeamLoss_of_inputs hBG hG
  refine ⟨Real.exp (-C),Real.exp_pos _,fun g hg hgG n hn =>
    ⟨critical_thermalWinding g hg (by omega),?_⟩⟩
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
    (h g hg.le hgG _ (tfim_thermalCriticalCoupling_pos hg.le).le le_rfl n hn).2)) _

end TFIMCKG
