module

public import TFIMCKG.NewResults.AspectFree.Trace
import TFIMCKG.NewResults.Thermal.Cylinder
import TFIMCKG.NewResults.Transfer.Extend
import TFIMCKG.NewResults.Packing.Power
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Normalized free traces for every admissible circumference

Appendix J.3.6 and J.4.1, pp. 126–127, L5048–5053 and L5082–5092.
Write `W` for the periodic length and `h` for the free height. The two
short circumferences outside the square estimate only require fixed-size
convergence of the twist cost, after widening the strip in the free direction.
-/

public section
namespace TFIMCKG
open Filter Topology

/-- The same bound works for every height and circumference at bounded
aspect, and for every choice of spectral data on sufficiently fine meshes. -/
theorem critical_mesh_free_trace_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (A : ℝ) :
    let K := tfimThermalCriticalCoupling g
    ∃ C : ℝ, 0 < C ∧ ∀ W h : ℕ, 3 ≤ W → 1 ≤ h → (h : ℝ) / W ≤ A →
      ∀ᶠ M in atTop,
        Nonempty (TransferSpectrum (cylinderTransfer K g 0 h M)) ∧
        ∀ S : TransferSpectrum (cylinderTransfer K g 0 h M),
          (cylinderTransfer K g 0 h M ^ W).trace / S.root ^ W ≤ C := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  let B := ⌈A⌉₊
  obtain ⟨C, hC, ht⟩ := critical_free_trace_of_inputs hBG g hg B
  let t (W : ℕ) := thermalSeamLoss K g 0 (B * 4) W
  let D := max (t 3) (t 4) + 1
  refine ⟨max C (Real.exp D), hC.trans_le (le_max_left _ _), fun W h hW _ hr => ?_⟩
  have hh : h ≤ B * W := by
    have he : (h : ℝ) / W ≤ B := hr.trans (Nat.le_ceil A)
    exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℝ) < W)).mp he
  suffices hmass : ∀ᶠ M in atTop, ∀ S : TransferSpectrum (cylinderTransfer K g 0 h M),
      1 + ∑ i, S.ratio i ^ W ≤ max C (Real.exp D) by
    filter_upwards [hmass] with M hM
    refine ⟨exists_cylinderSpectrum hK g 0 h M, fun S => ?_⟩
    rw [S.trace W (by omega), mul_div_cancel_left₀ _ (pow_ne_zero W S.root_pos.ne')]
    exact hM S
  by_cases h5 : 5 ≤ W
  · filter_upwards [ht h W h5 hh] with M hM S
    exact (hM S).trans (le_max_left _ _)
  have h4 : W ≤ 4 := by omega
  have hv : t W ≤ max (t 3) (t 4) := by
    rcases (by omega : W = 3 ∨ W = 4) with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hd : t W < D := hv.trans_lt (lt_add_one _)
  filter_upwards [(seamLoss_tendsto K g 0 hg (B * 4) W).eventually (ge_mem_nhds hd)] with M hM S
  have hm := seamLoss_free_mono hK hg M W (hh.trans (Nat.mul_le_mul_left B h4))
  exact (Real.le_exp_of_log_le ((S.free_excess_le hK hg (by omega : 1 ≤ W)).trans
    (hm.trans hM))).trans (le_max_right _ _)

end TFIMCKG
