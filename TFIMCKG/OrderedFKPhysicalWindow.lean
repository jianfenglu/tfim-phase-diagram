module
public import TFIMCKG.OrderedFKFaceArmLimit

/-! A deterministic short-gap physical window on every sufficiently
fine mesh. The rounding choice is a theorem, not a probabilistic input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

def orderedMeshPhysicalWindow (η : ℝ) (M : ℕ) : ℕ :=
  ⌊η*((M:ℝ)+1)⌋₊

theorem orderedMeshPhysicalWindow_limit (η : ℝ) (hη : 0 ≤ η) :
    Tendsto (fun M : ℕ => (orderedMeshPhysicalWindow η M:ℝ)/((M:ℝ)+1)) atTop (𝓝 η) := by
  have h0 : Tendsto (fun M : ℕ => 1/((M:ℝ)+1)) atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlo : Tendsto (fun M : ℕ => η - 1/((M:ℝ)+1)) atTop (𝓝 η) := by
    simpa only [sub_zero] using h0.const_sub η
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro M
    have hN : 0 < (M:ℝ)+1 := by positivity
    rw [le_div_iff₀ hN,sub_mul,div_mul_cancel₀ _ hN.ne']
    have h := Nat.lt_floor_add_one (η*((M:ℝ)+1))
    simpa only [orderedMeshPhysicalWindow] using (tsub_le_iff_right).mpr h.le
  · intro M
    have hN : 0 < (M:ℝ)+1 := by positivity
    rw [div_le_iff₀ hN]
    exact Nat.floor_le (mul_nonneg hη hN.le)

theorem orderedMeshPhysicalWindow_admissible (η : ℝ) (hη₀ : 0 ≤ η) (hη : η < 1/2) :
    ∀ᶠ M : ℕ in atTop, 2*orderedMeshPhysicalWindow η M ≤ M := by
  have hD : 0 < 1-2*η := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*η/(1-2*η))
  apply Filter.eventually_atTop.mpr
  refine ⟨N,fun M hM => ?_⟩
  have hM' : 2*η/(1-2*η) < (M:ℝ) := hN.trans_le (by exact_mod_cast hM)
  have hP := (div_lt_iff₀ hD).mp hM'
  have hN₀ : 0 ≤ (M:ℝ)+1 := by positivity
  have hlo := Nat.floor_le (mul_nonneg hη₀ hN₀)
  have h : (2:ℝ)*(orderedMeshPhysicalWindow η M:ℝ) ≤ (M:ℝ) := by
    dsimp [orderedMeshPhysicalWindow]
    nlinarith only [hP,hlo]
  exact_mod_cast h

end TFIMCKG
