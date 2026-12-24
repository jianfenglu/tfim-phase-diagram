module
public import TFIMCKG.CriticalImaginaryTime
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Mesh rounding and the spatial-edge coefficient in the critical exit estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

def criticalMeshTime (u : ℝ) (n : ℕ) : ℕ := ⌊((n : ℝ) + 1) * u⌋₊

theorem criticalMeshTime_le {u : ℝ} (h : u ≤ 1) (n : ℕ) :
    criticalMeshTime u n ≤ n+1 := by
  apply Nat.floor_le_of_le
  push_cast
  nlinarith

theorem criticalMeshTime_lt {u : ℝ} (h : u < 1) (n : ℕ) :
    criticalMeshTime u n < n+1 := by
  apply (Nat.floor_lt' (Nat.succ_ne_zero n)).2
  push_cast
  nlinarith

theorem criticalMeshTime_tendsto {u : ℝ} (h : 0 ≤ u) :
    Tendsto (fun n : ℕ => (criticalMeshTime u n : ℝ) * ((n : ℝ)+1)⁻¹) atTop (𝓝 u) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hinv
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have he : (criticalMeshTime u n : ℝ) * ((n : ℝ)+1)⁻¹ - u =
      ((criticalMeshTime u n : ℝ) - ((n : ℝ)+1)*u) * ((n : ℝ)+1)⁻¹ := by
    field_simp
  rw [Real.norm_eq_abs, he, abs_mul, abs_inv, abs_of_pos hn]
  simpa [criticalMeshTime, abs_sub_comm] using
    mul_le_mul_of_nonneg_right (Nat.abs_sub_floor_le (mul_nonneg hn.le h)) (inv_nonneg.mpr hn.le)

/-- Exact scaling of a spatial edge: there are n+1 possible mesh times. -/
theorem criticalMesh_tanh_strength_tendsto (K : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ)+1) * Real.tanh (K / ((n : ℝ)+1))) atTop (𝓝 K) := by
  let t : ℕ → ℝ := fun n => ((n : ℝ)+1)⁻¹
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa [t, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · change ((n : ℝ)+1)⁻¹ ≠ 0
      positivity
  have hlin : HasDerivAt (fun s : ℝ => K*s) K 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul K
  have hder : HasDerivAt (fun s : ℝ => Real.tanh (K*s)) K 0 := by
    have hd : HasDerivAt Real.tanh 1 0 := by
      have hf : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [hf]
      simpa [Pi.div_def] using (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (by simp)
    have hc : HasDerivAt Real.tanh 1 (K*0) := by simpa using hd
    simpa [Function.comp_def] using hc.comp 0 hlin
  simpa [Function.comp_def, slope_def_module, t, div_eq_mul_inv, smul_eq_mul] using
    (hder.tendsto_slope.comp ht)

end TFIMCKG
