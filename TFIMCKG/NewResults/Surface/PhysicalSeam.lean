module

public import TFIMCKG.NewResults.Surface.Limit
import TFIMCKG.NewResults.Surface.Step
import TFIMCKG.NewResults.Mask.Bonds
import TFIMCKG.NewResults.Winding.Continuity

/-!
# The transverse seam and growth in the free height

Appendix J.4.1, p. 127, L5094. Restoring the wrap adds one bond of
strength `K` per column. The sum over time slots cancels the mesh
denominator. The other orientation bounds each added free row by the
growth rate of the periodic cylinder of the given circumference.
-/

public section
namespace TFIMCKG
open Filter Topology

variable {K g : ℝ} {h W : ℕ}

/-- The exact cost bound for adding the transverse seam on a time mesh. -/
theorem cylinderLogZ_seam_sub_mem (hK : 0 ≤ K) (hg : 0 < g) (M W : ℕ) (hh : 1 ≤ h) :
    cylinderLogZ K g K K M W h - cylinderLogZ K g K 0 M W h ∈ Set.Icc 0 (W * K) := by
  constructor
  · refine sub_nonneg.mpr (fieldLogZ_bonds_zero_mono _ _
      (graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK le_rfl)) ?_)
    rintro (⟨⟨i, j⟩ | ⟨i, j⟩, t⟩ | v)
    · exact le_rfl
    · apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [cylinderCoupling, axialCoupling, ite_self]
      split
      · exact hK
      · exact le_rfl
    · exact le_rfl
  · refine (fieldLogZ_bonds_sub_le _ _ _ _).trans_eq ?_
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [graphFKCoupling, sub_self, abs_zero, Finset.sum_const_zero, add_zero,
      ← sub_div, abs_div, Nat.abs_cast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (↑(M+1 : ℕ) : ℝ) ≠ 0)]
    let r : Fin h := ⟨h - 1, by omega⟩
    have he (j : Fin h) : |axialCoupling K K j - axialCoupling K 0 j| =
        if j = r then K else 0 := by
      have hj : j.val + 1 = h ↔ j = r := by simp only [r, Fin.ext_iff]; omega
      simp only [axialCoupling, hj, ite_self]
      split
      · rw [sub_zero, abs_of_nonneg hK]
      · rw [sub_self, abs_zero]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cylinderCoupling, sub_self, abs_zero, Finset.sum_const_zero, zero_add, he,
      Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The two time normalizations agree, so the seam comparison is unchanged. -/
theorem thermalCylinderLogZ_seam_sub_mem (hK : 0 ≤ K) (hg : 0 < g) (W : ℕ) (hh : 1 ≤ h) :
    thermalCylinderLogZ K g K K W h - thermalCylinderLogZ K g K 0 W h ∈ Set.Icc 0 (W * K) := by
  refine isClosed_Icc.mem_of_tendsto ((cylinderLogZ_tendsto K g K K hg W h).sub
    (cylinderLogZ_tendsto K g K 0 hg W h)) (Eventually.of_forall fun M => ?_)
  rw [add_sub_add_right_eq_sub]
  exact cylinderLogZ_seam_sub_mem hK hg M W hh

/-- The periodic rate exceeds the free rate by at most one coupling. -/
theorem thermalCylinderLogZ_limit_seam_sub_mem (hK : 0 ≤ K) (hg : 0 < g) (hh : 1 ≤ h)
    {p q : ℝ} (hp : Tendsto (fun n : ℕ => thermalCylinderLogZ K g K 0 n h / n) atTop (𝓝 p))
    (hq : Tendsto (fun n : ℕ => thermalCylinderLogZ K g K K n h / n) atTop (𝓝 q)) :
    q - p ∈ Set.Icc 0 K := by
  refine isClosed_Icc.mem_of_tendsto (hq.sub hp) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he := thermalCylinderLogZ_seam_sub_mem hK hg n hh
  rw [← sub_div]
  exact ⟨div_nonneg he.1 (Nat.cast_nonneg n), (div_le_iff₀' (by positivity)).mpr he.2⟩

/-- Free-end growth in the physical partition, with the periodic rate at
the fixed circumference obtained by growing in the other direction. -/
theorem thermalCylinderLogZ_free_step (hK : 0 ≤ K) (hg : 0 < g) {q : ℝ}
    (hq : Tendsto (fun n : ℕ => thermalCylinderLogZ K g K K n W / n) atTop (𝓝 q))
    {k : ℕ} (hh : 1 ≤ h) (hk : h ≤ k) :
    thermalCylinderLogZ K g K 0 W k ≤
      thermalCylinderLogZ K g K 0 W h + ((k : ℝ) - h) * q := by
  obtain ⟨p, hp, _, hr⟩ := thermalCylinderLogZ_div_limit hK hg K
  let S (M : ℕ) := cylinderSpectrumOf hK g K M W
  rw [← tendsto_nhds_unique (hp W) hq]
  refine le_of_tendsto_of_tendsto' (cylinderLogZ_tendsto K g K 0 hg W k)
    ((cylinderLogZ_tendsto K g K 0 hg W h).add ((hr W S).const_mul ((k : ℝ) - h)))
    fun M => ?_
  linarith only [cylinderLogZ_free_step (S M) hh hk]

end TFIMCKG
