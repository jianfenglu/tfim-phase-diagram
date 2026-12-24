module

public import TFIMCKG.NewResults.Paths.Limits
public import TFIMCKG.NewResults.Rods.PairRatio

/-! Appendix L.3, p. 162, L5910–5914. At fixed volume the unmarked
terminal flip ratios on the mesh satisfy one volume-independent bound
simultaneously for all endpoint pairs. -/

public section

namespace TFIMCKG

open Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ContinuousFunctionalCalculus

variable (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}

/-- The scalar Gibbs normalization cancels in the terminal flip ratio. -/
theorem tfim_sqrt_gibbsDensity_flip_ratio_norm_le (hg : 0 < g) (i : Site L)
    (y x : SpinConfig (Site L)) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    ‖S (flip i y) x / S y x‖ ≤ tfimPairRatioBound K g := by
  intro S
  have hreal (z) : (S z x).re = ‖S z x‖ := by
    obtain ⟨him, hpos⟩ := tfim_sqrt_gibbsDensity_apply_pos L b K hg z x
    exact Complex.re_eq_norm.mpr (Complex.nonneg_iff.mpr ⟨hpos.le, him.symm⟩)
  rw [norm_div, ← hreal, ← hreal,
    div_le_iff₀ (tfim_sqrt_gibbsDensity_apply_pos L b K hg y x).2]
  simpa only [Complex.re_ofReal_mul] using
    (Complex.le_def.mp (tfim_sqrt_gibbsDensity_flip_le L b K hg i y x).1).1

/-- The mesh threshold may depend on the volume. The bound depends only on
the couplings, and the same threshold works for every endpoint pair. -/
theorem meshSlice_flip_ratio_eventually_le (hg : 0 < g) {m : ℕ} (hm : 0 < m) (i : Site L) :
    let s := (2 * (m : ℝ))⁻¹
    let U := fun N : ℕ => (meshSlice L b K g (s / (N : ℝ)) ^ N)^m
    ∀ᶠ N : ℕ in atTop, ∀ y x : SpinConfig (Site L),
      ‖U N (flip i y) x / U N y x‖ ≤ tfimPairRatioBound K g + 1 := by
  intro s U
  refine eventually_all.mpr fun y => eventually_all.mpr fun x => ?_
  have h := tfim_sqrt_gibbsDensity_flip_ratio_norm_le L b K hg i y x
  exact ((meshSlice_flip_ratio_tendsto L b K hg hm i y x).norm.eventually_lt_const
    (h.trans_lt (lt_add_one _))).mono fun _ hlt => hlt.le

end TFIMCKG
