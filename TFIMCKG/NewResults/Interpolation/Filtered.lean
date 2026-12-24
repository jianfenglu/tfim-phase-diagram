module

public import TFIMCKG.NewResults.Interpolation.Uniform
import TFIMCKG.NewResults.Interpolation.Average
import TFIMCKG.NewResults.Interpolation.Apply
import TFIMCKG.NewResults.Interpolation.Scalar
import TFIMCKG.NewResults.Interpolation.Shift

/-! Construction of the common filter for Appendix L.2.2.
A short uniform real-clock average suffices because we use the integrated
strip estimate instead of differentiating the clock bump. -/

public section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContinuousFunctionalCalculus

/-- At every sufficiently large even exponent, choose both positive
constants and the same normalized kernel before all finite systems. -/
theorem tfim_filteredStripBounds (K g : ℝ) : TFIMFilteredStripBounds K g := by
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (10 * max |K| |g|)
  obtain ⟨b, k₀, hb, hc, hk₀, hi₀, hm₀, hw₀, hw₁, hsmall, he⟩ :=
    shortRoot_scalar_mark (show 0 < δ / (2 * Real.exp Real.pi) by positivity)
  refine ⟨n, fun m hle hm => ?_⟩
  let s := (2 * (m : ℝ))⁻¹
  have hs : 2*s ≤ 1 := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    unfold s
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hstrip : 10 * max |K| |g| * |s| ≤ 1/2 := by
    have hnm : (n:ℝ) ≤ m := by exact_mod_cast hle
    unfold s
    rw [abs_of_pos (show 0 < (2 * (m:ℝ))⁻¹ by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨h, k, _, hh, hi, hmass, hw, hmoment, havg⟩ :=
    shortRoot_average_filter hδ hs hk₀ hi₀ hm₀ hw₀ hw₁ hsmall
  have hk : 0 ≤ ∫ t, ‖k t‖ := integral_nonneg fun _ => norm_nonneg _
  have ht := shortRootMarkConstant_nonneg b s h
  refine ⟨k, 1 + 2 * (∫ t, ‖k t‖), 1 + shortRootMarkConstant b s h,
    by positivity, by positivity, hi, hmass, hw, hmoment, ?_⟩
  intro L bc _ X hX hnorm i Q A T B H
  have hQ := hamiltonian_isHermitian L bc K g
  refine ⟨(shortRoot_filter_shift_le hQ A (shortRoot_pauli_shift_le bc hstrip i) hi).trans
    (le_add_of_nonneg_left zero_le_one), ?_⟩
  intro v z hz
  have hT : T = (2*h)⁻¹ • (∫ x in Set.Icc (-h) h,
      heisenbergTime Q (∫ w, b w • gaussianJump Q A w) x) := by
    unfold T Q
    rw [shortRoot_average_apply hQ A hk₀ hi₀ h havg, shortRoot_filter_mark hQ A hb hc he]
  unfold B
  rw [hT]
  exact shortRoot_mark_upper_unit hQ A X hX hnorm hb hc hh s v hz

/-- The short-root energy bound (L.3) for the native unfiltered proposals,
including all singular positive semidefinite tests. -/
theorem tfim_shortRootEstimate (K g : ℝ) : TFIMShortRootEstimate K g :=
  tfim_shortRootEstimate_of_inputs
    (tfim_filteredProposalEstimate_of_inputs (tfim_filteredStripBounds K g))

end TFIMCKG
