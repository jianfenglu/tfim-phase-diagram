module

public import TFIMCKG.NewResults.Rods.PairLimit
public import TFIMCKG.NewResults.Rods.Flip
import TFIMCKG.ClassicalDirichlet
import TFIMCKG.OrderedTrotterKernel
import TFIMCKG.GaussianCutOperatorNorm

/-! The exact two-slice comparison, Appendix L.2.7, pp. 160–161, L5877–5880.
No mixing estimate or assumption on the pair marginal is required. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

variable (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}

/-- The second endpoint also has its own exact Hilbert–Schmidt formula.
No self-adjointness of the test is needed here. -/
theorem tfim_pair_right_flip (hg : 0 < g) (Y : SpinCutMatrix (Site L)) (i : Site L) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let f := fun y x => Y y x / S y x
    let F := Matrix.of fun y x => S y (flip i x) / S y x
    ∑ y, ∑ x, ‖S y x‖ ^ 2 * ‖f y x - f y (flip i x)‖ ^ 2 =
      ‖gaussianVectorizeEquiv _ (Y * pauliX i - F ⊙ Y)‖ ^ 2 := by
  intro S f F
  rw [gaussianVectorize_norm_sq, gaussianHSNormSq]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← classical_flip_sum i (fun x => ‖S y x‖ ^ 2 * ‖f y x - f y (flip i x)‖ ^ 2)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hne : S y (flip i x) ≠ 0 := by
    intro h
    have hp : 0 < (S y (flip i x)).re :=
      (tfim_sqrt_gibbsDensity_apply_pos L b K hg y (flip i x)).2
    rw [h, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  dsimp only [f, F]
  rw [flip_flip, ← mul_pow, ← norm_mul, mul_sub, mul_div_cancel₀ _ hne,
    ← mul_div_assoc, mul_div_right_comm, Matrix.sub_apply, mul_pauliX_apply,
    Matrix.hadamard_apply, Matrix.of_apply]

/-- Comparison with one defect per site. The constant is independent
of the box, boundary, input matrix and site. -/
theorem tfim_rod_flip_comparison (hL : 0 < L) (hg : 0 < g)
    (Y : SpinCutMatrix (Site L)) (hY : Y.IsHermitian) (hn : ‖gaussianVectorizeEquiv _ Y‖ = 1) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    rodHeatBathGap L b K g hL hg *
      (1 - ‖inner ℂ (tfimGaussianGibbsVector L b K g) (gaussianVectorizeEquiv _ Y)‖ ^ 2) ≤
      tfimPairRatioBound K g ^ 2 / 2 *
        ∑ i : Site L, ‖gaussianVectorizeEquiv _ (pauliX i * Y -
          (Matrix.of fun y x => S (flip i y) x / S y x) ⊙ Y)‖ ^ 2 := by
  intro S
  refine (tfim_rod_flip_variance_of_inputs hL (tfim_rodPairLaw L b K hL hg) Y hn).trans_eq ?_
  have he (i : Site L) := tfim_pair_flip L b K hg Y hY i
  dsimp only at he
  change tfimPairRatioBound K g ^ 2 / 4 *
    (∑ i, ∑ y, ∑ x, ‖S y x‖ ^ 2 *
      (‖Y y x / S y x - Y (flip i y) x / S (flip i y) x‖ ^ 2 +
        ‖Y y x / S y x - Y y (flip i x) / S y (flip i x)‖ ^ 2)) = _
  dsimp only [S]
  simp_rw [he]
  rw [← Finset.mul_sum]
  ring

end TFIMCKG
