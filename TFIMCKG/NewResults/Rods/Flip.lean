module

public import TFIMCKG.NewResults.Rods.PairPositive
public import TFIMCKG.GaussianSpectral
import TFIMCKG.ClassicalDirichlet
import TFIMCKG.GaussianCutOperatorNorm
import TFIMCKG.OrderedTrotterKernel

/-!
# Endpoint flips and the Hilbert–Schmidt defect

Appendix L.2.7, p. 161, L5880. Relabel the left endpoint by its involution
to recover the squared defect of (L.12). Exchanging the endpoints gives the
same contribution for a Hermitian input.
-/

public section

namespace TFIMCKG

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ} (hg : 0 < g)
  (Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)

include hg

/-- The left flip has exactly the squared Hilbert–Schmidt defect of (L.12)
for every complex matrix. -/
theorem tfim_pair_left_flip (i : Site L) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let f := fun y x => Y y x / S y x
    let F := Matrix.of fun y x => S (flip i y) x / S y x
    ∑ y, ∑ x, ‖S y x‖ ^ 2 * ‖f y x - f (flip i y) x‖ ^ 2 =
      ‖gaussianVectorizeEquiv _ (pauliX i * Y - F ⊙ Y)‖ ^ 2 := by
  intro S f F
  rw [← classical_flip_sum i (fun y => ∑ x, ‖S y x‖ ^ 2 * ‖f y x - f (flip i y) x‖ ^ 2),
    gaussianVectorize_norm_sq, gaussianHSNormSq]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have hne : S (flip i y) x ≠ 0 := by
    intro h
    have hp : 0 < (S (flip i y) x).re :=
      (tfim_sqrt_gibbsDensity_apply_pos L b K hg (flip i y) x).2
    rw [h, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  dsimp only [f, F]
  rw [flip_flip, ← mul_pow, ← norm_mul, mul_sub, mul_div_cancel₀ _ hne,
    ← mul_div_assoc, mul_div_right_comm, Matrix.sub_apply, pauliX_mul_apply,
    Matrix.hadamard_apply, Matrix.of_apply]

/-- For Hermitian inputs the two expected squared flip differences together
give twice the squared defect of (L.12). -/
theorem tfim_pair_flip (hY : Y.IsHermitian) (i : Site L) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let f := fun y x => Y y x / S y x
    let F := Matrix.of fun y x => S (flip i y) x / S y x
    ∑ y, ∑ x, ‖S y x‖ ^ 2 *
        (‖f y x - f (flip i y) x‖ ^ 2 + ‖f y x - f y (flip i x)‖ ^ 2) =
      2 * ‖gaussianVectorizeEquiv _ (pauliX i * Y - F ⊙ Y)‖ ^ 2 := by
  intro S f F
  have hS : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hf (y x) : star (f y x) = f x y := by
    dsimp only [f]
    rw [star_div₀, hY.apply, hS.apply]
  have hswap : ∑ y, ∑ x, ‖S y x‖ ^ 2 * ‖f y x - f y (flip i x)‖ ^ 2 =
      ∑ y, ∑ x, ‖S y x‖ ^ 2 * ‖f y x - f (flip i y) x‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← norm_star (S y x), hS.apply, ← norm_star (f y x - f y (flip i x)),
      star_sub, hf, hf]
  simp only [mul_add, Finset.sum_add_distrib, hswap, ← two_mul]
  exact congrArg (2 * ·) (tfim_pair_left_flip L b K hg Y i)

end TFIMCKG
