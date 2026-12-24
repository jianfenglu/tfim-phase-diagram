module

public import TFIMCKG.NewResults.Erasure.Flow
public import TFIMCKG.SpinCutSupport
import TFIMCKG.NewResults.ShortRoot.Local

/-! Short unnormalized Gibbs roots across a TFIM bond cut, p. 157, L5792. -/

public section

namespace TFIMCKG

open NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- Removing longitudinal terms preserves Hermiticity. -/
theorem hamiltonian_sub_cutBonds_isHermitian (b : Boundary) (K g : ℝ)
    (E : Finset (Finset (Site L))) :
    (hamiltonian L b K g - ∑ e ∈ E, cutBondTerm K e).IsHermitian := by
  apply (hamiltonian_isHermitian L b K g).sub
  simpa [spinInteriorHamiltonian, cutFieldTerm] using
    isHermitian_spinInteriorHamiltonian E Finset.univ K 0

variable {b : Boundary} {K g s : ℝ}

private theorem cut_bond_shift_norm_le {e : Finset (Site L)} (he : e ∈ bonds L b)
    (hsmall : 10 * max |K| |g| * |s| ≤ 1 / 2) :
    ‖exp (s • hamiltonian L b K g) * cutBondTerm K e *
      exp ((-s) • hamiltonian L b K g)‖ ≤ 4 * |K| := by
  obtain ⟨x, y, hxy, hx⟩ := Finset.card_eq_two.mp (card_bond he)
  have hprod : spinCutBond e = pauliProposals L (x, 2) * pauliProposals L (y, 2) := by
    change spinCutBond e = pauliZ x * pauliZ y
    rw [hx]
    ext r t
    by_cases h : r = t <;> simp [spinCutBond, Matrix.diagonal, Matrix.mul_apply, pauliZ, hxy, h]
  rw [cutBondTerm, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
  rw [← Complex.coe_smul s, ← Complex.coe_smul (-s), ← gaussianModularAt, ← shortRoot_shift_eq,
    hprod, exterior_imaginary_half_mul]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul (shortRoot_pauli_shift_le b hsmall (x, 2))
    (shortRoot_pauli_shift_le b hsmall (y, 2)) (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- Both orders of the short Gibbs root comparison cost at most
`exp (4 * |K| * E.card * s)` when the bonds in `E` are removed. -/
theorem cut_bond_flow_norm_le {E : Finset (Finset (Site L))} (hE : E ⊆ bonds L b)
    (hs : 0 ≤ s) (hsmall : 10 * max |K| |g| * |s| ≤ 1 / 2) :
    ‖exp (s • hamiltonian L b K g) *
      exp ((-s) • (hamiltonian L b K g - ∑ e ∈ E, cutBondTerm K e))‖ ≤
        Real.exp (4 * |K| * E.card * s) ∧
    ‖exp (s • (hamiltonian L b K g - ∑ e ∈ E, cutBondTerm K e)) *
      exp ((-s) • hamiltonian L b K g)‖ ≤ Real.exp (4 * |K| * E.card * s) := by
  apply cut_flow_norm_le _ _ hs
  intro t ht
  have ht' : 10 * max |K| |g| * |t| ≤ 1 / 2 := by
    rw [abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self s)) (by positivity)).trans hsmall
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le_of_le E (fun e he => cut_bond_shift_norm_le (hE he) ht')).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end TFIMCKG
