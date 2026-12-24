module

public import TFIMCKG.Gibbs
public import TFIMCKG.SpinCutSupport
import TFIMCKG.ExteriorThermalCutFactors
import TFIMCKG.OrderedSideRemoval
import TFIMCKG.SpinCutNorms

/-! Partition-function ratios across a cut, Appendix L.2.3, p. 157, L5792. -/

public section

namespace TFIMCKG

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The Gibbs tangent inequality from relative entropy gives a dimension-free
comparison even for noncommuting Hamiltonians. -/
theorem partitionFunction_div_le_exp_norm_sub (Q H : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (hH : H.IsHermitian) :
    partitionFunction Q / partitionFunction H ≤ Real.exp ‖Q - H‖ := by
  have hq := partitionFunction_pos Q hQ
  have hh := partitionFunction_pos H hH
  apply (Real.log_le_iff_le_exp (div_pos hq hh)).mp
  rw [Real.log_div hq.ne' hh.ne']
  have h := neg_le_neg (quantumLogPartition_lower_tangent Q H hQ hH)
  rw [neg_sub, neg_neg] at h
  rw [norm_sub_rev]
  exact h.trans (abs_le.mp (exterior_gibbs_test_abs_le_norm hQ (H - Q))).2

/-- A common perturbation budget bounds both ratios of partition functions. -/
theorem partitionFunction_ratios_le_exp_of_norm_sub_le (Q H : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (hH : H.IsHermitian) {M : ℝ} (hM : ‖Q - H‖ ≤ M) :
    partitionFunction Q / partitionFunction H ≤ Real.exp M ∧
    partitionFunction H / partitionFunction Q ≤ Real.exp M := by
  refine ⟨(partitionFunction_div_le_exp_norm_sub Q H hQ hH).trans (Real.exp_le_exp.mpr hM),
    (partitionFunction_div_le_exp_norm_sub H Q hH hQ).trans (Real.exp_le_exp.mpr ?_)⟩
  rwa [norm_sub_rev]

/-- Each removed longitudinal interaction contributes at most `|K|` to the
logarithmic cost, with no restrictions on the retained Hamiltonian. -/
theorem partitionFunction_ratios_sub_cutBonds_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : SpinCutMatrix ι) (hQ : Q.IsHermitian) (K : ℝ) (E : Finset (Finset ι)) :
    partitionFunction Q / partitionFunction (Q - ∑ e ∈ E, cutBondTerm K e) ≤
        Real.exp (|K| * E.card) ∧
    partitionFunction (Q - ∑ e ∈ E, cutBondTerm K e) / partitionFunction Q ≤
        Real.exp (|K| * E.card) := by
  apply partitionFunction_ratios_le_exp_of_norm_sub_le _ _ hQ
  · apply hQ.sub
    simpa [spinInteriorHamiltonian, cutFieldTerm] using
      isHermitian_spinInteriorHamiltonian E Finset.univ K 0
  · rw [sub_sub_cancel]
    refine (norm_sum_le E (cutBondTerm K)).trans_eq ?_
    simp only [norm_cutBondTerm_spectral, Finset.sum_const, nsmul_eq_mul]
    exact mul_comm _ _

end TFIMCKG
