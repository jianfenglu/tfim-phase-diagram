module

public import TFIMCKG.Gaussian
public import TFIMCKG.SpinCutSupport
public import TFIMCKG.NewResults.Schatten.Even
import TFIMCKG.ClassicalDiagonalDynamics
import TFIMCKG.GaussianPrimitivity
import TFIMCKG.NewResults.ShortRoot.Defect

/-! The one-site Pauli average in Appendix L.2.3, p. 157, L5801.
Left multiplication by a Pauli preserves the even Schatten norm, so the
right weight can be arbitrary. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix

variable {L : ℕ}

/-- Average the four Pauli conjugations at a site, including the identity. -/
def pauliSiteAverage (i : Site L) (F : SpinCutMatrix (Site L)) : SpinCutMatrix (Site L) :=
  (1 / 4 : ℂ) • (F + ∑ a : Fin 3, pauliProposals L (i,a) * F * pauliProposals L (i,a))

/-- The average kills entries with different bits at the site and averages
the two diagonal blocks. -/
theorem pauliSiteAverage_apply (i : Site L) (F : SpinCutMatrix (Site L))
    (r s : SpinConfig (Site L)) :
    pauliSiteAverage i F r s =
      if r i = s i then (F r s + F (flip i r) (flip i s)) / 2 else 0 := by
  have he (a : Fin 3) :
      (pauliProposals L (i,a) * F * pauliProposals L (i,a)) r s =
        classicalProposalPhase L (i,a) (classicalProposalPerm L (i,a) r) *
          F (classicalProposalPerm L (i,a) r) (classicalProposalPerm L (i,a) s) *
            classicalProposalPhase L (i,a) s := by
    rw [pauliProposals_eq_monomial, classicalMonomial_right,
      classicalMonomial_left _ (classicalProposalPerm_involutive _ _)]
  simp only [pauliSiteAverage, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, he, classicalProposalPerm, Fin.reduceEq, ite_false, ite_true, id_eq]
  change (1 / 4 : ℂ) * (F r s + (1 * F (flip i r) (flip i s) * 1 +
    Complex.I * (spin (flip i r i) : ℂ) * F (flip i r) (flip i s) *
      (Complex.I * (spin (s i) : ℂ)) + (spin (r i) : ℂ) * F r s * (spin (s i) : ℂ))) = _
  rw [flip_apply_same, spin_not]
  cases r i <;> cases s i <;> norm_num [spin] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem pauliProposals_mul_self (L : ℕ) (a : Site L × Fin 3) :
    pauliProposals L a * pauliProposals L a = 1 := by
  have h := classicalMonomial_loss _ (classicalProposalPerm_involutive L a)
    (classicalProposalPhase L a)
  rw [← pauliProposals_eq_monomial, (pauliProposals_isHermitian L a).eq] at h
  simpa only [classicalProposalPhase_unit, Matrix.diagonal_one] using h

private theorem pauliSite_difference (i : Site L) (F : SpinCutMatrix (Site L)) :
    F - pauliSiteAverage i F =
      (1 / 4 : ℂ) • ∑ a : Fin 3, (F - pauliProposals L (i,a) * F * pauliProposals L (i,a)) := by
  ext r s
  simp only [pauliSiteAverage, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  ring

private theorem schattenEven_pauli_diff (m : ℕ) (a : Site L × Fin 3)
    (F T : SpinCutMatrix (Site L)) :
    schattenEven m ((F - pauliProposals L a * F * pauliProposals L a) * T) =
      schattenEven m ((pauliProposals L a * F - F * pauliProposals L a) * T) := by
  let A := pauliProposals L a
  have ha : A * A = 1 := pauliProposals_mul_self _ _
  have hc : Aᴴ = A := (pauliProposals_isHermitian L a).eq
  have he : F - A * F * A = A * (A * F - F * A) := by
    rw [mul_sub, ← mul_assoc, ha, one_mul, mul_assoc]
  change schattenEven m ((F - A * F * A) * T) = _
  rw [he, mul_assoc, schattenEven, Matrix.conjTranspose_mul, hc, mul_assoc, ← mul_assoc A A,
    ha, one_mul]
  rfl

/-- The right-weighted error of the one-site average is at most one
quarter of the sum of the three right-weighted commutator norms. -/
theorem schattenEven_sub_pauliSiteAverage_le {m : ℕ} (hm : 0 < m) (i : Site L)
    (F T : SpinCutMatrix (Site L)) :
    schattenEven m ((F - pauliSiteAverage i F) * T) ≤
      1 / 4 * ∑ a : Fin 3, schattenEven m
        ((pauliProposals L (i,a) * F - F * pauliProposals L (i,a)) * T) := by
  rw [pauliSite_difference, Matrix.smul_mul, schattenEven_smul hm,
    show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [← schattenEven_pauli_diff, Fin.sum_univ_three]
  exact (schattenEven_add_le hm _ _).trans (add_le_add_left (schattenEven_add_le hm _ _) _)

end TFIMCKG
