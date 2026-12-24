module

public import TFIMCKG.EntropyFinite
public import TFIMCKG.NewResults.Trace.Bonds
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! Gibbs spectral lower bounds for Proposition 2.6(v), p. 13, L0514 and p. 163, L5929. -/

public section

namespace TFIMCKG

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Bound the Gibbs weight on both sides by applying the exponential on the
spectrum of the negative Hamiltonian. -/
private theorem gibbsWeight_bounds (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    Real.exp (-‖Q‖) • (1 : Matrix n n ℂ) ≤ gibbsWeight Q ∧
      gibbsWeight Q ≤ Real.exp ‖Q‖ • (1 : Matrix n n ℂ) := by
  have hb {x : ℝ} (hx : x ∈ spectrum ℝ (-Q)) : |x| ≤ ‖Q‖ := by
    simpa only [Real.norm_eq_abs, norm_neg] using spectrum.norm_le_norm_of_mem hx
  have hw : cfc Real.exp (-Q) = gibbsWeight Q :=
    CFC.real_exp_eq_normedSpace_exp hQ.neg.isSelfAdjoint
  rw [← hw, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨algebraMap_le_cfc _ _ _ (fun x hx => Real.exp_le_exp.mpr (abs_le.mp (hb hx)).1)
      Real.continuous_exp.continuousOn hQ.neg.isSelfAdjoint,
    cfc_le_algebraMap _ _ _ (fun x hx => Real.exp_le_exp.mpr (abs_le.mp (hb hx)).2)
      Real.continuous_exp.continuousOn hQ.neg.isSelfAdjoint⟩

/-- The lower eigenvalue bound in Proposition 2.6(v), in matrix order. -/
theorem exp_neg_log_card_add_two_norm_smul_one_le_gibbsDensity
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    Real.exp (-(Real.log (Fintype.card n : ℝ) + 2 * ‖Q‖)) • (1 : Matrix n n ℂ) ≤
      (gibbsDensity Q hQ).matrix := by
  obtain ⟨hlo, hhi⟩ := gibbsWeight_bounds Q hQ
  have hd : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hZ : partitionFunction Q ≤ Fintype.card n * Real.exp ‖Q‖ := by
    have ht : (gibbsWeight Q).trace.re ≤
        (Real.exp ‖Q‖ • (1 : Matrix n n ℂ)).trace.re :=
      Complex.re_le_re ((Matrix.tracePositiveLinearMap n ℝ ℂ).monotone hhi)
    rw [Matrix.trace_smul, Matrix.trace_one, Complex.smul_re, Complex.natCast_re,
      smul_eq_mul, mul_comm] at ht
    exact ht
  refine le_trans ?_ (smul_le_smul_of_nonneg_left hlo (inv_pos.mpr (partitionFunction_pos Q hQ)).le)
  rw [smul_smul, inv_mul_eq_div]
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  rw [show -(Real.log (Fintype.card n : ℝ) + 2 * ‖Q‖) =
      -‖Q‖ - (Real.log (Fintype.card n : ℝ) + ‖Q‖) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_log hd]
  exact div_le_div₀ (Real.exp_pos _).le le_rfl (partitionFunction_pos Q hQ) hZ

/-- Explicit spectral lower bound for the square and torus at nonnegative couplings. -/
theorem tfim_exp_neg_volume_smul_one_le_gibbsDensity
    (L : ℕ) (b : Boundary) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 ≤ g) :
    Real.exp (-((L : ℝ) ^ 2 * (Real.log 2 + 4 * K + 2 * g))) •
        (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) ≤
      (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix := by
  refine le_trans ?_ (exp_neg_log_card_add_two_norm_smul_one_le_gibbsDensity _
    (hamiltonian_isHermitian L b K g))
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hc : Fintype.card (SpinConfig (Site L)) = 2 ^ (L ^ 2) := by
    change Fintype.card (Site L → Bool) = _
    rw [Fintype.card_fun, Fintype.card_bool, card_site]
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow]
  have h := norm_hamiltonian_le_two_mul_abs_add_abs L b K g
  rw [abs_of_nonneg hK, abs_of_nonneg hg] at h
  linarith only [h]

end TFIMCKG
