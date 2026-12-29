module

public import TFIMCKG.NewResults.Trace.Floor
public import TFIMCKG.NewResults.Entropy.Spectral

/-! # Least Gibbs eigenvalue for the finite square

The eigenvalue in Proposition 2.7(v)–(vi) is the largest scalar lower
bound in matrix order. The dimension term in the logarithmic estimate
uses all spin configurations on the square.
-/

public section

namespace TFIMCKG

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The least eigenvalue gives the optimal scalar lower bound. -/
theorem FaithfulDensityMatrix.smul_one_le_iff_of_isLeast
    {n : Type*} [Fintype n] [DecidableEq n] (σ : FaithfulDensityMatrix n)
    {m : ℝ} (hm : IsLeast (Set.range σ.posDef.isHermitian.eigenvalues) m) (c : ℝ) :
    c • (1 : Matrix n n ℂ) ≤ σ.matrix ↔ c ≤ m := by
  obtain ⟨i, rfl⟩ := hm.1
  refine ⟨fun hc => σ.le_eigenvalue_of_floor hc i, fun hc => ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one,
    algebraMap_le_iff_le_spectrum σ.posDef.isHermitian.isSelfAdjoint,
    σ.posDef.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact fun _ hx => hc.trans (hm.2 hx)

/-- The smallest Gibbs eigenvalue on the square, its sharp matrix lower
bound and the logarithmic estimate for either spatial boundary. -/
theorem tfim_gibbs_minimum (L : ℕ) (b : Boundary) (K g : ℝ) :
    let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
    ∃ m : ℝ, IsLeast (Set.range σ.posDef.isHermitian.eigenvalues) m ∧
      0 < m ∧ m ≤ 1 ∧
      m • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) ≤ σ.matrix ∧
      (∀ c : ℝ, c • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) ≤ σ.matrix ↔
        c ≤ m) ∧
      Real.log (m⁻¹) ≤ (L : ℝ) ^ 2 * Real.log 2 + 2 * ‖hamiltonian L b K g‖ := by
  intro σ
  obtain ⟨i, hi⟩ := Finite.exists_min σ.posDef.isHermitian.eigenvalues
  let m := σ.posDef.isHermitian.eigenvalues i
  have hmin : IsLeast (Set.range σ.posDef.isHermitian.eigenvalues) m := by
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hi j
  have hm : 0 < m := σ.posDef.eigenvalues_pos i
  have hopt := σ.smul_one_le_iff_of_isLeast hmin
  refine ⟨m, hmin, hm, σ.eigenvalue_le_one i, (hopt m).mpr le_rfl, hopt, ?_⟩
  have hlo := (hopt _).mp (exp_neg_log_card_add_two_norm_smul_one_le_gibbsDensity _
    (hamiltonian_isHermitian L b K g))
  have hc : Fintype.card (SpinConfig (Site L)) = 2 ^ (L ^ 2) := by
    change Fintype.card (Site L → Bool) = _
    rw [Fintype.card_fun, Fintype.card_bool, card_site]
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow] at hlo
  rw [Real.log_inv, neg_le, Real.le_log_iff_exp_le hm]
  exact hlo

end TFIMCKG
