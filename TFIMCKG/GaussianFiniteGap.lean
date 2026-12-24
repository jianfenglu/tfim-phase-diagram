module

public import TFIMCKG.GaussianSpectralSign

/-! A strictly positive finite-volume Rayleigh bound on the Gibbs-orthogonal
subspace for the literal TFIM Gaussian CKG generator. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped InnerProductSpace BigOperators Matrix

private theorem finite_symmetric_rayleigh_gap {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric) (g : V)
    (hsign : ∀ r : ℝ, Module.End.HasEigenvalue T (r : ℂ) → r ≤ 0)
    (hkernel : ∀ v : V, T v = 0 → ∃ c : ℂ, v = c • g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : V, inner ℂ g v = 0 →
      δ * ‖v‖^2 ≤ -(inner ℂ v (T v)).re := by
  classical
  let N := Module.finrank ℂ V
  let B := hT.eigenvectorBasis (rfl : Module.finrank ℂ V = N)
  let eVals := hT.eigenvalues (rfl : Module.finrank ℂ V = N)
  have hB (i : Fin N) : T (B i) = (eVals i : ℂ) • B i :=
    hT.apply_eigenvectorBasis rfl i
  have hEval (i : Fin N) : eVals i ≤ 0 := hsign _ (hT.hasEigenvalue_eigenvalues rfl i)
  let gap (i : Fin N) : ℝ := if eVals i = 0 then 1 else -(eVals i)
  have hgap (i : Fin N) : 0 < gap i := by
    dsimp only [gap]
    split_ifs with h0
    · norm_num
    · exact neg_pos.mpr (lt_of_le_of_ne (hEval i) h0)
  let : Nonempty (Fin N) := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_min gap
  refine ⟨gap j, hgap j, ?_⟩
  intro v hv
  have hterm (i : Fin N) :
      (inner ℂ v (B i) * inner ℂ (B i) (T v)).re =
        eVals i * ‖inner ℂ (B i) v‖ ^ 2 := by
    rw [← hT (B i) v, hB i, inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
    change (inner ℂ v (B i) * ((eVals i : ℂ) * inner ℂ (B i) v)).re = _
    rw [mul_left_comm, Complex.re_ofReal_mul]
    have hRe : (inner ℂ v (B i) * inner ℂ (B i) v).re =
        ‖inner ℂ v (B i) * inner ℂ (B i) v‖ :=
      inner_mul_symm_re_eq_norm (𝕜 := ℂ) v (B i)
    rw [hRe, norm_mul, norm_inner_symm v, pow_two]
  have hexp : (inner ℂ v (T v)).re = ∑ i, eVals i * ‖inner ℂ (B i) v‖ ^ 2 := by
    rw [← B.sum_inner_mul_inner v (T v), Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  calc
    gap j * ‖v‖ ^ 2 = ∑ i, gap j * ‖inner ℂ (B i) v‖ ^ 2 := by
      rw [← B.sum_sq_norm_inner_right v, Finset.mul_sum]
    _ ≤ ∑ i, -(eVals i * ‖inner ℂ (B i) v‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : eVals i = 0
      · have hnull : T (B i) = 0 := by simp [hB i, hi]
        obtain ⟨c, hc⟩ := hkernel _ hnull
        rw [hc, inner_smul_left, hv, mul_zero]
        simp
      · rw [← neg_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa [gap, hi] using hj i
    _ = -(inner ℂ v (T v)).re := by rw [hexp, Finset.sum_neg_distrib]

/-- The Gibbs vector in doubled TFIM coordinates. -/
def tfimGaussianGibbsVector (L : ℕ) (b : Boundary) (K g : ℝ) :
    EuclideanSpace ℂ (SpinConfig (Site L) × SpinConfig (Site L)) :=
  gaussianVectorizeEquiv _ (gibbsSqrt _ (hamiltonian_isHermitian L b K g))

/-- The doubled TFIM CKG generator in Hilbert–Schmidt coordinates. -/
def tfimGaussianVectorGenerator (L : ℕ) (b : Boundary) (K g : ℝ) :
    EuclideanSpace ℂ (SpinConfig (Site L) × SpinConfig (Site L)) →ₗ[ℂ]
      EuclideanSpace ℂ (SpinConfig (Site L) × SpinConfig (Site L)) :=
  gaussianVectorGenerator (hamiltonian_isHermitian L b K g) (pauliProposals L)

/-- A strictly positive finite-volume Rayleigh constant for the actual doubled
TFIM CKG generator. The constant may depend on all parameters, including L;
the quantified inequality is vacuous away from zero if the orthogonal
subspace is trivial. -/
theorem tfimGaussianVectorGenerator_finite_gap (L : ℕ) (b : Boundary) (K g : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, inner ℂ (tfimGaussianGibbsVector L b K g) x = 0 →
      δ * ‖x‖^2 ≤ -(inner ℂ x (tfimGaussianVectorGenerator L b K g x)).re := by
  let hQ := hamiltonian_isHermitian L b K g
  let T := tfimGaussianVectorGenerator L b K g
  have hT : T.IsSymmetric :=
    gaussianVectorGenerator_isSymmetric hQ _ (pauliProposals_isHermitian L)
  apply finite_symmetric_rayleigh_gap T hT
  · intro r hr
    obtain ⟨r', hrr', hneg⟩ := gaussianVectorGenerator_eigenvalue_nonpos hQ _
      (pauliProposals_isHermitian L) hr
    exact (Complex.ofReal_injective hrr').symm ▸ hneg
  · intro x hx
    obtain ⟨X, rfl⟩ := (gaussianVectorizeEquiv (SpinConfig (Site L))).surjective x
    change gaussianVectorGenerator hQ (pauliProposals L) (gaussianVectorizeEquiv _ X) = 0 at hx
    rw [gaussianVectorGenerator_vec, ← map_zero (gaussianVectorizeEquiv (SpinConfig (Site L)))] at hx
    obtain ⟨c, hc⟩ := (gaussianDoubledGenerator_pauli_eq_zero_iff L hQ X).mp
      ((gaussianVectorizeEquiv _).injective hx)
    exact ⟨c, by rw [hc, map_smul]; rfl⟩

end TFIMCKG
