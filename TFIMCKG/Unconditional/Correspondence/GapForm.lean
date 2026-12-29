module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.GaussianParentGram
public import TFIMCKG.GaussianCutOperatorNorm
public import TFIMCKG.NewResults.Assembly.Positive

/-! # Exact variational formula for the Gaussian TFIM gap

The physical doubled generator represents the observable generator after
the fourth-root sandwich. Its negative gives the energy. The equalities of
complex numbers below retain both parts of the Hilbert–Schmidt and KMS
pairings, including for observables that are not Hermitian.
-/

public section

namespace TFIMCKG

open scoped Matrix InnerProductSpace

section Energy

variable {n ι : Type*} [Fintype n] [Nonempty n] [DecidableEq n] [Fintype ι]
  {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
  (p : ι → Matrix n n ℂ) (hp : ∀ i, (p i).IsHermitian)

include hp in
/-- The positive parent energy is exactly the Hilbert–Schmidt pairing
against the negative doubled generator. -/
theorem gaussianParentForm_eq_hs_energy (Y : Matrix n n ℂ) :
    (gaussianParentForm Q p Y : ℂ) =
      gaussianHSPairing Y (-(gaussianDoubledGenerator hQ p Y)) := by
  rw [gaussianParentForm_eq_neg_doubledGenerator hQ p hp, gaussianHSPairing]
  apply Complex.conj_eq_iff_re.mp
  rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_neg, neg_mul, mul_neg,
    Matrix.trace_neg, Matrix.trace_neg]
  exact congrArg Neg.neg (gaussianDoubledGenerator_hs_symm hQ p hp Y Y).symm

include hp in
/-- The fourth-root map identifies the parent energy with the KMS
Dirichlet form, with the sign of the observable generator reversed. -/
theorem gaussianParentForm_kmsSandwich (A : Matrix n n ℂ) :
    (gaussianParentForm Q p (kmsSandwich Q hQ A) : ℂ) =
      -kmsPairing Q hQ A (gaussianHeisenberg hQ p A) := by
  rw [gaussianParentForm_eq_hs_energy hQ p hp,
    gaussianDoubledGenerator_kmsSandwich hQ p hp, gaussianHSPairing,
    mul_neg, Matrix.trace_neg, kmsPairing_eq_trace_sandwich]

include hp in
/-- Every observable gives a real quotient. For a nonzero observable
the denominator is strictly positive by `kmsPairing_self_pos`. -/
theorem gaussianHeisenberg_kms_rayleigh (A : Matrix n n ℂ) :
    -kmsPairing Q hQ A (gaussianHeisenberg hQ p A) / kmsPairing Q hQ A A =
      ((gaussianParentForm Q p (kmsSandwich Q hQ A) /
        gaussianHSNormSq (kmsSandwich Q hQ A) : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, gaussianParentForm_kmsSandwich hQ p hp,
    kmsPairing_eq_trace_sandwich Q hQ A A, trace_conjTranspose_mul_eq_gaussianHSNormSq]

end Energy

/-- The minimum in Hilbert–Schmidt coordinates is attained. Its witness
comes from a centered unit eigenvector for the exact finite-volume gap. -/
theorem tfimGaussianKMSGap_isLeast_parent (L : ℕ) (b : Boundary) (K g : ℝ)
    (hL : 0 < L) :
    let hQ := hamiltonian_isHermitian L b K g
    IsLeast {r : ℝ | ∃ Y : SpinCutMatrix (Site L), Y ≠ 0 ∧
      gaussianHSPairing (gibbsSqrt _ hQ) Y = 0 ∧
      gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y / gaussianHSNormSq Y = r}
      (tfimGaussianKMSGap L b K g) := by
  intro hQ
  have energy (Y : SpinCutMatrix (Site L)) :
      -(inner ℂ (gaussianVectorizeEquiv _ Y)
        (tfimGaussianVectorGenerator L b K g (gaussianVectorizeEquiv _ Y))).re =
          gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y := by
    rw [tfimGaussianVectorGenerator, gaussianVectorGenerator_vec, gaussianVectorize_inner,
      gaussianHSPairing, gaussianParentForm_eq_neg_doubledGenerator hQ _ (pauliProposals_isHermitian L),
      mul_neg, Matrix.trace_neg, Complex.neg_re]
  constructor
  · obtain ⟨v, hv, hΩ, he⟩ := tfim_gap_unit_vector L b K g hL
    obtain ⟨Y, rfl⟩ := (gaussianVectorizeEquiv _).surjective v
    have hn : gaussianHSNormSq Y = 1 := by rw [← gaussianVectorize_norm_sq, hv, one_pow]
    rw [tfimGaussianGibbsVector, gaussianVectorize_inner] at hΩ
    refine ⟨Y, ?_, hΩ, ?_⟩
    · exact fun h => one_ne_zero (hn.symm.trans ((gaussianHSNormSq_eq_zero_iff Y).mpr h))
    · rw [hn, div_one, ← energy, he]
  · rintro r ⟨Y, hY, hΩ, rfl⟩
    have hpos := (gaussianHSNormSq_nonneg Y).lt_of_ne
      (Ne.symm (mt (gaussianHSNormSq_eq_zero_iff Y).mp hY))
    have hv : inner ℂ (tfimGaussianGibbsVector L b K g) (gaussianVectorizeEquiv _ Y) = 0 := by
      rw [tfimGaussianGibbsVector, gaussianVectorize_inner]
      exact hΩ
    have hb := (tfimGaussianKMSGap_characterization L b K g hL).2.2.1 _ hv
    rw [gaussianVectorize_norm_sq, energy] at hb
    exact (le_div_iff₀ hpos).mpr hb

/-- Variational definition of the exact KMS gap for either TFIM boundary.
The two sets of Rayleigh quotients agree under the fourth-root sandwich.
Their common positive minimum is the infimum over all nonzero observables
with vanishing Gibbs mean. Both quotient equalities hold in ℂ. -/
theorem tfimGaussianKMSGap_variational (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    let hQ := hamiltonian_isHermitian L b K g
    let D := {r : ℝ | ∃ Y : SpinCutMatrix (Site L), Y ≠ 0 ∧
      gaussianHSPairing (gibbsSqrt _ hQ) Y = 0 ∧
      gaussianHSPairing Y (-(gaussianDoubledGenerator hQ (pauliProposals L) Y)) /
        (gaussianHSNormSq Y : ℂ) = (r : ℂ)}
    let U := {r : ℝ | ∃ A : SpinCutMatrix (Site L), A ≠ 0 ∧
      (gibbsState _ hQ * A).trace = 0 ∧
      -kmsPairing _ hQ A (tfimGaussianHeisenberg L b K g A) / kmsPairing _ hQ A A = (r : ℂ)}
    0 < tfimGaussianKMSGap L b K g ∧
      IsLeast D (tfimGaussianKMSGap L b K g) ∧ D = U ∧
      tfimGaussianKMSGap L b K g = sInf U := by
  intro hQ D U
  have hp := pauliProposals_isHermitian L
  have hm : IsLeast D (tfimGaussianKMSGap L b K g) := by
    simp only [D, ← gaussianParentForm_eq_hs_energy hQ _ hp,
      ← Complex.ofReal_div, Complex.ofReal_inj]
    exact tfimGaussianKMSGap_isLeast_parent L b K g hL
  have heq : D = U := by
    let W := kmsSandwichEquiv _ hQ
    ext r
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, W.surjective.exists]
    apply exists_congr
    intro A
    rw [map_ne_zero_iff W W.injective]
    unfold W
    rw [kmsSandwichEquiv_apply, ← kmsSandwich_one _ hQ,
      gaussianHSPairing, ← kmsPairing_eq_trace_sandwich, kmsPairing_one_left,
      ← gaussianParentForm_eq_hs_energy hQ _ hp, tfimGaussianHeisenberg,
      gaussianHeisenberg_kms_rayleigh hQ _ hp, Complex.ofReal_div]
  refine ⟨(tfimGaussianKMSGap_characterization L b K g hL).1, hm, heq, ?_⟩
  rw [← heq, hm.csInf_eq]

end TFIMCKG
