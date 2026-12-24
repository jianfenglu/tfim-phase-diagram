module

public import TFIMCKG.GaussianSpectral

/-! Spectral nonpositivity for the literal CKG generator, obtained directly from
Gibbs stationarity and the exact carré du champ. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {ι : Type*} [Fintype ι]

private theorem trace_gibbs_square' {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) :
    ((Aᴴ * A) * gibbsState Q hQ).trace =
      (gaussianHSNormSq (A * gibbsSqrt Q hQ) : ℂ) := by
  let R := gibbsSqrt Q hQ
  have hR : Rᴴ = R := (gibbsSqrt_posDef Q hQ).isHermitian.eq
  rw [← trace_conjTranspose_mul_eq_gaussianHSNormSq, Matrix.conjTranspose_mul,
    ← gibbsSqrt_mul_self Q hQ]
  change ((Aᴴ * A) * (R * R)).trace = ((Rᴴ * Aᴴ) * (A * R)).trace
  rw [hR]
  simpa only [mul_assoc] using Matrix.trace_mul_cycle (Aᴴ * A) R R

/-- A nonzero observable with a real eigenvalue has nonpositive eigenvalue,
without assuming positivity of a constructed semigroup. -/
theorem gaussianHeisenberg_real_eigenvalue_nonpos {Q A : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (hA : A ≠ 0) {r : ℝ} (hev : gaussianHeisenberg hQ p A = (r : ℂ) • A) :
    r ≤ 0 := by
  let R := gibbsSqrt Q hQ
  let d := gaussianHSNormSq (A * R)
  have hR : IsUnit R := (gibbsSqrt_posDef Q hQ).isUnit
  have hd : 0 < d := by
    apply lt_of_le_of_ne (gaussianHSNormSq_nonneg _)
    intro hz
    have hzero : A * R = 0 * R := by
      rw [zero_mul]
      exact (gaussianHSNormSq_eq_zero_iff _).mp hz.symm
    exact hA (hR.mul_right_cancel hzero)
  have hevAdj : gaussianHeisenberg hQ p Aᴴ = (r : ℂ) • Aᴴ := by
    rw [← gaussianHeisenberg_conjTranspose hQ p, hev, Matrix.conjTranspose_smul]
    simp only [Complex.star_def, Complex.conj_ofReal]
  have hs : (gaussianHeisenberg hQ p (Aᴴ * A) * gibbsState Q hQ).trace = 0 := by
    rw [← trace_mul_gaussianGenerator hQ, gaussianGenerator_gibbsState_eq_zero hQ p hp,
      mul_zero, Matrix.trace_zero]
  have hex := trace_gaussianHeisenberg_carre_gibbs hQ p A
  rw [hev, hevAdj] at hex
  simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, Matrix.trace_sub, Matrix.trace_smul,
    hs, trace_gibbs_square' hQ, smul_eq_mul] at hex
  have hr : 0 - r * d - r * d = gaussianCommutatorEnergy Q p A R := by
    exact_mod_cast hex
  have hnn := gaussianCommutatorEnergy_nonneg Q p A R
  by_contra! h
  have hpd := mul_pos h hd
  linarith

/-- All eigenvalues of the literal doubled Gaussian generator are real and nonpositive. -/
theorem gaussianVectorGenerator_eigenvalue_nonpos {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (gaussianVectorGenerator hQ p) μ) :
    ∃ r : ℝ, μ = (r : ℂ) ∧ r ≤ 0 := by
  obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hx
  let E := gaussianVectorizeEquiv n
  let G := kmsSandwichEquiv Q hQ
  obtain ⟨X, rfl⟩ := E.surjective x
  obtain ⟨A, rfl⟩ := G.surjective X
  change gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n (kmsSandwichEquiv Q hQ A)) =
    μ • gaussianVectorizeEquiv n (kmsSandwichEquiv Q hQ A) at hx
  rw [gaussianVectorGenerator_vec, ← map_smul] at hx
  have hx' := E.injective hx
  change gaussianDoubledGenerator hQ p (kmsSandwichEquiv Q hQ A) = μ • kmsSandwichEquiv Q hQ A at hx'
  rw [kmsSandwichEquiv_apply, gaussianDoubledGenerator_kmsSandwich hQ p hp] at hx'
  have hx'' : G (gaussianHeisenberg hQ p A) = G (μ • A) := by
    rw [map_smul, kmsSandwichEquiv_apply, kmsSandwichEquiv_apply]
    exact hx'
  have heig := G.injective hx''
  have hA : A ≠ 0 := by
    intro h
    exact hx0 (by simp [h])
  have hr : μ = (μ.re : ℂ) := by
    apply Complex.ext
    · simp
    · have h := congrArg Complex.im (gaussianVectorGenerator_eigenvalue_real hQ p hp hμ)
      simp only [Complex.star_def, Complex.conj_im] at h
      simp only [Complex.ofReal_im]
      linarith
  rw [hr] at heig
  exact ⟨μ.re, hr, gaussianHeisenberg_real_eigenvalue_nonpos hQ p hp hA heig⟩

end TFIMCKG
