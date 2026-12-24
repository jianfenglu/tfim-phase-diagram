module

public import TFIMCKG.GaussianKMSSymmetry
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Exact Hilbert–Schmidt representation of the finite Gaussian CKG generator. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {ι : Type*} [Fintype ι]

/-- Multiplication by an invertible matrix on both sides is a linear equivalence. -/
def matrixSandwichEquiv (u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ :=
  (u.mulLeftLinearEquiv ℂ _).trans (u.mulRightLinearEquiv ℂ)

omit [Nonempty n] in
@[simp] theorem matrixSandwichEquiv_apply (u : (Matrix n n ℂ)ˣ) (A : Matrix n n ℂ) :
    matrixSandwichEquiv u A = (u : Matrix n n ℂ) * A * (u : Matrix n n ℂ) := rfl

/-- The positive-quarter-root sandwich is invertible on the full matrix algebra. -/
def kmsSandwichEquiv (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ :=
  matrixSandwichEquiv ((gibbsFourthRoot_posDef Q hQ).isUnit.unit)

@[simp] theorem kmsSandwichEquiv_apply (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) : kmsSandwichEquiv Q hQ A = kmsSandwich Q hQ A := by
  rw [kmsSandwichEquiv, matrixSandwichEquiv_apply, IsUnit.unit_spec]
  rfl

/-- The observable generator as a linear map, obtained by conjugating the
literal state generator by the positive-half-root sandwich. -/
def gaussianHeisenbergLinearMap {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let E := matrixSandwichEquiv ((gibbsSqrt_posDef Q hQ).isUnit.unit)
  E.symm.toLinearMap.comp ((gaussianGeneratorLinearMap hQ p).comp E.toLinearMap)

@[simp] theorem gaussianHeisenbergLinearMap_apply {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) (A : Matrix n n ℂ) :
    gaussianHeisenbergLinearMap hQ p A = gaussianHeisenberg hQ p A := by
  let E := matrixSandwichEquiv ((gibbsSqrt_posDef Q hQ).isUnit.unit)
  apply E.injective
  change E (E.symm (gaussianGenerator hQ p (E A))) = E (gaussianHeisenberg hQ p A)
  simp only [LinearEquiv.apply_symm_apply, E, matrixSandwichEquiv_apply, IsUnit.unit_spec]
  exact gaussianGenerator_gibbs_intertwining hQ p hp A

/-- The doubled generator, namely the literal Gaussian observable dynamics
conjugated into Hilbert–Schmidt coordinates. The positive parent Hamiltonian
in this representation uses its negative. -/
def gaussianDoubledGenerator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let E := kmsSandwichEquiv Q hQ
  E.toLinearMap.comp ((gaussianHeisenbergLinearMap hQ p).comp E.symm.toLinearMap)

@[simp] theorem gaussianDoubledGenerator_kmsSandwich {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (A : Matrix n n ℂ) :
    gaussianDoubledGenerator hQ p (kmsSandwich Q hQ A) =
      kmsSandwich Q hQ (gaussianHeisenberg hQ p A) := by
  let E := kmsSandwichEquiv Q hQ
  change E (gaussianHeisenbergLinearMap hQ p (E.symm (kmsSandwich Q hQ A))) = _
  have hA : E.symm (kmsSandwich Q hQ A) = A := by
    change (kmsSandwichEquiv Q hQ).symm (kmsSandwich Q hQ A) = A
    rw [← kmsSandwichEquiv_apply Q hQ A, LinearEquiv.symm_apply_apply]
  rw [hA, gaussianHeisenbergLinearMap_apply hQ p hp]
  exact kmsSandwichEquiv_apply Q hQ _

/-- The standard Hilbert–Schmidt pairing, conjugate-linear in the first slot. -/
def gaussianHSPairing (X Y : Matrix n n ℂ) : ℂ := (Xᴴ * Y).trace

/-- The exact doubled CKG generator is self-adjoint in the Hilbert–Schmidt pairing. -/
theorem gaussianDoubledGenerator_hs_symm {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (X Y : Matrix n n ℂ) :
    gaussianHSPairing X (gaussianDoubledGenerator hQ p Y) =
      gaussianHSPairing (gaussianDoubledGenerator hQ p X) Y := by
  obtain ⟨A, rfl⟩ := (kmsSandwichEquiv Q hQ).surjective X
  obtain ⟨B, rfl⟩ := (kmsSandwichEquiv Q hQ).surjective Y
  simp only [kmsSandwichEquiv_apply, gaussianDoubledGenerator_kmsSandwich hQ p hp,
    gaussianHSPairing, ← kmsPairing_eq_trace_sandwich]
  exact gaussianHeisenberg_kms_symm hQ p hp A B

@[simp] theorem kmsSandwich_one (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    kmsSandwich Q hQ 1 = gibbsSqrt Q hQ := by
  rw [kmsSandwich, mul_one, gibbsFourthRoot_mul_self]

/-- The doubled dynamics annihilates the square root of the Gibbs state. -/
@[simp] theorem gaussianDoubledGenerator_gibbsSqrt {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) :
    gaussianDoubledGenerator hQ p (gibbsSqrt Q hQ) = 0 := by
  rw [← kmsSandwich_one Q hQ, gaussianDoubledGenerator_kmsSandwich hQ p hp,
    gaussianHeisenberg_one, kmsSandwich, mul_zero, zero_mul]

/-- Exact one-dimensional kernel for the doubled dynamics with the original
Pauli proposals, at every finite TFIM parameter and either boundary condition. -/
theorem gaussianDoubledGenerator_pauli_eq_zero_iff (L : ℕ)
    {Q : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ} (hQ : Q.IsHermitian)
    (X : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    gaussianDoubledGenerator hQ (pauliProposals L) X = 0 ↔
      ∃ c : ℂ, X = c • gibbsSqrt Q hQ := by
  constructor
  · intro hX
    obtain ⟨A, rfl⟩ := (kmsSandwichEquiv Q hQ).surjective X
    rw [kmsSandwichEquiv_apply, gaussianDoubledGenerator_kmsSandwich hQ _ (pauliProposals_isHermitian L)] at hX
    have hA : gaussianHeisenberg hQ (pauliProposals L) A = 0 :=
      kmsSandwich_injective Q hQ (hX.trans (by simp [kmsSandwich]))
    obtain ⟨c, rfl⟩ := (gaussianPauliHeisenberg_eq_zero_iff L hQ A).mp hA
    exact ⟨c, by rw [map_smul, kmsSandwichEquiv_apply, kmsSandwich_one]⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, gaussianDoubledGenerator_gibbsSqrt hQ _ (pauliProposals_isHermitian L), smul_zero]


/-- Column-first matrix vectorization in the Euclidean space of ordered site pairs. -/
def gaussianVectorizeEquiv (n : Type*) [Fintype n] :
    Matrix n n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (n × n) where
  toFun M := WithLp.toLp 2 (fun p => M p.2 p.1)
  invFun v := Matrix.of (fun i j => WithLp.ofLp v (j, i))
  left_inv _ := rfl
  right_inv v := by
    apply WithLp.ofLp_injective
    funext p
    rcases p with ⟨i, j⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq n] [Nonempty n] in
/-- Vectorization identifies the Euclidean and Hilbert–Schmidt inner products. -/
theorem gaussianVectorize_inner (A B : Matrix n n ℂ) :
    inner ℂ (gaussianVectorizeEquiv n A) (gaussianVectorizeEquiv n B) =
      gaussianHSPairing A B := by
  change inner ℂ (WithLp.toLp 2 (fun p : n × n => A p.2 p.1))
    (WithLp.toLp 2 (fun p : n × n => B p.2 p.1)) = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, gaussianHSPairing,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

/-- The doubled Gaussian generator in literal Euclidean vector coordinates. -/
def gaussianVectorGenerator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) : EuclideanSpace ℂ (n × n) →ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
  let E := gaussianVectorizeEquiv n
  E.toLinearMap.comp ((gaussianDoubledGenerator hQ p).comp E.symm.toLinearMap)

@[simp] theorem gaussianVectorGenerator_vec {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n A) =
      gaussianVectorizeEquiv n (gaussianDoubledGenerator hQ p A) := by
  change gaussianVectorizeEquiv n (gaussianDoubledGenerator hQ p
    ((gaussianVectorizeEquiv n).symm (gaussianVectorizeEquiv n A))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Self-adjointness in the ordinary Euclidean inner product, in mathlib's
spectral-theorem interface. -/
theorem gaussianVectorGenerator_isSymmetric {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) :
    (gaussianVectorGenerator hQ p).IsSymmetric := by
  intro x y
  obtain ⟨A, rfl⟩ := (gaussianVectorizeEquiv n).surjective x
  obtain ⟨B, rfl⟩ := (gaussianVectorizeEquiv n).surjective y
  simp only [gaussianVectorGenerator_vec, gaussianVectorize_inner]
  exact (gaussianDoubledGenerator_hs_symm hQ p hp A B).symm

/-- Every eigenvalue of the exact doubled Gaussian generator is real. -/
theorem gaussianVectorGenerator_eigenvalue_real {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (gaussianVectorGenerator hQ p) μ) :
    star μ = μ :=
  (gaussianVectorGenerator_isSymmetric hQ p hp).conj_eigenvalue_eq_self hμ

end TFIMCKG
