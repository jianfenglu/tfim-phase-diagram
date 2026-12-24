module

public import TFIMCKG.GaussianPrimitivity
public import TFIMCKG.KMSPairing

/-! The exact KMS pairing symmetry for the observable Gaussian CKG generator. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {ι : Type*} [Fintype ι]

/-- KMS self-adjointness of the Gaussian observable generator in the exact
pairing from §1. The proposal family consists of Hermitian matrices. -/
theorem gaussianHeisenberg_kms_symm {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (A B : Matrix n n ℂ) :
    kmsPairing Q hQ A (gaussianHeisenberg hQ p B) =
      kmsPairing Q hQ (gaussianHeisenberg hQ p A) B := by
  let S := gibbsSqrt Q hQ
  have hi : gaussianGenerator hQ p (S*B*S) = S * gaussianHeisenberg hQ p B * S :=
    gaussianGenerator_gibbs_intertwining hQ p hp B
  calc
    _ = (Aᴴ * (S * gaussianHeisenberg hQ p B * S)).trace := by
      simp only [kmsPairing, S, mul_assoc]
    _ = (Aᴴ * gaussianGenerator hQ p (S*B*S)).trace := by rw [hi]
    _ = (gaussianHeisenberg hQ p Aᴴ * (S*B*S)).trace :=
      trace_mul_gaussianGenerator hQ p Aᴴ (S*B*S)
    _ = _ := by
      rw [← gaussianHeisenberg_conjTranspose]
      simp only [kmsPairing, S, mul_assoc]

end TFIMCKG
