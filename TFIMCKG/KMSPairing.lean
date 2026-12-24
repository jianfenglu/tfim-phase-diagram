module

public import TFIMCKG.GibbsSquareRoot

/-! Exact KMS pairing and its Gibbs centering functional. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The manuscript's KMS pairing `Tr(A† √σ B √σ)`. -/
def kmsPairing (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (A B : Matrix n n ℂ) : ℂ :=
  (Aᴴ * gibbsSqrt Q hQ * B * gibbsSqrt Q hQ).trace

theorem kmsPairing_one_left (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (B : Matrix n n ℂ) :
    kmsPairing Q hQ 1 B = (gibbsState Q hQ * B).trace := by
  unfold kmsPairing
  rw [Matrix.conjTranspose_one, one_mul, Matrix.trace_mul_comm]
  rw [← mul_assoc, gibbsSqrt_mul_self]

@[simp] theorem kmsPairing_one_one (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    kmsPairing Q hQ 1 1 = 1 := by
  rw [kmsPairing_one_left, mul_one, gibbsState_trace]

theorem kmsPairing_conj_symm (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (A B : Matrix n n ℂ) :
    star (kmsPairing Q hQ A B) = kmsPairing Q hQ B A := by
  unfold kmsPairing
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (gibbsSqrt_posDef Q hQ).isHermitian.eq]
  rw [Matrix.trace_mul_comm]
  simp only [mul_assoc]

/-- The concrete similarity transform from observables to Hilbert--Schmidt matrices. -/
def kmsSandwich (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  gibbsFourthRoot Q hQ * A * gibbsFourthRoot Q hQ

theorem kmsPairing_eq_trace_sandwich (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (A B : Matrix n n ℂ) :
    kmsPairing Q hQ A B =
      ((kmsSandwich Q hQ A)ᴴ * kmsSandwich Q hQ B).trace := by
  unfold kmsPairing kmsSandwich
  let R := gibbsFourthRoot Q hQ
  have hR : Rᴴ = R := (gibbsFourthRoot_posDef Q hQ).isHermitian.eq
  change (Aᴴ * gibbsSqrt Q hQ * B * gibbsSqrt Q hQ).trace =
    ((R * A * R)ᴴ * (R * B * R)).trace
  simp only [Matrix.conjTranspose_mul, hR]
  rw [← gibbsFourthRoot_mul_self Q hQ]
  change (Aᴴ * (R * R) * B * (R * R)).trace =
    (R * (Aᴴ * R) * (R * B * R)).trace
  rw [mul_assoc R (Aᴴ * R), Matrix.trace_mul_comm R]
  simp only [mul_assoc]

theorem kmsSandwich_injective (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    Function.Injective (kmsSandwich Q hQ) := by
  intro A B h
  have hu : IsUnit (gibbsFourthRoot Q hQ) := (gibbsFourthRoot_posDef Q hQ).isUnit
  exact hu.mul_left_cancel (hu.mul_right_cancel h)

theorem kmsPairing_self_pos (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    {A : Matrix n n ℂ} (hA : A ≠ 0) : 0 < kmsPairing Q hQ A A := by
  rw [kmsPairing_eq_trace_sandwich]
  let M := kmsSandwich Q hQ A
  have hM : M ≠ 0 := by
    intro h
    apply hA
    apply kmsSandwich_injective Q hQ
    simpa [M, kmsSandwich] using h
  exact lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg
    (Ne.symm fun h => hM (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h))

end TFIMCKG
