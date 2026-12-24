module

public import TFIMCKG.Gibbs

/-! Explicit positive square root of the finite Gibbs state. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive Gibbs square root is the half-temperature Boltzmann weight
normalized by the square root of the original partition function. -/
def gibbsSqrt [Nonempty n] (Q : Matrix n n ℂ) (_hQ : Q.IsHermitian) : Matrix n n ℂ :=
  (Real.sqrt (partitionFunction Q))⁻¹ • gibbsWeight ((1 / 2 : ℝ) • Q)

/-- The positive fourth root of the normalized Gibbs matrix. -/
def gibbsFourthRoot [Nonempty n] (Q : Matrix n n ℂ) (_hQ : Q.IsHermitian) : Matrix n n ℂ :=
  (Real.sqrt (Real.sqrt (partitionFunction Q)))⁻¹ • gibbsWeight ((1 / 4 : ℝ) • Q)

variable [Nonempty n]

theorem gibbsSqrt_posDef (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    (gibbsSqrt Q hQ).PosDef := by
  apply Matrix.PosDef.smul
  · exact gibbsWeight_posDef _ (hQ.smul (by simp [IsSelfAdjoint]))
  · exact inv_pos.mpr (Real.sqrt_pos.2 (partitionFunction_pos Q hQ))

theorem gibbsSqrt_mul_self (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    gibbsSqrt Q hQ * gibbsSqrt Q hQ = gibbsState Q hQ := by
  unfold gibbsSqrt gibbsState
  rw [smul_mul_smul_comm]
  have hm : gibbsWeight ((1 / 2 : ℝ) • Q) * gibbsWeight ((1 / 2 : ℝ) • Q) =
      gibbsWeight Q := by
    unfold gibbsWeight
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1
    rw [← neg_add, ← add_smul]
    norm_num
  rw [hm, ← mul_inv, ← pow_two, Real.sq_sqrt (partitionFunction_pos Q hQ).le]

theorem gibbsFourthRoot_posDef (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    (gibbsFourthRoot Q hQ).PosDef := by
  apply Matrix.PosDef.smul
  · exact gibbsWeight_posDef _ (hQ.smul (by simp [IsSelfAdjoint]))
  · exact inv_pos.mpr (Real.sqrt_pos.2 (Real.sqrt_pos.2 (partitionFunction_pos Q hQ)))

theorem gibbsFourthRoot_mul_self (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    gibbsFourthRoot Q hQ * gibbsFourthRoot Q hQ = gibbsSqrt Q hQ := by
  unfold gibbsFourthRoot gibbsSqrt
  rw [smul_mul_smul_comm]
  have hm : gibbsWeight ((1 / 4 : ℝ) • Q) * gibbsWeight ((1 / 4 : ℝ) • Q) =
      gibbsWeight ((1 / 2 : ℝ) • Q) := by
    unfold gibbsWeight
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1
    rw [← neg_add, ← add_smul]
    norm_num
  rw [hm, ← mul_inv, ← pow_two, Real.sq_sqrt (Real.sqrt_nonneg _)]

end TFIMCKG
