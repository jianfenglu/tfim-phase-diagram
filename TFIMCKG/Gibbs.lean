module

public import TFIMCKG.Hamiltonian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.PosDef

/-! The faithful normalized matrix Gibbs state in Eq. (1). -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive Boltzmann weight of the finite Hamiltonian. -/
def gibbsWeight (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (-Q)

/-- Real partition function, equal to the complex trace for Hermitian (Q). -/
def partitionFunction (Q : Matrix n n ℂ) : ℝ :=
  (gibbsWeight Q).trace.re

/-- Normalize the positive Boltzmann weight of a Hermitian Hamiltonian. -/
def gibbsState [Nonempty n] (Q : Matrix n n ℂ) (_hQ : Q.IsHermitian) : Matrix n n ℂ :=
  (partitionFunction Q)⁻¹ • gibbsWeight Q

theorem gibbsWeight_posDef (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    (gibbsWeight Q).PosDef := by
  let R : Matrix n n ℂ := (-1 / 2 : ℝ) • Q
  have hR : R.IsHermitian := hQ.smul (by simp [IsSelfAdjoint])
  have he : (NormedSpace.exp R).IsHermitian := hR.exp
  have hsum : R + R = -Q := by
    dsimp [R]
    rw [← add_smul]
    norm_num
  rw [gibbsWeight, ← hsum, Matrix.exp_add_of_commute R R (Commute.refl R)]
  have h := Matrix.PosDef.conjTranspose_mul_self (NormedSpace.exp R)
    (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp R))
  simpa only [he.eq] using h

theorem partitionFunction_pos [Nonempty n] (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    0 < partitionFunction Q :=
  (Complex.pos_iff.mp (gibbsWeight_posDef Q hQ).trace_pos).1

theorem gibbsWeight_trace [Nonempty n] (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    (gibbsWeight Q).trace = (partitionFunction Q : ℂ) := by
  have him := (Complex.pos_iff.mp (gibbsWeight_posDef Q hQ).trace_pos).2.symm
  apply Complex.ext
  · rfl
  · simpa using him

theorem gibbsState_posDef [Nonempty n] (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    (gibbsState Q hQ).PosDef :=
  (gibbsWeight_posDef Q hQ).smul (inv_pos.mpr (partitionFunction_pos Q hQ))

theorem gibbsState_trace [Nonempty n] (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    (gibbsState Q hQ).trace = 1 := by
  rw [gibbsState, Matrix.trace_smul, gibbsWeight_trace Q hQ]
  have hp : partitionFunction Q ≠ 0 := ne_of_gt (partitionFunction_pos Q hQ)
  have hc : (partitionFunction Q : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀ hc]

end TFIMCKG
