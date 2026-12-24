module

public import TFIMCKG.EntropyFinite
public import TFIMCKG.GaussianDetailedBalance
public import TFIMCKG.GaussianTrace

/-! Finite faithful-state entropy production for the exact generator. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {ι : Type*} [Fintype ι]

/-- The negative relative-entropy derivative expression of §1, in natural-log
units, evaluated at a faithful state. -/
def gaussianEntropyProduction {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) : ℝ :=
  -((gaussianGenerator hQ p ρ.matrix *
    (matrixLog ρ.matrix ρ.posDef -
      matrixLog (gibbsState Q hQ) (gibbsState_posDef Q hQ))).trace.re)

/-- The log partition term disappears by exact generator trace preservation. -/
theorem gaussianEntropyProduction_eq {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) :
    gaussianEntropyProduction hQ p ρ =
      -((gaussianGenerator hQ p ρ.matrix * (matrixLog ρ.matrix ρ.posDef + Q)).trace.re) := by
  unfold gaussianEntropyProduction
  rw [Matrix.mul_sub, Matrix.trace_sub,
    trace_mul_matrixLog_gibbsState_of_trace_eq_zero Q hQ _
      (trace_gaussianGenerator hQ p ρ.matrix)]
  rw [sub_neg_eq_add, Matrix.mul_add, Matrix.trace_add]

@[simp] theorem gaussianEntropyProduction_gibbsDensity {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) :
    gaussianEntropyProduction hQ p (gibbsDensity Q hQ) = 0 := by
  unfold gaussianEntropyProduction
  simp [gibbsDensity]

end TFIMCKG
