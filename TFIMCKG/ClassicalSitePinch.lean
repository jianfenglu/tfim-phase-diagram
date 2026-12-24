module
public import TFIMCKG.ClassicalPinchedEntropy
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! An involutive unitary dephasing step controls its exact local coherence entropy.
Only Klein's inequality is used: the symmetric sum is an identity. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem involution_trace_invariant (U : Matrix n n ℂ) (hU : U*U=1)
    (X B : Matrix n n ℂ) (hB : Commute U B) :
    ((U*X*U)*B).trace = (X*B).trace := by
  calc
    _ = (U*(X*(U*B))).trace := by simp only [mul_assoc]
    _ = ((X*(U*B))*U).trace := Matrix.trace_mul_comm _ _
    _ = (X*B).trace := by rw [hB.eq]; simp only [mul_assoc,hU,mul_one]

def involutionPinchDensity (U : Matrix n n ℂ) (hstar : Uᴴ=U) (hU : U*U=1)
    (ρ : FaithfulDensityMatrix n) : FaithfulDensityMatrix n where
  matrix := (1/2:ℝ) • (ρ.matrix + U*ρ.matrix*U)
  posDef := by
    let u : (Matrix n n ℂ)ˣ := ⟨U,U,hU,hU⟩
    have hu : IsUnit U := u.isUnit
    have h := ρ.posDef.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)
    rw [hstar] at h
    exact (ρ.posDef.add h).smul (by norm_num : (0:ℝ)<1/2)
  trace_one := by
    have h := involution_trace_invariant U hU ρ.matrix 1 (Commute.one_right _)
    simp only [mul_one] at h
    rw [Matrix.trace_smul,Matrix.trace_add,h,ρ.trace_one,Complex.real_smul]
    norm_num

theorem involutionPinch_commute (U : Matrix n n ℂ) (hstar : Uᴴ=U) (hU : U*U=1)
    (ρ : FaithfulDensityMatrix n) :
    Commute U (involutionPinchDensity U hstar hU ρ).matrix := by
  change U*((1/2:ℝ) • (ρ.matrix+U*ρ.matrix*U)) = ((1/2:ℝ) • (ρ.matrix+U*ρ.matrix*U))*U
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul]
  have h1 : U*(U*ρ.matrix*U)=ρ.matrix*U := by
    rw [←mul_assoc,←mul_assoc,hU,one_mul]
  have h2 : (U*ρ.matrix*U)*U=U*ρ.matrix := by rw [mul_assoc (U*ρ.matrix),hU,mul_one]
  rw [h1,h2,add_comm]

private theorem involutionPinch_trace_orthogonal (U : Matrix n n ℂ) (hstar : Uᴴ=U) (hU : U*U=1)
    (ρ : FaithfulDensityMatrix n) (B : Matrix n n ℂ) (hB : Commute U B) :
    ((ρ.matrix-(involutionPinchDensity U hstar hU ρ).matrix)*B).trace = 0 := by
  change ((ρ.matrix - ((1/2:ℝ) • (ρ.matrix+U*ρ.matrix*U)))*B).trace = 0
  rw [sub_mul,Matrix.trace_sub,Matrix.smul_mul,add_mul,Matrix.trace_smul,Matrix.trace_add,
    involution_trace_invariant U hU _ _ hB, Complex.real_smul]
  push_cast
  ring

theorem involutionPinch_dissipation_identity (U : Matrix n n ℂ) (hstar : Uᴴ=U) (hU : U*U=1)
    (ρ σ : FaithfulDensityMatrix n) (hσ : Commute U σ.matrix) :
    ((ρ.matrix-U*ρ.matrix*U)*(matrixLog ρ.matrix ρ.posDef-matrixLog σ.matrix σ.posDef)).trace.re =
    2*(umegakiEntropy ρ (involutionPinchDensity U hstar hU ρ) +
      umegakiEntropy (involutionPinchDensity U hstar hU ρ) ρ) := by
  let τ := involutionPinchDensity U hstar hU ρ
  let X := ρ.matrix-τ.matrix
  let l (s : FaithfulDensityMatrix n) := matrixLog s.matrix s.posDef
  have hτ : (X*l τ).trace = 0 := involutionPinch_trace_orthogonal U hstar hU ρ _
    (((involutionPinch_commute U hstar hU ρ).symm.cfc_real Real.log).symm)
  have hs : (X*l σ).trace = 0 := involutionPinch_trace_orthogonal U hstar hU ρ _
    ((hσ.symm.cfc_real Real.log).symm)
  have hsplit : umegakiEntropy ρ τ + umegakiEntropy τ ρ = (X*l ρ).trace.re := by
    have ht : (ρ.matrix*l τ).trace.re - (τ.matrix*l τ).trace.re = 0 := by
      simpa [X,sub_mul,Matrix.trace_sub] using congrArg Complex.re hτ
    simp only [umegakiEntropy,mul_sub,Matrix.trace_sub,Complex.sub_re,X,sub_mul]
    dsimp only [l] at ht ⊢
    linarith
  have hx : ρ.matrix-U*ρ.matrix*U = (2:ℝ) • X := by
    change ρ.matrix-U*ρ.matrix*U = (2:ℝ) • (ρ.matrix-(1/2:ℝ) • (ρ.matrix+U*ρ.matrix*U))
    rw [smul_sub,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
    norm_num [two_smul]
  change ((ρ.matrix - U*ρ.matrix*U)*(l ρ - l σ)).trace.re =
    2*(umegakiEntropy ρ τ+umegakiEntropy τ ρ)
  rw [hx,Matrix.smul_mul,mul_sub,Matrix.trace_smul,Matrix.trace_sub,hs,sub_zero,hsplit,
    Complex.real_smul,Complex.re_ofReal_mul]

theorem involutionPinch_coherence_lower (U : Matrix n n ℂ) (hstar : Uᴴ=U) (hU : U*U=1)
    (ρ σ : FaithfulDensityMatrix n) (hσ : Commute U σ.matrix) :
    2*umegakiEntropy ρ (involutionPinchDensity U hstar hU ρ) ≤
    ((ρ.matrix-U*ρ.matrix*U)*(matrixLog ρ.matrix ρ.posDef-matrixLog σ.matrix σ.posDef)).trace.re := by
  rw [involutionPinch_dissipation_identity U hstar hU ρ σ hσ]
  linarith [umegakiEntropy_nonneg (involutionPinchDensity U hstar hU ρ) ρ]

end TFIMCKG

