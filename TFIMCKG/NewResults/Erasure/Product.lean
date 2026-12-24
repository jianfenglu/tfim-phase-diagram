module

public import TFIMCKG.ExteriorRegisterReindex
public import TFIMCKG.NewResults.Erasure.Cost

/-! Factorization of Gibbs powers across the internal cut in Appendix L.2.3, L5799. -/

public section
namespace TFIMCKG
open NormedSpace
open scoped Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n p c : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype p] [DecidableEq p] [Nonempty p] [Fintype c] [DecidableEq c] [Nonempty c]

omit [Nonempty p] [Nonempty c] in
private theorem exp_tensor_sum (A : Matrix p p ℂ) (B : Matrix c c ℂ) :
    exp ((A ⊗ₖ (1 : Matrix c c ℂ)) + ((1 : Matrix p p ℂ) ⊗ₖ B)) = exp A ⊗ₖ exp B := by
  let L := physicalIdleEmbedding (n := p) (m := c)
  let R := spinRightTensorAlgHom (i := p) (o := c)
  have h : Commute (L A) (R B) := by
    change (A ⊗ₖ (1 : Matrix c c ℂ)) * ((1 : Matrix p p ℂ) ⊗ₖ B) =
      ((1 : Matrix p p ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix c c ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
      one_mul, mul_one]
  let +nondep : NormedAlgebra ℚ (Matrix p p ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Matrix c c ℂ) := .restrictScalars ℚ ℂ _
  change exp (L A + R B) = _
  rw [Matrix.exp_add_of_commute _ _ h,
    ← map_exp L L.toAlgHom.toLinearMap.continuous_of_finiteDimensional A,
    ← map_exp R R.toLinearMap.continuous_of_finiteDimensional B]
  change (exp A ⊗ₖ (1 : Matrix c c ℂ)) * ((1 : Matrix p p ℂ) ⊗ₖ exp B) = _
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- After cutting the interaction across a prefix, every real power of the Gibbs
density factors, including the negative powers used in the dual norm. -/
theorem gibbsDensity_split_rpow (e : n ≃ p × c)
    (Q : Matrix n n ℂ) (P : Matrix p p ℂ) (C : Matrix c c ℂ)
    (hQ : Q.IsHermitian) (hP : P.IsHermitian) (hC : C.IsHermitian)
    (hsplit : exteriorRegisterReindex e Q =
      (P ⊗ₖ (1 : Matrix c c ℂ)) + ((1 : Matrix p p ℂ) ⊗ₖ C)) (s : ℝ) :
    exteriorRegisterReindex e ((gibbsDensity Q hQ).matrix ^ s) =
      ((gibbsDensity P hP).matrix ^ s) ⊗ₖ ((gibbsDensity C hC).matrix ^ s) := by
  have hExp (t : ℝ) : exteriorRegisterReindex e (exp (t • Q)) =
      exp (t • P) ⊗ₖ exp (t • C) := by
    rw [exteriorRegisterReindex_exp, LinearMapClass.map_smul_of_tower, hsplit, smul_add,
      ← Matrix.smul_kronecker, ← Matrix.kronecker_smul, exp_tensor_sum]
  have hw : exteriorRegisterReindex e (gibbsWeight Q) = gibbsWeight P ⊗ₖ gibbsWeight C := by
    simpa only [gibbsWeight, neg_one_smul] using hExp (-1)
  have hZ : partitionFunction Q = partitionFunction P * partitionFunction C := by
    apply Complex.ofReal_injective
    rw [← gibbsWeight_trace Q hQ, ← exteriorRegisterReindex_trace e, hw,
      Matrix.trace_kronecker, gibbsWeight_trace P hP, gibbsWeight_trace C hC, Complex.ofReal_mul]
  rw [gibbsDensity_rpow_exp, gibbsDensity_rpow_exp, gibbsDensity_rpow_exp,
    LinearMapClass.map_smul_of_tower, hExp, hZ,
    Real.log_mul (partitionFunction_pos P hP).ne' (partitionFunction_pos C hC).ne',
    mul_add, Real.exp_add, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

end TFIMCKG
