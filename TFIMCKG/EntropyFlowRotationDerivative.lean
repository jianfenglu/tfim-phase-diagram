module
public import TFIMCKG.EntropyFlowExactTrajectory
public import TFIMCKG.EntropyTransport
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! The tangent of the actual simultaneous unitary curve annihilates the
entropy differential. No analyticity or nonsingularity is required of Y. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators

/-- The default branch of CFC outside the self-adjoint locus is not
continuous at a general physical state. For ambient Fréchet derivatives,
extend through the real-linear Hermitian projection instead. -/
def entropyFlowHermitianPart {n : Type*} (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (1/2:ℂ) • (Y+Yᴴ)

theorem entropyFlowHermitianPart_of_isHermitian {n : Type*} {Y : Matrix n n ℂ}
    (hY : Y.IsHermitian) : entropyFlowHermitianPart Y=Y := by
  unfold entropyFlowHermitianPart
  rw [hY.eq,←two_smul ℂ Y,smul_smul]
  norm_num

def entropyFlowEntropyAmbient {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ×Matrix n n ℂ) : ℝ :=
  squaredTransportEntropy (entropyFlowHermitianPart X.1) (entropyFlowHermitianPart X.2)

theorem entropyFlowEntropyAmbient_of_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Y Ω : Matrix n n ℂ} (hY : Y.IsHermitian) (hΩ : Ω.IsHermitian) :
    entropyFlowEntropyAmbient (Y,Ω)=squaredTransportEntropy Y Ω := by
  unfold entropyFlowEntropyAmbient
  rw [entropyFlowHermitianPart_of_isHermitian hY,entropyFlowHermitianPart_of_isHermitian hΩ]

theorem entropyFlow_entropy_fderiv_rotation_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Y Ω B : Matrix n n ℂ} (hY : Y.IsHermitian) (hΩ : Ω.IsHermitian) (hB : Bᴴ=-B)
    (D : (Matrix n n ℂ×Matrix n n ℂ) →L[ℝ] ℝ)
    (hD : HasFDerivAt entropyFlowEntropyAmbient D (Y,Ω)) :
    D (B*Y-Y*B,B*Ω-Ω*B)=0 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let P (t : ℝ) := NormedSpace.exp (t • B)
  have hu (t : ℝ) : P t ∈ unitary (Matrix n n ℂ) := by
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    change ((t:ℝ) • B)ᴴ=-((t:ℝ) • B)
    rw [Matrix.conjTranspose_smul,star_trivial,hB,smul_neg]
  let U (t : ℝ) : ↥(unitary (Matrix n n ℂ)) := ⟨P t,hu t⟩
  have hP0 : P 0=1 := by simp [P]
  have hp : HasDerivAt P B 0 := by
    simpa only [P,zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const B (0:ℝ)
  have hd (A : Matrix n n ℂ) :
      HasDerivAt (fun t : ℝ=>P t*A*(P t)ᴴ) (B*A-A*B) 0 := by
    have hh := (hp.mul_const A).mul hp.star
    change HasDerivAt (fun t : ℝ=>P t*A*(P t)ᴴ)
      (B*A*(P 0)ᴴ+P 0*A*Bᴴ) 0 at hh
    simpa only [hP0,Matrix.conjTranspose_one,one_mul,mul_one,hB,Matrix.mul_neg,sub_eq_add_neg] using hh
  have hpair := (hd Y).prodMk (hd Ω)
  have hdiff : HasDerivAt (fun t : ℝ=>entropyFlowEntropyAmbient (P t*Y*(P t)ᴴ,P t*Ω*(P t)ᴴ))
      (D (B*Y-Y*B,B*Ω-Ω*B)) 0 := by
    apply hD.comp_hasDerivAt_of_eq 0 hpair
    simp only [hP0,Matrix.conjTranspose_one,one_mul,mul_one]
  have hConj (t : ℝ) {A : Matrix n n ℂ} (h : A.IsHermitian) :
      (P t*A*(P t)ᴴ).IsHermitian := by
    change (P t*A*(P t)ᴴ)ᴴ=P t*A*(P t)ᴴ
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,h.eq,mul_assoc]
  have hConst (t : ℝ) : entropyFlowEntropyAmbient (P t*Y*(P t)ᴴ,P t*Ω*(P t)ᴴ)=
      squaredTransportEntropy Y Ω :=
    (entropyFlowEntropyAmbient_of_hermitian (hConj t hY) (hConj t hΩ)).trans
      (squaredTransportEntropy_simultaneous_conjugation (U t) hY hΩ)
  simp only [hConst] at hdiff
  exact hdiff.unique (hasDerivAt_const _ _)

/-- Literal Bohr rotation in (5.5) and the matrix entropy coordinates. -/
theorem entropyFlow_actual_rotation_derivative_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q X Y Ω : Matrix n n ℂ} (hQ : Q.IsHermitian) (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (hΩ : Ω.IsHermitian)
    (D : (Matrix n n ℂ×Matrix n n ℂ) →L[ℝ] ℝ)
    (hD : HasFDerivAt entropyFlowEntropyAmbient D (Y,Ω)) :
    let B := entropyFlowRotation hQ X
    D (B*Y-Y*B,B*Ω-Ω*B)=0 :=
  entropyFlow_entropy_fderiv_rotation_zero hY hΩ (entropyFlowRotation_skew hQ hX) D hD

end TFIMCKG
