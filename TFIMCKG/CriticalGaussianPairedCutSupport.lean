module
public import TFIMCKG.CriticalGaussianJumpLocalCutEstimate
public import TFIMCKG.ExteriorLRCutShells
public import TFIMCKG.SpinBallGrowth
import all TFIMCKG.PhysicalPairedTensor
import all TFIMCKG.SpinDoubledAlgebra

/-! The actual two-ended cut jump and its adjoint are supported on
both paired copies of the same physical open ball. The right factor
is transposed, not conjugate-transposed, under the column convention. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical CStarAlgebra Matrix Matrix.Norms.L2Operator Kronecker

variable {s : Type*} [Fintype s] [DecidableEq s]

def criticalGaussianPairedTwoEndedMatrix (A B : SpinCutMatrix s) : SpinCutMatrix (s×Bool) :=
  (regionalMatrixReindex (physicalDoubledRegister s)).symm
    (((1:SpinCutMatrix s)⊗ₖA)-(Bᵀ⊗ₖ(1:SpinCutMatrix s)))

theorem criticalGaussianPairedTwoEndedMatrix_local
    (X : Finset s) (A B : SpinCutMatrix s)
    (hA : A∈spinCutAlgebra (X:Set s)) (hB : B∈spinCutAlgebra (X:Set s)) :
    criticalGaussianPairedTwoEndedMatrix A B∈spinCutAlgebra (excitationPairedSet X:Set (s×Bool)) := by
  have hBt : Bᵀ∈spinCutAlgebra (X:Set s) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      spinEntryStar_mem X (cutAdjoint_mem hB)
  unfold criticalGaussianPairedTwoEndedMatrix
  rw [map_sub]
  apply (spinCutAlgebra (excitationPairedSet X:Set (s×Bool))).sub_mem
  · exact physicalPairedKronecker_mem X (spinCutAlgebra (X:Set s)).one_mem hA
  · exact physicalPairedKronecker_mem X hBt (spinCutAlgebra (X:Set s)).one_mem

private theorem criticalPairedKron_action
    (P C Y : SpinCutMatrix s) :
    Matrix.toEuclideanCLM (n:=SpinConfig s×SpinConfig s) (𝕜:=ℂ) (C⊗ₖP) (gaussianVectorizeEquiv (SpinConfig s) Y)=
      gaussianVectorizeEquiv (SpinConfig s) (P*Y*Cᵀ) := by
  have he := congrArg Matrix.toEuclideanLin (physicalTwoSidedMatrix C P)
  simp only [LinearEquiv.apply_symm_apply] at he
  change ((Matrix.toEuclideanCLM (n:=SpinConfig s×SpinConfig s) (𝕜:=ℂ) (C⊗ₖP)).toLinearMap (gaussianVectorizeEquiv (SpinConfig s) Y))=_
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,←he,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]
  rfl

theorem criticalGaussianPairedTwoEndedMatrix_action
    (A B Y : SpinCutMatrix s) :
    exteriorLRPairedMap s (criticalGaussianPairedTwoEndedMatrix A B)
      (gaussianVectorizeEquiv (SpinConfig s) Y)=
      gaussianVectorizeEquiv (SpinConfig s) (A*Y-Y*B) := by
  simp only [exteriorLRPairedMap,criticalGaussianPairedTwoEndedMatrix,StarAlgEquiv.trans_apply,
    StarAlgEquiv.apply_symm_apply,map_sub,sub_apply,criticalPairedKron_action,
    Matrix.transpose_one,Matrix.transpose_transpose,one_mul,mul_one]

def criticalGaussianPairedJumpMatrix (H A : SpinCutMatrix s) (v z : ℝ) :
    SpinCutMatrix (s×Bool) :=
  criticalGaussianPairedTwoEndedMatrix
    (heisenbergTime H (gaussianJump H A z) v)
    (heisenbergTime H (gaussianRightEndpoint H A z) v)

theorem criticalGaussianPairedJumpMatrix_eq_CKG (H A : SpinCutMatrix s) (v z : ℝ) :
    exteriorLRPairedMap s (criticalGaussianPairedJumpMatrix H A v z)=
      criticalGaussianParentJumpCLM H A v z := by
  ext W : 1
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv (SpinConfig s)).surjective W
  rw [criticalGaussianParentJumpCLM_vec]
  exact criticalGaussianPairedTwoEndedMatrix_action _ _ _

theorem criticalGaussianPairedJumpMatrix_support
    (X : Finset s) {H A : SpinCutMatrix s} (hH : H.IsHermitian)
    (hHs : H∈spinCutAlgebra (X:Set s)) (hA : A∈spinCutAlgebra (X:Set s)) (v z : ℝ) :
    let J := exteriorLRPairedMap s (criticalGaussianPairedJumpMatrix H A v z)
    exteriorDoubledLocalCLM (X:Set s) J ∧ exteriorDoubledLocalCLM (X:Set s) (star J) := by
  let V := spinCutAlgebra (X:Set s)
  have hL (t : ℝ) : heisenbergTime H (gaussianJump H A t) v∈V :=
    heisenbergTime_mem_spinCutAlgebra _ hHs (gaussianJump_mem_spinCutAlgebra _ hHs hA t) v
  have hR : heisenbergTime H (gaussianRightEndpoint H A z) v∈V := by
    rw [gaussianRightEndpoint_eq_shift hH]
    change heisenbergTime H ((Real.exp (z/2+1/4):ℝ)•gaussianJump H A (z+1)) v∈V
    rw [show heisenbergTime H ((Real.exp (z/2+1/4):ℝ)•gaussianJump H A (z+1)) v=
      (Real.exp (z/2+1/4):ℝ)•heisenbergTime H (gaussianJump H A (z+1)) v by
      simp only [heisenbergTime,Matrix.mul_smul,Matrix.smul_mul]]
    exact (V.toSubmodule.restrictScalars ℝ).smul_mem _ (hL _)
  let T := criticalGaussianPairedJumpMatrix H A v z
  have hT : T∈spinCutAlgebra (excitationPairedSet X:Set (s×Bool)) :=
    criticalGaussianPairedTwoEndedMatrix_local X _ _ (hL z) hR
  change exteriorDoubledLocalCLM _ (exteriorLRPairedMap s T) ∧
    exteriorDoubledLocalCLM _ (star (exteriorLRPairedMap s T))
  refine ⟨exterior_lr_paired_supported_to_clm _ hT,?_⟩
  rw [←map_star]
  exact exterior_lr_paired_supported_to_clm _ (cutAdjoint_mem hT)

theorem tfimCriticalDarkCutJump_support (L : ℕ) (b : Boundary) (K g : ℝ)
    (i : Site L) (r : ℕ) (hr : 0<r) (a : Fin 3) (v z : ℝ) :
    let X := spinLightConeBall b i r
    let J := tfimCriticalDarkCutJump L b K g i r a v z
    exteriorDoubledLocalCLM (X:Set (Site L)) J ∧ exteriorDoubledLocalCLM (X:Set (Site L)) (star J) := by
  let X := spinLightConeBall b i r
  let H := spinInteriorHamiltonian (bonds L b) X K g
  have hx : i∈X := (mem_spinLightConeBall_iff_dist b i i r).mpr (by simpa)
  have hA : pauliProposals L (i,a)∈spinCutAlgebra (X:Set (Site L)) := by
    fin_cases a
    · exact pauliX_mem_spinCutAlgebra hx
    · exact pauliY_mem_spinCutAlgebra hx
    · exact pauliZ_mem_spinCutAlgebra hx
  have h := criticalGaussianPairedJumpMatrix_support X
    (isHermitian_spinInteriorHamiltonian (bonds L b) X K g)
    (spinInterior_mem (bonds L b) X K g) hA v z
  dsimp only at h ⊢
  simpa only [criticalGaussianPairedJumpMatrix_eq_CKG,tfimCriticalDarkCutJump,H,X] using h

end TFIMCKG
