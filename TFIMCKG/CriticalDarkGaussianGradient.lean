module
public import TFIMCKG.CriticalDarkParentLift
public import TFIMCKG.GaussianParentGram

/-! The original two-ended Gaussian CKG parent gradients are actual
doubled Hilbert-space jumps. They are individually dark and their
weighted adjoint-square quadratic form is exactly the original
doubled parent, in the original rate normalization. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder CStarAlgebra

section Gradient
variable {n : Type*} [Fintype n] [DecidableEq n]

def criticalGaussianParentGradientLinear (Q S : Matrix n n ℂ) (v z : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := gaussianParentGradient Q S v z
  map_add' X Y := by simp [gaussianParentGradient,Matrix.mul_add,Matrix.add_mul,sub_add_sub_comm]
  map_smul' a X := by simp [gaussianParentGradient,smul_sub]

def criticalGaussianParentJumpCLM (Q S : Matrix n n ℂ) (v z : ℝ) :
    EuclideanSpace ℂ (n×n) →L[ℂ] EuclideanSpace ℂ (n×n) :=
  ((gaussianVectorizeEquiv n).toLinearMap.comp
    ((criticalGaussianParentGradientLinear Q S v z).comp (gaussianVectorizeEquiv n).symm.toLinearMap)).toContinuousLinearMap

theorem criticalGaussianParentJumpCLM_vec (Q S : Matrix n n ℂ) (v z : ℝ) (Y : Matrix n n ℂ) :
    criticalGaussianParentJumpCLM Q S v z (gaussianVectorizeEquiv n Y)=
      gaussianVectorizeEquiv n (gaussianParentGradient Q S v z Y) := by
  change gaussianVectorizeEquiv n (gaussianParentGradient Q S v z
    ((gaussianVectorizeEquiv n).symm (gaussianVectorizeEquiv n Y)))=_
  rw [LinearEquiv.symm_apply_apply]

theorem criticalGaussianParentJumpCLM_dark [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S : Matrix n n ℂ) (v z : ℝ) :
    criticalGaussianParentJumpCLM Q S v z (gaussianVectorizeEquiv n (gibbsSqrt Q hQ))=0 := by
  rw [criticalGaussianParentJumpCLM_vec,gaussianParentGradient_gibbsSqrt hQ,map_zero]

theorem criticalGaussianParentJumpCLM_square (Q S : Matrix n n ℂ) (v z : ℝ) (Y : Matrix n n ℂ) :
    let J := criticalGaussianParentJumpCLM Q S v z
    let W := gaussianVectorizeEquiv n Y
    (inner ℂ W ((star J*J) W)).re=gaussianHSNormSq (gaussianParentGradient Q S v z Y) := by
  intro J W
  rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  change (inner ℂ (criticalGaussianParentJumpCLM Q S v z (gaussianVectorizeEquiv n Y))
    (criticalGaussianParentJumpCLM Q S v z (gaussianVectorizeEquiv n Y))).re=_
  rw [criticalGaussianParentJumpCLM_vec,gaussianVectorize_inner,gaussianHSPairing,trace_conjTranspose_mul_eq_gaussianHSNormSq,Complex.ofReal_re]

theorem criticalGaussianParentJumpCLM_energy {ι : Type*} [Fintype ι] [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ)
    (hp : ∀ a,(p a).IsHermitian) (W : EuclideanSpace ℂ (n×n)) :
    let J := fun (a : ι) (v z : ℝ)=>criticalGaussianParentJumpCLM Q (p a) v z
    (∑ a,∫ v : ℝ,gaussianParentTimeWeight v * ∫ z : ℝ,
      gaussianWeight z * (inner ℂ W ((star (J a v z)*J a v z) W)).re)=
      (inner ℂ W (((-gaussianVectorGenerator hQ p).toContinuousLinearMap) W)).re := by
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv n).surjective W
  dsimp only
  simp_rw [criticalGaussianParentJumpCLM_square]
  change gaussianParentForm Q p Y=(inner ℂ (gaussianVectorizeEquiv n Y)
    (-(gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n Y)))).re
  rw [gaussianVectorGenerator_vec,←map_neg,gaussianVectorize_inner]
  exact gaussianParentForm_eq_neg_doubledGenerator hQ p hp Y

end Gradient

def tfimCriticalDarkJump (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (a : Fin 3) (v z : ℝ) : TFIMCellOp L :=
  criticalGaussianParentJumpCLM (hamiltonian L b K g) (pauliProposals L (x,a)) v z

theorem tfimCriticalDarkJump_dark (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (a : Fin 3) (v z : ℝ) :
    tfimCriticalDarkJump L b K g x a v z
      (gaussianVectorizeEquiv _
        (gibbsSqrt (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)))=0 :=
  criticalGaussianParentJumpCLM_dark (hamiltonian_isHermitian L b K g)
    (pauliProposals L (x,a)) v z

theorem tfimCriticalDarkJump_siteEnergy (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (W : TFIMCellHilbert L) :
    let J := tfimCriticalDarkJump L b K g x
    (∑ a : Fin 3,∫ v : ℝ,gaussianParentTimeWeight v * ∫ z : ℝ,
      gaussianWeight z * (inner ℂ W ((star (J a v z)*J a v z) W)).re)=
      (inner ℂ W (tfimSiteParent L b K g x W)).re :=
  criticalGaussianParentJumpCLM_energy (hamiltonian_isHermitian L b K g)
    (fun a : Fin 3=>pauliProposals L (x,a)) (fun a=>pauliProposals_isHermitian L (x,a)) W

end TFIMCKG
