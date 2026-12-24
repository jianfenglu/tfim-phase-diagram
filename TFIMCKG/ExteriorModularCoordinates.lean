module
public import TFIMCKG.ExteriorModularSandwich
public import TFIMCKG.ExteriorPhaseTaylor
public import TFIMCKG.GaussianBohr

/-! Actual regularized matrix modular flow in the spectral coordinates of
the state. The coefficients use the physical eigenvalues and preserve
both the orientation and the right square-root weights. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n : Type*} [Fintype n] [DecidableEq n]

def exteriorEigenbasis (r : FaithfulDensityMatrix n) : unitary (Matrix n n ℂ) :=
  r.posDef.isHermitian.eigenvectorUnitary

def exteriorEigenvalues (r : FaithfulDensityMatrix n) : n→ℝ :=
  r.posDef.isHermitian.eigenvalues

theorem exteriorEigenvalues_pos (r : FaithfulDensityMatrix n) (j : n) :
    0 < exteriorEigenvalues r j := r.posDef.eigenvalues_pos j

def exteriorBasisEntry (r : FaithfulDensityMatrix n) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  let U := (exteriorEigenbasis r : Matrix n n ℂ)
  Uᴴ*A*U

def exteriorFrequency (r : FaithfulDensityMatrix n) (j k : n) : ℝ :=
  Real.log (exteriorEigenvalues r j)-Real.log (exteriorEigenvalues r k)

def exteriorModularWeight (r : FaithfulDensityMatrix n) (A : Matrix n n ℂ) (j k : n) : ℝ :=
  exteriorEigenvalues r k * ‖exteriorBasisEntry r A j k‖^2

theorem exteriorBasis_restore (r : FaithfulDensityMatrix n) (A : Matrix n n ℂ) :
    let U := (exteriorEigenbasis r : Matrix n n ℂ)
    U*exteriorBasisEntry r A*Uᴴ=A := by
  intro U
  have h : U*Uᴴ=1 := Unitary.coe_mul_star_self (exteriorEigenbasis r)
  change U*(Uᴴ*A*U)*Uᴴ=A
  rw [show U*(Uᴴ*A*U)*Uᴴ=(U*Uᴴ)*A*(U*Uᴴ) by noncomm_ring,h,one_mul,mul_one]

theorem exteriorEigenbasis_sqrt (r : FaithfulDensityMatrix n) :
    let U := (exteriorEigenbasis r : Matrix n n ℂ)
    CFC.sqrt r.matrix=U*Matrix.diagonal (fun j => (Real.sqrt (exteriorEigenvalues r j):ℂ))*Uᴴ := by
  intro U
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ r.matrix r.posDef.posSemidef.nonneg, r.posDef.isHermitian.cfc_eq]
  change (U*Matrix.diagonal (fun j => ((NNReal.sqrt (exteriorEigenvalues r j).toNNReal:ℝ):ℂ)))*Uᴴ=_
  have h : (fun j => ((NNReal.sqrt (exteriorEigenvalues r j).toNNReal:ℝ):ℂ)) =
      (fun j => (Real.sqrt (exteriorEigenvalues r j):ℂ)) := by
    funext j
    unfold Real.sqrt
    rfl
  rw [h]

theorem exteriorEigenbasis_log (r : FaithfulDensityMatrix n) :
    let U := (exteriorEigenbasis r : Matrix n n ℂ)
    matrixLog r.matrix r.posDef=U*Matrix.diagonal (fun j => (Real.log (exteriorEigenvalues r j):ℂ))*Uᴴ :=
  matrixLog_eq_spectral r.matrix r.posDef

theorem exteriorEigenbasis_density (r : FaithfulDensityMatrix n) :
    let U := (exteriorEigenbasis r : Matrix n n ℂ)
    r.matrix=U*Matrix.diagonal (fun j => (exteriorEigenvalues r j:ℂ))*Uᴴ :=
  r.posDef.isHermitian.spectral_theorem

theorem exteriorModular_exp_ratios (r : FaithfulDensityMatrix n) (j k : n) :
    Real.exp (exteriorFrequency r j k)=exteriorEigenvalues r j/exteriorEigenvalues r k ∧
    Real.exp (-exteriorFrequency r j k)=exteriorEigenvalues r k/exteriorEigenvalues r j := by
  constructor
  · simp [exteriorFrequency,Real.exp_sub,Real.exp_log (exteriorEigenvalues_pos r _)]
  · rw [show -exteriorFrequency r j k=exteriorFrequency r k j by simp [exteriorFrequency]]
    simp [exteriorFrequency,Real.exp_sub,Real.exp_log (exteriorEigenvalues_pos r _)]

theorem exteriorEigenbasis_inverse_sqrt (r : FaithfulDensityMatrix n) :
    let U := (exteriorEigenbasis r : Matrix n n ℂ)
    let Z := U*Matrix.diagonal (fun j => ((Real.sqrt (exteriorEigenvalues r j):ℂ)⁻¹))*Uᴴ
    Z.IsHermitian ∧ Z*CFC.sqrt r.matrix=1 := by
  intro U Z
  have hv : Uᴴ*U=1 := Unitary.coe_star_mul_self (exteriorEigenbasis r)
  have hu : U*Uᴴ=1 := Unitary.coe_mul_star_self (exteriorEigenbasis r)
  let D := Matrix.diagonal (fun j => (Real.sqrt (exteriorEigenvalues r j):ℂ))
  let E := Matrix.diagonal (fun j => ((Real.sqrt (exteriorEigenvalues r j):ℂ)⁻¹))
  have he : Eᴴ=E := by
    simp [E,Matrix.diagonal_conjTranspose,Complex.star_def]
  have hed : E*D=1 := by
    rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (exteriorEigenvalues_pos r j)).ne')
  constructor
  · change (U*E*Uᴴ)ᴴ=U*E*Uᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,he,mul_assoc]
  · rw [exteriorEigenbasis_sqrt]
    change (U*E*Uᴴ)*(U*D*Uᴴ)=1
    rw [show (U*E*Uᴴ)*(U*D*Uᴴ)=U*(E*(Uᴴ*U)*D)*Uᴴ by noncomm_ring,hv,mul_one,hed,mul_one,hu]

end TFIMCKG
