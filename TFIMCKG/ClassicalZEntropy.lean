module
public import TFIMCKG.ClassicalSitePinch
public import TFIMCKG.ClassicalCoherenceForm
public import TFIMCKG.EntropyProduction
/-! Each physical zero-field Gaussian Z proposal, with the prescribed Gaussian
frequency integration, provides a one-site relative-entropy lower bound from
time zero on every faithful quantum input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem involution_jump_dissipator (U A : Matrix n n ℂ) (hU : Uᴴ=U) (h1 : U*U=1) (a : ℝ) :
    let J := (a:ℂ) • U
    J*A*Jᴴ - (1/2:ℂ) • ((Jᴴ*J)*A+A*(Jᴴ*J)) = a^2 • (U*A*U-A) := by
  dsimp only
  simp only [Matrix.conjTranspose_smul,hU,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,h1,mul_one,one_mul,
    RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_sub]
  module

private theorem tfim_Z_only_coherent (L : ℕ) (b : Boundary) (K : ℝ) (x : Site L) :
    gaussianCoherent (hamiltonian_isHermitian L b K 0) (fun _ : Unit => pauliZ x) = 0 := by
  let v (_ : Unit) (s : SpinConfig (Site L)) := (spin (s x):ℂ)
  let p (_ : Unit) : SpinConfig (Site L) → SpinConfig (Site L) := id
  have he : (fun _ : Unit => pauliZ x) = (fun j => classicalMonomial (p j) (v j)) := rfl
  rw [he]
  exact gaussianCoherent_classicalMonomial_zero _ _ (zeroField_hamiltonian_eq_diagonal L b K)
    p (fun _ _ => rfl) v

theorem tfim_single_Z_gaussianGenerator (L : ℕ) (b : Boundary) (K : ℝ) (x : Site L)
    (A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    gaussianGenerator (hamiltonian_isHermitian L b K 0) (fun _ : Unit => pauliZ x) A =
    classicalSingleFlipRate 0 • (pauliZ x*A*pauliZ x - A) := by
  simp only [gaussianGenerator,tfim_Z_only_coherent,zero_mul,mul_zero,sub_self,
    smul_zero,zero_add,Fintype.sum_unique,classical_z_jump,
    involution_jump_dissipator (pauliZ x) A (pauliZ_conjTranspose x) (pauliZ_mul_self x), smul_smul]
  rw [integral_smul_const]
  congr 1
  change _ = ∫ z : ℝ, gaussianWeight z * gaussianBohrCoefficient 0 z * gaussianBohrCoefficient 0 z
  congr 1
  funext z
  ring

theorem tfim_single_Z_entropy_identity (L : ℕ) (b : Boundary) (K : ℝ) (x : Site L)
    (ρ : FaithfulDensityMatrix (SpinConfig (Site L))) :
    let τ := involutionPinchDensity (pauliZ x) (pauliZ_conjTranspose x) (pauliZ_mul_self x) ρ
    gaussianEntropyProduction (hamiltonian_isHermitian L b K 0) (fun _ : Unit => pauliZ x) ρ =
    2*classicalSingleFlipRate 0*(umegakiEntropy ρ τ+umegakiEntropy τ ρ) := by
  let σ := gibbsDensity _ (hamiltonian_isHermitian L b K 0)
  let U := pauliZ x
  have hU : U = Matrix.diagonal (fun s => (spin (s x):ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [U,pauliZ,h]
  have hs : Commute U σ.matrix := by
    change U*gibbsState _ (hamiltonian_isHermitian L b K 0) = gibbsState _ (hamiltonian_isHermitian L b K 0)*U
    rw [hU,classical_gibbs_diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1; funext s; exact mul_comm _ _
  have H := involutionPinch_dissipation_identity U (pauliZ_conjTranspose x) (pauliZ_mul_self x) ρ σ hs
  unfold gaussianEntropyProduction
  rw [tfim_single_Z_gaussianGenerator,←neg_sub ρ.matrix (pauliZ x*ρ.matrix*pauliZ x),smul_neg,Matrix.neg_mul,
    Matrix.trace_neg,Complex.neg_re,neg_neg,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  dsimp only
  change classicalSingleFlipRate 0 * ((ρ.matrix-U*ρ.matrix*U)*
    (matrixLog ρ.matrix ρ.posDef-matrixLog σ.matrix σ.posDef)).trace.re = _
  rw [H]
  ring

theorem tfim_single_Z_entropy_lower (L : ℕ) (b : Boundary) (K : ℝ) (x : Site L)
    (ρ : FaithfulDensityMatrix (SpinConfig (Site L))) :
    2*classicalSingleFlipRate 0*umegakiEntropy ρ
      (involutionPinchDensity (pauliZ x) (pauliZ_conjTranspose x) (pauliZ_mul_self x) ρ) ≤
    gaussianEntropyProduction (hamiltonian_isHermitian L b K 0) (fun _ : Unit => pauliZ x) ρ := by
  rw [tfim_single_Z_entropy_identity]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (umegakiEntropy_nonneg _ _))
    (mul_nonneg (by norm_num) (classicalSingleFlipRate_pos _).le)

end TFIMCKG

