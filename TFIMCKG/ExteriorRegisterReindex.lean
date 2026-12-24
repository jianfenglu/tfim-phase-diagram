module
public import TFIMCKG.ExteriorClockExponentialBudget
public import TFIMCKG.AmplifiedFarFieldCut
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Transport of literal clock, density and Gaussian parent energy
under relabeling of the finite computational register. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def exteriorRegisterReindex (e : n ≃ m) : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_star' := by intro A; ext i j; rfl
    map_smul' := by intro c A; ext i j; rfl }

@[simp] theorem exteriorRegisterReindex_apply (e : n ≃ m) (A : Matrix n n ℂ) (i j : m) :
    exteriorRegisterReindex e A i j=A (e.symm i) (e.symm j) := rfl

@[simp] theorem exteriorRegisterReindex_trace (e : n ≃ m) (A : Matrix n n ℂ) :
    (exteriorRegisterReindex e A).trace=A.trace := by
  unfold Matrix.trace
  exact e.symm.sum_comp (fun i=>A i i)

theorem exteriorRegisterReindex_hs (e : n ≃ m) (A : Matrix n n ℂ) :
    cutHSNorm (exteriorRegisterReindex e A)=cutHSNorm A := by
  apply (sq_eq_sq₀ (cutHSNorm_nonneg _) (cutHSNorm_nonneg _)).mp
  rw [cutHSNorm_sq,cutHSNorm_sq]
  apply Complex.ofReal_injective
  rw [←trace_conjTranspose_mul_eq_gaussianHSNormSq,←trace_conjTranspose_mul_eq_gaussianHSNormSq]
  change ((exteriorRegisterReindex e A)ᴴ * exteriorRegisterReindex e A).trace=(Aᴴ*A).trace
  rw [show (exteriorRegisterReindex e A)ᴴ = exteriorRegisterReindex e Aᴴ from (map_star _ A).symm,
    ←map_mul,exteriorRegisterReindex_trace]

def exteriorReindexDensity (e : n ≃ m) (r : FaithfulDensityMatrix n) : FaithfulDensityMatrix m :=
  { matrix := exteriorRegisterReindex e r.matrix
    posDef := r.posDef.submatrix e.symm.injective
    trace_one := (exteriorRegisterReindex_trace e r.matrix).trans r.trace_one }

theorem exteriorRegisterReindex_cfc (e : n ≃ m) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (f : ℝ→ℝ) :
    exteriorRegisterReindex e (cfc f A)=cfc f (exteriorRegisterReindex e A) := by
  let R := (exteriorRegisterReindex e).toStarAlgHom
  have hf : ContinuousOn f (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  exact R.map_cfc _ _ hf R.toAlgHom.toLinearMap.continuous_of_finiteDimensional hA
    (physicalEmbedding_hermitian R hA)

theorem exteriorReindexDensity_log (e : n ≃ m) (r : FaithfulDensityMatrix n) :
    exteriorRegisterReindex e (matrixLog r.matrix r.posDef) =
      matrixLog (exteriorReindexDensity e r).matrix (exteriorReindexDensity e r).posDef :=
  exteriorRegisterReindex_cfc e r.posDef.isHermitian _

theorem exteriorReindexDensity_sqrt (e : n ≃ m) (r : FaithfulDensityMatrix n) :
    exteriorRegisterReindex e (CFC.sqrt r.matrix)=CFC.sqrt (exteriorReindexDensity e r).matrix := by
  rw [CFC.sqrt_eq_cfc, CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ r.matrix r.posDef.posSemidef.nonneg,
    cfc_nnreal_eq_real _ _ (exteriorReindexDensity e r).posDef.posSemidef.nonneg]
  exact exteriorRegisterReindex_cfc e r.posDef.isHermitian _

theorem exteriorRegisterReindex_heisenberg (e : n ≃ m) (Q A : Matrix n n ℂ) (t : ℝ) :
    exteriorRegisterReindex e (heisenbergTime Q A t)=
      heisenbergTime (exteriorRegisterReindex e Q) (exteriorRegisterReindex e A) t :=
  physicalEmbedding_heisenbergTime (exteriorRegisterReindex e).toStarAlgHom Q A t

open scoped Matrix.Norms.Operator in
theorem exteriorRegisterReindex_jump (e : n ≃ m) (Q A : Matrix n n ℂ) (z : ℝ) :
    exteriorRegisterReindex e (gaussianJump Q A z)=
      gaussianJump (exteriorRegisterReindex e Q) (exteriorRegisterReindex e A) z := by
  let R := exteriorRegisterReindex e
  let F (θ : ℝ) := ((gaussianNormalization : ℂ) *
    Complex.exp (-((θ : ℂ)^2) - Complex.I * (z : ℂ) * (θ : ℂ))) • heisenbergTime Q A θ
  let T := R.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
  change T (∫ θ, F θ)=_
  refine (T.integral_comp_comm F).symm.trans ?_
  unfold gaussianJump
  apply integral_congr_ae
  filter_upwards [] with θ
  change R (F θ)=_
  rw [show R (F θ)=((gaussianNormalization : ℂ) *
    Complex.exp (-((θ : ℂ)^2) - Complex.I * (z : ℂ) * (θ : ℂ))) • R (heisenbergTime Q A θ) from map_smul ..]
  rw [exteriorRegisterReindex_heisenberg e]

open scoped Matrix.Norms.Operator in
theorem exteriorRegisterReindex_exp (e : n ≃ m) (A : Matrix n n ℂ) :
    exteriorRegisterReindex e (NormedSpace.exp A)=NormedSpace.exp (exteriorRegisterReindex e A) := by
  let R := (exteriorRegisterReindex e).toStarAlgHom
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp R R.toAlgHom.toLinearMap.continuous_of_finiteDimensional A

theorem exteriorRegisterReindex_right (e : n ≃ m) (Q A : Matrix n n ℂ) (z : ℝ) :
    exteriorRegisterReindex e (gaussianRightEndpoint Q A z)=
      gaussianRightEndpoint (exteriorRegisterReindex e Q) (exteriorRegisterReindex e A) z := by
  simp only [gaussianRightEndpoint,map_mul,exteriorRegisterReindex_jump,exteriorRegisterReindex_exp,map_smul]

theorem exteriorRegisterReindex_gradient (e : n ≃ m) (Q A Y : Matrix n n ℂ) (v z : ℝ) :
    exteriorRegisterReindex e (gaussianParentGradient Q A v z Y)=
      gaussianParentGradient (exteriorRegisterReindex e Q) (exteriorRegisterReindex e A) v z
        (exteriorRegisterReindex e Y) := by
  simp only [gaussianParentGradient,map_sub,map_mul,exteriorRegisterReindex_heisenberg,
    exteriorRegisterReindex_jump,exteriorRegisterReindex_right]

theorem exteriorRegisterReindex_parent {ι : Type*} [Fintype ι] (e : n ≃ m)
    (Q Y : Matrix n n ℂ) (p : ι→Matrix n n ℂ) :
    gaussianParentForm (exteriorRegisterReindex e Q) (fun j=>exteriorRegisterReindex e (p j))
      (exteriorRegisterReindex e Y)=gaussianParentForm Q p Y := by
  unfold gaussianParentForm gaussianParentProposalForm gaussianParentGradientDensity
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [] with v
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [←exteriorRegisterReindex_gradient,←cutHSNorm_sq,exteriorRegisterReindex_hs]

theorem exteriorRegisterReindex_mismatch (e : n ≃ m) (Q X : Matrix n n ℂ)
    (r : FaithfulDensityMatrix n) (t : ℝ) :
    exteriorRegisterReindex e (exteriorMismatchLinear Q r t X) =
      exteriorMismatchLinear (exteriorRegisterReindex e Q) (exteriorReindexDensity e r) t
        (exteriorRegisterReindex e X) := by
  change exteriorRegisterReindex e ((heisenbergTime Q X t-
    heisenbergTime (matrixLog r.matrix r.posDef) X (-t))*CFC.sqrt r.matrix)=_
  simp only [map_mul,map_sub,exteriorRegisterReindex_heisenberg,exteriorReindexDensity_sqrt,exteriorReindexDensity_log]
  rfl

end TFIMCKG
