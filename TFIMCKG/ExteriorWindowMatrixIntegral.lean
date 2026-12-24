module
public import TFIMCKG.ExteriorGaussianWindow
public import TFIMCKG.ExteriorPhysicalProposalTail

/-! The same compact-window Bochner integral in the Frobenius and spectral
matrix norms. It is identified by literal matrix entries rather than
by using a volume-dependent norm-equivalence in a bound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
def exteriorFrobWindowIntegral (f : ℝ→Matrix n n ℂ) (W : ℝ) : Matrix n n ℂ :=
  ∫ z in Icc (-W) W,f z

open scoped Matrix.Norms.L2Operator in
def exteriorSpectralWindowIntegral (f : ℝ→Matrix n n ℂ) (W : ℝ) : Matrix n n ℂ :=
  ∫ z in Icc (-W) W,f z

def exteriorMatrixEntry (i j : n) : Matrix n n ℂ→ₗ[ℂ]ℂ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Matrix.Norms.Frobenius in
def exteriorFrobWindowIntegrable (f : ℝ→Matrix n n ℂ) (W : ℝ) : Prop := by
  letI G : NormedAddCommGroup (Matrix n n ℂ) := Matrix.frobeniusNormedAddCommGroup
  letI : TopologicalSpace (Matrix n n ℂ) := G.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  exact IntegrableOn f (Icc (-W) W)

open scoped Matrix.Norms.L2Operator in
def exteriorSpectralWindowIntegrable (f : ℝ→Matrix n n ℂ) (W : ℝ) : Prop := IntegrableOn f (Icc (-W) W)

open scoped Matrix.Norms.Frobenius in
theorem exteriorFrobWindowIntegral_apply (f : ℝ→Matrix n n ℂ)
    (W : ℝ) (hf : exteriorFrobWindowIntegrable f W)
    (i j : n) : exteriorFrobWindowIntegral f W i j=∫ z in Icc (-W) W,f z i j := by
  let E := (exteriorMatrixEntry i j).toContinuousLinearMap
  exact (E.integral_comp_comm hf).symm

open scoped Matrix.Norms.L2Operator in
theorem exteriorSpectralWindowIntegral_apply (f : ℝ→Matrix n n ℂ)
    (W : ℝ) (hf : exteriorSpectralWindowIntegrable f W)
    (i j : n) : exteriorSpectralWindowIntegral f W i j=∫ z in Icc (-W) W,f z i j := by
  let E := (exteriorMatrixEntry i j).toContinuousLinearMap
  exact (E.integral_comp_comm hf).symm

theorem exteriorWindowIntegral_compatible (f : ℝ→Matrix n n ℂ) (W : ℝ)
    (hF : exteriorFrobWindowIntegrable f W) (hS : exteriorSpectralWindowIntegrable f W) :
    exteriorFrobWindowIntegral f W=exteriorSpectralWindowIntegral f W := by
  ext i j
  rw [exteriorFrobWindowIntegral_apply f W hF,exteriorSpectralWindowIntegral_apply f W hS]

end TFIMCKG
