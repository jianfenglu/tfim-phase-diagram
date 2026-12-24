module

public import TFIMCKG.SpinBasis
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Resolve one mesh transfer according to the set of observed spins
that changed during this step. With the initial signs this records all
sampled values, and preserves the identity for the no-change record. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix.Norms.L2Operator

variable {ι : Type*}

def meshDiff (B : Finset ι) (y x : SpinConfig ι) : SpinConfig B :=
  fun i => Bool.xor (y i) (x i)

def meshMask (B : Finset ι) (a : SpinConfig B) (U : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) :
    Matrix (SpinConfig ι) (SpinConfig ι) ℂ :=
  Matrix.of fun y x => if meshDiff B y x = a then U y x else 0

@[simp] theorem meshMask_apply (B : Finset ι) (a : SpinConfig B)
    (U : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) (y x : SpinConfig ι) :
    meshMask B a U y x = if meshDiff B y x = a then U y x else 0 := rfl

variable [Fintype ι]

def meshMaskCLM (B : Finset ι) (a : SpinConfig B) :
    Matrix (SpinConfig ι) (SpinConfig ι) ℂ →L[ℝ] Matrix (SpinConfig ι) (SpinConfig ι) ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := meshMask B a
    map_add' := by
      intro X Y
      ext y x
      simp [meshMask_apply, ite_add_ite]
    map_smul' := by
      intro r X
      ext y x
      simp [meshMask_apply, smul_ite] }

@[simp] theorem meshMaskCLM_apply (B : Finset ι) (a : SpinConfig B)
    (U : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) :
    meshMaskCLM B a U = meshMask B a U := rfl

end TFIMCKG
