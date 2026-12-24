module
public import TFIMCKG.ExteriorFarCentralDuhamel
public import TFIMCKG.ExteriorLRPairedSupport
public import TFIMCKG.ExteriorThermalCutFactors
import all TFIMCKG.ExteriorLRPairedSupport

/-! Literal paired left/right real-time history multipliers. The physical
right action uses transpose and hence reverses real time. The signed
clocks both act on the same paired collar with no tensor-dimension fee. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator Kronecker
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix representing actual left or right multiplication in the
same column-first paired basis as the canonical LR twirl. -/
def exteriorFarPairedMultiplier (left : Bool) (A : SpinCutMatrix ι) : SpinCutMatrix (ι×Bool) :=
  (regionalMatrixReindex (physicalDoubledRegister ι)).symm
    (if left then (1:SpinCutMatrix ι)⊗ₖA else Aᵀ⊗ₖ(1:SpinCutMatrix ι))

theorem exterior_far_spinCut_transpose {S : Set ι} {A : SpinCutMatrix ι}
    (hA : A∈spinCutAlgebra S) :
    Aᵀ∈spinCutAlgebra S := by
  refine Algebra.adjoin_induction (p:=fun M _=>Mᵀ∈spinCutAlgebra S) ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨x,hx,rfl|rfl⟩
    · rw [show (pauliX x)ᵀ=pauliX x from exterior_lr_paired_xz_transpose x false]
      exact pauliX_mem_spinCutAlgebra hx
    · rw [show (pauliZ x)ᵀ=pauliZ x from exterior_lr_paired_xz_transpose x true]
      exact pauliZ_mem_spinCutAlgebra hx
  · intro c
    rw [Algebra.algebraMap_eq_smul_one,Matrix.transpose_smul,Matrix.transpose_one]
    exact (spinCutAlgebra S).smul_mem (spinCutAlgebra S).one_mem c
  · intro X Y _ _ hX hY
    rw [Matrix.transpose_add]
    exact (spinCutAlgebra S).add_mem hX hY
  · intro X Y _ _ hX hY
    rw [Matrix.transpose_mul]
    exact (spinCutAlgebra S).mul_mem hY hX

theorem exterior_far_paired_multiplier_supported (left : Bool) (S : Finset ι)
    {A : SpinCutMatrix ι} (hA : A∈spinCutAlgebra (S:Set ι)) :
    exteriorFarPairedMultiplier left A∈spinCutAlgebra (excitationPairedSet S:Set (ι×Bool)) := by
  cases left
  · exact physicalPairedKronecker_mem S (exterior_far_spinCut_transpose hA) (spinCutAlgebra _).one_mem
  · exact physicalPairedKronecker_mem S (spinCutAlgebra _).one_mem hA

theorem exterior_far_paired_multiplier_eq (left : Bool) (A : SpinCutMatrix ι) :
    exteriorLRPairedMap ι (exteriorFarPairedMultiplier left A)=exteriorMultiplier left A := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv _).surjective v
  have haux (C P : SpinCutMatrix ι) :
      Matrix.toEuclideanCLM (𝕜:=ℂ) (C⊗ₖP) (gaussianVectorizeEquiv _ Y)=
        gaussianVectorizeEquiv _ (P*Y*Cᵀ) := by
    have he := congrArg (fun B=>Matrix.toEuclideanLin B (gaussianVectorizeEquiv _ Y))
      (physicalTwoSidedMatrix C P)
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at he
    exact he.symm
  change Matrix.toEuclideanCLM (𝕜:=ℂ) ((regionalMatrixReindex (physicalDoubledRegister ι))
    ((regionalMatrixReindex (physicalDoubledRegister ι)).symm
      (if left then (1:SpinCutMatrix ι)⊗ₖA else Aᵀ⊗ₖ(1:SpinCutMatrix ι))))
      (gaussianVectorizeEquiv _ Y)=_
  rw [StarAlgEquiv.apply_symm_apply,exteriorMultiplier_apply]
  cases left <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,haux,Matrix.transpose_transpose,
      Matrix.transpose_one,one_mul,mul_one]

theorem exterior_far_paired_multiplier_norm (left : Bool) (A : SpinCutMatrix ι) :
    ‖exteriorFarPairedMultiplier left A‖≤‖A‖ := by
  rw [←exterior_lr_pairedMap_norm,exterior_far_paired_multiplier_eq]
  exact exterior_multiplier_norm_le left A

theorem exterior_far_transpose_heisenberg (Q A : SpinCutMatrix ι) (t : ℝ) :
    (heisenbergTime Q A t)ᵀ=heisenbergTime Qᵀ Aᵀ (-t) := by
  simp only [heisenbergTime,Matrix.transpose_mul,←Matrix.exp_transpose,Matrix.transpose_smul,
    Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,mul_assoc]

private theorem exterior_far_algHom_heisenberg {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (E : Matrix n n ℂ→ₐ[ℂ]Matrix m m ℂ) (Q A : Matrix n n ℂ) (t : ℝ) :
    E (heisenbergTime Q A t)=heisenbergTime (E Q) (E A) t := by
  have he : Continuous E := E.toLinearMap.continuous_of_finiteDimensional
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℂ _
  simp only [heisenbergTime,map_mul,NormedSpace.map_exp E he,map_smul]

theorem exterior_far_paired_history_exact (left : Bool) (Q A : SpinCutMatrix ι) (t : ℝ) :
    exteriorFarPairedMultiplier left (heisenbergTime Q A t)=
      heisenbergTime (exteriorFarPairedMultiplier left Q) (exteriorFarPairedMultiplier left A)
        (if left then t else -t) := by
  let R := (regionalMatrixReindex (physicalDoubledRegister ι)).symm.toAlgEquiv.toAlgHom
  cases left
  · let E := R.comp (spinLeftTensorAlgHom (i:=SpinConfig ι) (o:=SpinConfig ι))
    change E ((heisenbergTime Q A t)ᵀ)=heisenbergTime (E Qᵀ) (E Aᵀ) (-t)
    rw [exterior_far_transpose_heisenberg]
    exact exterior_far_algHom_heisenberg E _ _ _
  · let E := R.comp (spinRightTensorAlgHom (i:=SpinConfig ι) (o:=SpinConfig ι))
    change E (heisenbergTime Q A t)=heisenbergTime (E Q) (E A) t
    exact exterior_far_algHom_heisenberg E _ _ _

end TFIMCKG
