module
public import TFIMCKG.DisorderedManuscriptPath
public import TFIMCKG.ExteriorDoubledCutSupport

/-! The initial state on the literal manuscript path is zero-Hamiltonian;
local excitation complements therefore annihilate the Gibbs vector for
every Hermitian tilt exterior to the central site, without a norm cap. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def exteriorTiltOnsiteConjugation (A : SpinCutMatrix ι) :
    ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι :=
  exteriorMultiplier true A*exteriorMultiplier false A

def exteriorTiltVacuumComplement (i : ι) :
    ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι :=
  let X := exteriorTiltOnsiteConjugation (pauliX i)
  let Z := exteriorTiltOnsiteConjugation (pauliZ i)
  1-(1/4:ℂ) • (1+X+Z+X*Z)

theorem exterior_tilt_vacuum_complement_local (i : ι) :
    exteriorDoubledLocalCLM ({i}:Set ι) (exteriorTiltVacuumComplement i) := by
  have hX := pauliX_mem_spinCutAlgebra (Set.mem_singleton i)
  have hZ := pauliZ_mem_spinCutAlgebra (Set.mem_singleton i)
  have hL {A : SpinCutMatrix ι} (hA : A∈spinCutAlgebra ({i}:Set ι)) :
      exteriorDoubledLocalCLM ({i}:Set ι) (exteriorTiltOnsiteConjugation A) :=
    exterior_doubled_local_clm_mul (exterior_multiplier_exact_paired_support hA true)
      (exterior_multiplier_exact_paired_support hA false)
  let h₁ := exterior_doubled_local_clm_one ({i}:Set ι)
  exact exterior_doubled_local_clm_sub h₁ (exterior_doubled_local_clm_smul
    (exterior_doubled_local_clm_add
      (exterior_doubled_local_clm_add (exterior_doubled_local_clm_add h₁ (hL hX)) (hL hZ))
      (exterior_doubled_local_clm_mul (hL hX) (hL hZ))) _)

private theorem exterior_tilt_conjugation_fixes (A R : SpinCutMatrix ι)
    (hA : A*A=1) (hR : Commute A R) :
    exteriorTiltOnsiteConjugation A (gaussianVectorizeEquiv _ R)=gaussianVectorizeEquiv _ R := by
  unfold exteriorTiltOnsiteConjugation
  rw [mul_apply_eq_comp,exteriorMultiplier_apply,exteriorMultiplier_apply]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [←mul_assoc,hR.eq,mul_assoc,hA,mul_one]

private theorem exterior_tilt_gibbs_sqrt_supported {S : Set ι} {F : SpinCutMatrix ι}
    (hF : F.IsHermitian) (hS : F∈spinCutAlgebra S) : gibbsSqrt F hF∈spinCutAlgebra S := by
  unfold gibbsSqrt gibbsWeight
  rw [←Complex.coe_smul]
  apply (spinCutAlgebra S).smul_mem
  have hcl : IsClosed (spinCutAlgebra S : Set (SpinCutMatrix ι)) :=
    (spinCutAlgebra S).toSubmodule.closed_of_finiteDimensional
  apply NormedSpace.exp_mem (R:=ℂ) hcl
  apply (spinCutAlgebra S).neg_mem
  change (1/2:ℝ) • F∈spinCutAlgebra S
  rw [←Complex.coe_smul]
  exact (spinCutAlgebra S).smul_mem hS _

theorem exterior_tilt_product_vacuum_initial (i : ι) {S : Set ι} {F : SpinCutMatrix ι}
    (hF : F.IsHermitian) (hS : F∈spinCutAlgebra S) (hi : i∉S) :
    exteriorTiltVacuumComplement i (gaussianVectorizeEquiv _ (gibbsSqrt F hF))=0 := by
  let R := gibbsSqrt F hF
  let v := gaussianVectorizeEquiv _ R
  have hd : Disjoint ({i}:Set ι) S := Set.disjoint_singleton_left.mpr hi
  have hR : R∈spinCutAlgebra S := exterior_tilt_gibbs_sqrt_supported hF hS
  have hX := exterior_tilt_conjugation_fixes (pauliX i) R (by simpa only [pow_two] using pauliX_sq i)
    (commute_of_spinCutAlgebra_disjoint hd (pauliX_mem_spinCutAlgebra (Set.mem_singleton _)) hR)
  have hZ := exterior_tilt_conjugation_fixes (pauliZ i) R (pauliZ_mul_self i)
    (commute_of_spinCutAlgebra_disjoint hd (pauliZ_mem_spinCutAlgebra (Set.mem_singleton _)) hR)
  change exteriorTiltOnsiteConjugation (pauliX i) v=v at hX
  change exteriorTiltOnsiteConjugation (pauliZ i) v=v at hZ
  change exteriorTiltVacuumComplement i v=0
  unfold exteriorTiltVacuumComplement
  simp only [sub_apply,add_apply,one_apply_eq_self,smul_apply,
    mul_apply_eq_comp,hX,hZ]
  module

theorem exterior_tilt_manuscript_hamiltonian_zero (L : ℕ) (b : Boundary) (K g : ℝ) :
    hamiltonian L b (disorderedManuscriptK K 0) (disorderedManuscriptG g 0)=0 := by
  have hK : disorderedManuscriptK K 0=0 := by
    norm_num [disorderedManuscriptK,disorderedCubicPositive]
  have hg : disorderedManuscriptG g 0=0 := by
    norm_num [disorderedManuscriptG,disorderedCubicPositive,disorderedCubic]
  simp [hK,hg,hamiltonian]

end TFIMCKG
