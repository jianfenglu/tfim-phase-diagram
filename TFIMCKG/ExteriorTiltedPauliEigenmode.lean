module
public import TFIMCKG.ExteriorTiltedProductVacuum
public import TFIMCKG.ExteriorWeylBasis
public import TFIMCKG.OrderedTrotterKernel

/-! The literal two-sided Pauli complement is diagonal in the actual
column-first vectorized Weyl family. The two local nonzero label bits
are exactly the eigenvalue-one (excitation) sector. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
variable {s : Type*} [Fintype s] [DecidableEq s]

theorem exterior_tilt_walsh_arg_flip (b v : SpinConfig s) (i : s) :
    exteriorWalsh b (flip i v)= (if b i then (-1:ℂ) else 1)*exteriorWalsh b v := by
  unfold exteriorWalsh
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [flip_apply_same]
  have hprod :
      (∏ y ∈ Finset.univ.erase i, if b y then (spin (flip i v y):ℂ) else 1) =
      ∏ y ∈ Finset.univ.erase i, if b y then (spin (v y):ℂ) else 1 := by
    apply Finset.prod_congr rfl
    intro y hy
    rw [flip_apply_ne (Finset.ne_of_mem_erase hy)]
  rw [hprod]
  cases hb : b i <;> cases hv : v i <;> simp [hb,hv,spin,neg_mul]

private theorem tilt_xor_flip (a v : SpinConfig s) (i : s) :
    exteriorSpinXor a (flip i v)=flip i (exteriorSpinXor a v) := by
  funext j
  by_cases h : j=i
  · subst j
    simp only [exteriorSpinXor,flip_apply_same]
    cases a i <;> cases v i <;> rfl
  · simp [exteriorSpinXor,flip_apply_ne h]

private theorem tilt_Z_left (A : SpinCutMatrix s) (i : s) (u v : SpinConfig s) :
    (pauliZ i*A) u v=(spin (u i):ℂ)*A u v := by
  classical
  simp [Matrix.mul_apply,pauliZ,ite_mul]

private theorem tilt_Z_right (A : SpinCutMatrix s) (i : s) (u v : SpinConfig s) :
    (A*pauliZ i) u v=A u v*(spin (v i):ℂ) := by
  classical
  simp [Matrix.mul_apply,pauliZ,mul_ite]

theorem exterior_tilt_weyl_conj_x (a b : SpinConfig s) (i : s) :
    pauliX i*exteriorWeyl a b*pauliX i=(if b i then (-1:ℂ) else 1) • exteriorWeyl a b := by
  ext u v
  rw [mul_pauliX_apply,pauliX_mul_apply]
  change (if flip i u=exteriorSpinXor a (flip i v) then exteriorWalsh b (flip i v) else 0)=
    (if b i then (-1:ℂ) else 1)*(if u=exteriorSpinXor a v then exteriorWalsh b v else 0)
  rw [tilt_xor_flip]
  have h : flip i u=flip i (exteriorSpinXor a v) ↔ u=exteriorSpinXor a v :=
    (exteriorFlipEquiv i).apply_eq_iff_eq
  simp only [h]
  split
  · exact exterior_tilt_walsh_arg_flip b v i
  · simp

theorem exterior_tilt_weyl_conj_z (a b : SpinConfig s) (i : s) :
    pauliZ i*exteriorWeyl a b*pauliZ i=(if a i then (-1:ℂ) else 1) • exteriorWeyl a b := by
  ext u v
  rw [tilt_Z_right,tilt_Z_left]
  change ((spin (u i):ℂ)*(if u=exteriorSpinXor a v then exteriorWalsh b v else 0))*(spin (v i):ℂ)=
    (if a i then (-1:ℂ) else 1)*(if u=exteriorSpinXor a v then exteriorWalsh b v else 0)
  by_cases hu : u=exteriorSpinXor a v
  · have h := congrFun hu i
    simp only [if_pos hu,exteriorSpinXor] at *
    cases ha : a i <;> cases hv : v i <;> simp_all [spin,neg_mul] <;> ring
  · simp [hu]

private theorem tilt_conj_vector (A G : SpinCutMatrix s) :
    exteriorTiltOnsiteConjugation A (gaussianVectorizeEquiv _ G)=
      gaussianVectorizeEquiv _ (A*G*A) := by
  unfold exteriorTiltOnsiteConjugation
  rw [mul_apply_eq_comp,exteriorMultiplier_apply,exteriorMultiplier_apply]
  simp only [Bool.false_eq_true,ite_false,ite_true,mul_assoc]

theorem exterior_tilt_weyl_product_excitation (a b : SpinConfig s) (i : s) :
    exteriorTiltVacuumComplement i (gaussianVectorizeEquiv _ (exteriorWeyl a b))=
      (if a i=false ∧ b i=false then (0:ℂ) else 1) •
        gaussianVectorizeEquiv _ (exteriorWeyl a b) := by
  let Y := gaussianVectorizeEquiv _ (exteriorWeyl a b)
  have hx : exteriorTiltOnsiteConjugation (pauliX i) Y=(if b i then (-1:ℂ) else 1) • Y := by
    rw [tilt_conj_vector,exterior_tilt_weyl_conj_x,map_smul]
  have hz : exteriorTiltOnsiteConjugation (pauliZ i) Y=(if a i then (-1:ℂ) else 1) • Y := by
    rw [tilt_conj_vector,exterior_tilt_weyl_conj_z,map_smul]
  change exteriorTiltVacuumComplement i Y=_
  unfold exteriorTiltVacuumComplement
  simp only [sub_apply,add_apply,one_apply_eq_self,smul_apply,mul_apply_eq_comp,hz,
    map_smul,hx]
  cases ha : a i <;> cases hb : b i <;> simp [ha,hb,←add_smul,←sub_smul,smul_smul] <;> module

end TFIMCKG
