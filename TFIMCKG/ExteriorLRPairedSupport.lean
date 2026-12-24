module
public import TFIMCKG.PhysicalPairedTensor
public import TFIMCKG.ExteriorDoubledCutSupport
public import TFIMCKG.RegionalPauliTwirl
import all TFIMCKG.RegionalPauliTwirl

/-! The actual paired computational Pauli operators are the left/right
physical Pauli multiplications in the manuscript's column-first
vectorization. Hence paired inside matrices give true doubled algebra
membership, not just exterior block diagonality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator Kronecker
variable {s : Type*} [Fintype s] [DecidableEq s]

def exteriorLRPairedMap (s : Type*) [Fintype s] [DecidableEq s] :
    SpinCutMatrix (s×Bool) ≃⋆ₐ[ℂ] (ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s) :=
  (regionalMatrixReindex (physicalDoubledRegister s)).trans Matrix.toEuclideanCLM

theorem exterior_lr_pairedMap_norm (M : SpinCutMatrix (s×Bool)) :
    ‖exteriorLRPairedMap s M‖=‖M‖ :=
  calc
    _ = ‖regionalMatrixReindex (physicalDoubledRegister s) M‖ := (Matrix.cstar_norm_def _).symm
    _ = _ := NonUnitalStarAlgHom.norm_map (regionalMatrixReindex (physicalDoubledRegister s))
      (regionalMatrixReindex (physicalDoubledRegister s)).injective M

private theorem exterior_lr_pair_flip (x : s) (k : Bool) (v : SpinConfig (s×Bool)) :
    physicalDoubledRegister s (flip (x,k) v)=
      if k then ((physicalDoubledRegister s v).1,flip x (physicalDoubledRegister s v).2)
        else (flip x (physicalDoubledRegister s v).1,(physicalDoubledRegister s v).2) := by
  cases k <;> apply Prod.ext <;> funext y <;> by_cases h : y=x <;>
    simp [physicalDoubledRegister,flip,Function.update,h]

private theorem exterior_lr_paired_x_reindex (x : s) (k : Bool) :
    regionalMatrixReindex (physicalDoubledRegister s) (pauliX (x,k))=
      if k then (1:SpinCutMatrix s)⊗ₖpauliX x else pauliX x⊗ₖ(1:SpinCutMatrix s) := by
  let e := physicalDoubledRegister s
  ext a b
  have h : e.symm a=flip (x,k) (e.symm b) ↔
      a=(if k then (b.1,flip x b.2) else (flip x b.1,b.2)) := by
    rw [←e.apply_eq_iff_eq,e.apply_symm_apply,exterior_lr_pair_flip,e.apply_symm_apply]
  change (if e.symm a=flip (x,k) (e.symm b) then (1:ℂ) else 0)=_
  simp only [h]
  cases k <;> simp only [Bool.false_eq_true,ite_false,ite_true,Matrix.kroneckerMap_apply,
    Matrix.one_apply,pauliX,Prod.ext_iff] <;>
    split <;> split <;> split <;> simp_all

private theorem exterior_lr_paired_z_reindex (x : s) (k : Bool) :
    regionalMatrixReindex (physicalDoubledRegister s) (pauliZ (x,k))=
      if k then (1:SpinCutMatrix s)⊗ₖpauliZ x else pauliZ x⊗ₖ(1:SpinCutMatrix s) := by
  let e := physicalDoubledRegister s
  ext a b
  have h : e.symm a=e.symm b ↔ a=b := e.symm.apply_eq_iff_eq
  change (if e.symm a=e.symm b then (spin ((e.symm b) (x,k)):ℂ) else 0)=_
  have he : (e.symm b) (x,k)=if k then b.2 x else b.1 x := rfl
  simp only [h,he]
  cases k <;> simp only [Bool.false_eq_true,ite_false,ite_true,Matrix.kroneckerMap_apply,
    Matrix.one_apply,pauliZ,Prod.ext_iff] <;> split <;> split <;> split <;> simp_all

private theorem exterior_lr_paired_xz_transpose (x : s) (k : Bool) :
    (regionalXZ x k)ᵀ=regionalXZ x k := by
  ext a b
  cases k
  · simp only [regionalXZ,Bool.false_eq_true,ite_false,Matrix.transpose_apply,pauliX,eq_flip_iff]
  · by_cases h : a=b
    · subst b; simp [regionalXZ,pauliZ]
    · simp [regionalXZ,pauliZ,h,Ne.symm h]

private theorem exterior_lr_two_sided_apply (C P Y : SpinCutMatrix s) :
    Matrix.toEuclideanCLM (𝕜:=ℂ) (C⊗ₖP) (gaussianVectorizeEquiv _ Y)=
      gaussianVectorizeEquiv _ (P*Y*Cᵀ) := by
  have he := congrArg (fun B=>Matrix.toEuclideanLin B (gaussianVectorizeEquiv _ Y))
    (physicalTwoSidedMatrix C P)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply] at he
  exact he.symm

theorem exterior_lr_paired_xz_multiplier (x : s) (side k : Bool) :
    exteriorLRPairedMap s (regionalXZ (x,side) k)=exteriorMultiplier side (regionalXZ x k) := by
  have h : regionalMatrixReindex (physicalDoubledRegister s) (regionalXZ (x,side) k)=
      if side then (1:SpinCutMatrix s)⊗ₖregionalXZ x k
        else regionalXZ x k⊗ₖ(1:SpinCutMatrix s) := by
    cases k
    · exact exterior_lr_paired_x_reindex x side
    · exact exterior_lr_paired_z_reindex x side
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv _).surjective z
  change Matrix.toEuclideanCLM (𝕜:=ℂ)
    (regionalMatrixReindex (physicalDoubledRegister s) (regionalXZ (x,side) k)) (gaussianVectorizeEquiv _ Y)=_
  rw [h,exteriorMultiplier_apply]
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true,exterior_lr_two_sided_apply,
    Matrix.transpose_one,exterior_lr_paired_xz_transpose,one_mul,mul_one]

/-- Adapt literal paired matrix support back to the true doubled support
used by the already verified same-collar dynamics. -/
theorem exterior_lr_paired_supported_to_clm (S : Finset s) {M : SpinCutMatrix (s×Bool)}
    (hM : M∈spinCutAlgebra (excitationPairedSet S : Set (s×Bool))) :
    exteriorDoubledLocalCLM (S:Set s) (exteriorLRPairedMap s M) := by
  let e := exteriorLRPairedMap s
  refine Algebra.adjoin_induction (p:=fun N _=>exteriorDoubledLocalCLM (S:Set s) (e N))
    ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨⟨x,side⟩,hx,rfl|rfl⟩
    · change exteriorDoubledLocalCLM (S:Set s) (e (regionalXZ (x,side) false))
      rw [show e (regionalXZ (x,side) false)=exteriorMultiplier side (pauliX x)
        from exterior_lr_paired_xz_multiplier x side false]
      exact exterior_multiplier_exact_paired_support
        (pauliX_mem_spinCutAlgebra (Finset.mem_product.mp hx).1) side
    · change exteriorDoubledLocalCLM (S:Set s) (e (regionalXZ (x,side) true))
      rw [show e (regionalXZ (x,side) true)=exteriorMultiplier side (pauliZ x)
        from exterior_lr_paired_xz_multiplier x side true]
      exact exterior_multiplier_exact_paired_support
        (pauliZ_mem_spinCutAlgebra (Finset.mem_product.mp hx).1) side
  · intro c
    rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one]
    exact exterior_doubled_local_clm_smul (exterior_doubled_local_clm_one _) c
  · intro A B _ _ hA hB
    rw [map_add]
    exact exterior_doubled_local_clm_add hA hB
  · intro A B _ _ hA hB
    rw [map_mul]
    exact exterior_doubled_local_clm_mul hA hB

end TFIMCKG
