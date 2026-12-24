module
public import TFIMCKG.DisorderedWorldlineMesh
public import TFIMCKG.SpinInteriorTensor
public import TFIMCKG.ExteriorRegisterReindex
/-! Literal TFIM register split at the expanded set. An arbitrary exterior
matrix enters only the exterior evolution block; it is never bounded in norm. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Filter
open scoped Matrix Matrix.Norms.Operator Kronecker BigOperators Topology Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def disorderedMeshRegister (U : Finset ι) :
    SpinConfig ι ≃ SpinConfig (SpinOutside U) × SpinConfig U :=
  (spinRegisterSplit U).trans (Equiv.prodComm _ _)

private theorem disorderedRegister_flip_in (U : Finset ι) (x : U) (z : SpinConfig ι) :
    disorderedMeshRegister U (flip x.1 z)=((disorderedMeshRegister U z).1,
      flip x (disorderedMeshRegister U z).2) := by
  apply Prod.ext
  · funext y
    exact flip_apply_ne (fun h : y.1=x.1=>y.2 (h ▸ x.2)) z
  · funext y
    by_cases h : y=x
    · subst y
      change flip x.1 z x.1=flip x _ x
      simp
      rfl
    · change flip x.1 z y.1=flip x _ y
      rw [flip_apply_ne (fun e=>h (Subtype.ext e)),flip_apply_ne h]
      rfl

private theorem disorderedRegister_flip_out (U : Finset ι) (x : SpinOutside U) (z : SpinConfig ι) :
    disorderedMeshRegister U (flip x.1 z)=(flip x (disorderedMeshRegister U z).1,
      (disorderedMeshRegister U z).2) := by
  apply Prod.ext
  · funext y
    by_cases h : y=x
    · subst y
      change flip x.1 z x.1=flip x _ x
      simp
      rfl
    · change flip x.1 z y.1=flip x _ y
      rw [flip_apply_ne (fun e=>h (Subtype.ext e)),flip_apply_ne h]
      rfl
  · funext y
    exact flip_apply_ne (fun h : y.1=x.1=>x.2 (h ▸ y.2)) z

theorem disorderedRegister_reindex_X_in (U : Finset ι) (x : U) :
    exteriorRegisterReindex (disorderedMeshRegister U) (pauliX x.1) =
      (1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ pauliX x := by
  ext u v
  rw [exteriorRegisterReindex_apply,Matrix.kronecker_apply,Matrix.one_apply]
  have h : (disorderedMeshRegister U).symm u = flip x.1 ((disorderedMeshRegister U).symm v) ↔
      u.1=v.1 ∧ u.2=flip x v.2 := by
    rw [← (disorderedMeshRegister U).injective.eq_iff,disorderedRegister_flip_in,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply,Prod.ext_iff]
  simp only [pauliX,h]
  by_cases h₁ : u.1=v.1 <;> by_cases h₂ : u.2=flip x v.2 <;> simp_all

theorem disorderedRegister_reindex_X_out (U : Finset ι) (x : SpinOutside U) :
    exteriorRegisterReindex (disorderedMeshRegister U) (pauliX x.1) =
      pauliX x ⊗ₖ (1 : SpinCutMatrix U) := by
  ext u v
  rw [exteriorRegisterReindex_apply,Matrix.kronecker_apply,Matrix.one_apply]
  have h : (disorderedMeshRegister U).symm u = flip x.1 ((disorderedMeshRegister U).symm v) ↔
      u.1=flip x v.1 ∧ u.2=v.2 := by
    rw [← (disorderedMeshRegister U).injective.eq_iff,disorderedRegister_flip_out,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply,Prod.ext_iff]
  simp only [pauliX,h]
  by_cases h₁ : u.1=flip x v.1 <;> by_cases h₂ : u.2=v.2 <;> simp_all

theorem disorderedRegister_reindex_exterior (U : Finset ι)
    (V : SpinCutMatrix (SpinOutside U)) :
    exteriorRegisterReindex (disorderedMeshRegister U) (spinEmbedExterior U V) =
      V ⊗ₖ (1 : SpinCutMatrix U) := by
  ext u v
  rw [exteriorRegisterReindex_apply,spinEmbedExterior_entries,Matrix.kronecker_apply,Matrix.kronecker_apply]
  have hp (z : SpinConfig (SpinOutside U) × SpinConfig U) :
      spinRegisterSplit U ((disorderedMeshRegister U).symm z)=(z.2,z.1) := by
    have h := (disorderedMeshRegister U).apply_symm_apply z
    simpa [disorderedMeshRegister,Equiv.prodComm,Prod.ext_iff,And.comm] using h
  rw [hp,hp]
  exact mul_comm _ _

def disorderedMeshFlip (S : Type*) [Fintype S] [DecidableEq S] (g : ℝ) : SpinCutMatrix S :=
  (g:ℂ) • ∑ x : S, pauliX x

def disorderedMeshDiagonal {L : ℕ} (b : Boundary) (U : Finset (Site L))
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (a : SpinConfig U) :
    SpinCutMatrix (SpinOutside U) :=
  Matrix.diagonal (fun x=>((K*bondSum b ((disorderedMeshRegister U).symm (x,a)):ℝ):ℂ)) +
    disorderedMeshFlip (SpinOutside U) g - V

theorem disorderedMeshPhysical_exponent {L : ℕ} (b : Boundary) (U : Finset (Site L))
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) :
    exteriorRegisterReindex (disorderedMeshRegister U)
      (-(hamiltonian L b K g+spinEmbedExterior U V)) =
      Matrix.blockDiagonal (disorderedMeshDiagonal b U K g V) +
        ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g) := by
  classical
  let E := exteriorRegisterReindex (disorderedMeshRegister U)
  let F : Site L → SpinCutMatrix (Site L) := pauliX
  have hs : (∑ x : Site L, F x) = (∑ x : U, F x.1) + ∑ x : SpinOutside U, F x.1 := by
    have ho : (∑ x ∈ Uᶜ, F x) = ∑ x : SpinOutside U, F x.1 :=
      Finset.sum_subtype Uᶜ (fun x=>by simp) F
    rw [←ho,Finset.univ_eq_attach U,Finset.sum_attach U F]
    exact (Finset.sum_add_sum_compl U F).symm
  have hin : (∑ x : U, E (F x.1)) =
      (1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ (∑ x : U, pauliX x) := by
    simp_rw [show ∀ x : U, E (F x.1)=(1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ pauliX x
      from disorderedRegister_reindex_X_in U]
    exact (map_sum (spinRightTensorAlgHom (i:=SpinConfig (SpinOutside U))) _ _).symm
  have hout : (∑ x : SpinOutside U, E (F x.1)) =
      (∑ x : SpinOutside U, pauliX x) ⊗ₖ (1 : SpinCutMatrix U) := by
    simp_rw [show ∀ x : SpinOutside U, E (F x.1)=pauliX x ⊗ₖ (1 : SpinCutMatrix U)
      from disorderedRegister_reindex_X_out U]
    exact (map_sum (spinLeftTensorAlgHom (o:=SpinConfig U)) _ _).symm
  have hDiag (x y : SpinConfig (SpinOutside U) × SpinConfig U) :
      E (-(Matrix.diagonal (fun s : SpinConfig (Site L) => ((-K*bondSum b s:ℝ):ℂ)))) x y =
      if x=y then ((K*bondSum b ((disorderedMeshRegister U).symm x):ℝ):ℂ) else 0 := by
    dsimp only [E]
    rw [exteriorRegisterReindex_apply,Matrix.neg_apply,Matrix.diagonal_apply]
    by_cases he : x=y <;> simp [he,neg_mul]
  let D : SpinCutMatrix (Site L) := Matrix.diagonal (fun s=>((-K*bondSum b s:ℝ):ℂ))
  have hneg : -(hamiltonian L b K g+spinEmbedExterior U V) =
      -D + (g:ℂ) • (∑ x, F x) - spinEmbedExterior U V := by
    unfold hamiltonian D F
    simp only [neg_add,Complex.ofReal_neg, neg_smul,neg_neg,sub_eq_add_neg]
  change E _ = _
  rw [hneg,map_sub,map_add,map_smul,hs,map_add,map_sum,map_sum,hin,hout]
  have hV : E (spinEmbedExterior U V)=V ⊗ₖ (1 : SpinCutMatrix U) := disorderedRegister_reindex_exterior U V
  rw [hV,smul_add,←Matrix.kronecker_smul,←Matrix.smul_kronecker]
  have hD (x y) : E (-D) x y = _ := hDiag x y
  ext x y
  simp only [Matrix.add_apply,Matrix.sub_apply,hD,Matrix.blockDiagonal_apply,
    Matrix.kronecker_apply,Matrix.one_apply,disorderedMeshDiagonal,disorderedMeshFlip,
    Matrix.diagonal_apply,Prod.ext_iff]
  by_cases h₁ : x.1=y.1 <;> by_cases h₂ : x.2=y.2
  · have hxy : x=y := Prod.ext h₁ h₂
    subst y
    simp [Matrix.one_apply]
    ring
  all_goals simp [h₁,h₂,Matrix.one_apply] <;> ring

theorem disorderedMeshPhysical_transfer {L : ℕ} (b : Boundary) (U : Finset (Site L))
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (t : ℝ) :
    exp (t • Matrix.blockDiagonal (disorderedMeshDiagonal b U K g V)) *
      exp (t • ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)) =
      disorderedMeshFactor (fun a=>exp (t • disorderedMeshDiagonal b U K g V a))
        (exp (t • disorderedMeshFlip U g)) := by
  rw [disorderedMeshFactor_exp]
  unfold disorderedMeshFactor
  congr 1
  let E := spinRightTensorAlgHom (i:=SpinConfig (SpinOutside U)) (o:=SpinConfig U)
  have hc := E.toLinearMap.continuous_of_finiteDimensional
  change exp (t • E (disorderedMeshFlip U g)) = E (exp (t • disorderedMeshFlip U g))
  have hS : t • E (disorderedMeshFlip U g) = E (t • disorderedMeshFlip U g) := by
    change (t:ℂ) • E (disorderedMeshFlip U g) = E ((t:ℂ) • disorderedMeshFlip U g)
    rw [map_smul]
  rw [hS]
  exact (NormedSpace.map_exp E hc _).symm

theorem disorderedMeshPhysical_transverse_entry {L : ℕ} (U : Finset (Site L))
    (g t : ℝ) (a a' : SpinConfig U) :
    exp (t • disorderedMeshFlip U g) a a' =
      ((∏ x : U, transverseKernelFactor (t*g) (a x) (a' x):ℝ):ℂ) := by
  have h : t • disorderedMeshFlip U g = ∑ x ∈ (Finset.univ : Finset U), ((t*g:ℝ):ℂ) • pauliX x := by
    unfold disorderedMeshFlip
    rw [show t • ((g:ℂ) • ∑ x : U, pauliX x) = (((t:ℂ)*g):ℂ) • ∑ x : U, pauliX x by
      ext i j; simp [Complex.real_smul,mul_assoc]]
    rw [Finset.smul_sum,Complex.ofReal_mul]
  rw [h,transverseExp_partial_apply]
  simp

end TFIMCKG
