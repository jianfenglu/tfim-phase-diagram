module
public import TFIMCKG.RegionalPartnerColumns

/-! Both directions of identification of strict original-register spin
operators with the matrices on the interior tensor subsystem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators Kronecker
variable {s : Type*} [Fintype s] [DecidableEq s]

def spinLeftTensorAlgHom {i o : Type*} [Fintype i] [DecidableEq i] [Fintype o] [DecidableEq o] :
    Matrix i i ℂ →ₐ[ℂ] Matrix (i×o) (i×o) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix o o ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul,one_mul]
  map_zero' := Matrix.zero_kronecker _
  map_add' := fun _ _ => Matrix.add_kronecker _ _ _
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_kronecker,Matrix.one_kronecker_one,Algebra.algebraMap_eq_smul_one]

def spinEmbedInterior (S : Finset s) : SpinCutMatrix S →ₐ[ℂ] SpinCutMatrix s :=
  (Matrix.reindexAlgEquiv ℂ ℂ (spinRegisterSplit S).symm).toAlgHom.comp spinLeftTensorAlgHom

theorem spinEmbedInterior_entries (S : Finset s) (A : SpinCutMatrix S) (u v : SpinConfig s) :
    spinEmbedInterior S A u v = (A ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) (spinRegisterSplit S u) (spinRegisterSplit S v) := rfl

omit [Fintype s] in
private theorem split_flip_in (S : Finset s) (x : S) (z : SpinConfig s) :
    spinRegisterSplit S (flip x.1 z)=(flip x (spinRegisterSplit S z).1,(spinRegisterSplit S z).2) := by
  apply Prod.ext
  · funext y
    by_cases h : y=x
    · subst y; change flip x.1 z x.1=flip x _ x; simp; rfl
    · change flip x.1 z y.1=flip x _ y
      rw [flip_apply_ne (fun e => h (Subtype.ext e)),flip_apply_ne h]; rfl
  · funext y
    exact flip_apply_ne (fun h : y.1=x.1 => y.2 (h ▸ x.2)) z

private theorem spiX (S : Finset s) (x : S) : spinEmbedInterior S (pauliX x)=pauliX x.1 := by
  classical
  let e := spinRegisterSplit S
  ext u v
  rw [spinEmbedInterior_entries,Matrix.kronecker_apply,Matrix.one_apply]
  have iff : u=flip x.1 v ↔ (e u).1=flip x (e v).1 ∧ (e u).2=(e v).2 := by
    rw [← e.injective.eq_iff]; change (e u=spinRegisterSplit S (flip x.1 v)) ↔ _
    rw [split_flip_in]; exact Prod.ext_iff
  change (if (e u).1=flip x (e v).1 then 1 else 0) * (if (e u).2=(e v).2 then 1 else 0) =
    (if u=flip x.1 v then (1:ℂ) else 0)
  by_cases h₁ : (e u).1=flip x (e v).1 <;> by_cases h₂ : (e u).2=(e v).2 <;> simp_all

private theorem spiZ (S : Finset s) (x : S) : spinEmbedInterior S (pauliZ x)=pauliZ x.1 := by
  classical
  let e := spinRegisterSplit S
  ext u v
  rw [spinEmbedInterior_entries,Matrix.kronecker_apply,Matrix.one_apply]
  have iff : u=v ↔ (e u).1=(e v).1 ∧ (e u).2=(e v).2 := by rw [← e.injective.eq_iff]; exact Prod.ext_iff
  change (if (e u).1=(e v).1 then (spin (v x.1):ℂ) else 0) * (if (e u).2=(e v).2 then 1 else 0) =
    (if u=v then (spin (v x.1):ℂ) else 0)
  by_cases h₁ : (e u).1=(e v).1 <;> by_cases h₂ : (e u).2=(e v).2 <;> simp_all

theorem spinEmbedInterior_mem (S : Finset s) (A : SpinCutMatrix S) :
    spinEmbedInterior S A ∈ spinCutAlgebra (S : Set s) := by
  have h : spinCutAlgebra (Set.univ : Set S) ≤ (spinCutAlgebra (S : Set s)).comap (spinEmbedInterior S) := by
    apply Algebra.adjoin_le
    rintro _ ⟨x,_,rfl|rfl⟩
    · change spinEmbedInterior S (pauliX x)∈spinCutAlgebra (S : Set s)
      rw [spiX]; exact pauliX_mem_spinCutAlgebra x.2
    · change spinEmbedInterior S (pauliZ x)∈spinCutAlgebra (S : Set s)
      rw [spiZ]; exact pauliZ_mem_spinCutAlgebra x.2
  rw [fullSpinAlgebra_eq_top] at h
  exact h (show A∈⊤ from trivial)

theorem spinEmbedInterior_range (S : Finset s) : (spinEmbedInterior S).range = spinCutAlgebra (S : Set s) := by
  apply le_antisymm
  · rintro _ ⟨A,rfl⟩; exact spinEmbedInterior_mem S A
  · intro A hA
    obtain ⟨P,hP⟩ := spinInterior_eq_tensor_one S A hA
    exact ⟨P,hP.symm⟩

end TFIMCKG
