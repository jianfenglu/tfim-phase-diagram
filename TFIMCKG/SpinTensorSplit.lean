module
public import TFIMCKG.SpinLocalAlgebraFull
public import TFIMCKG.RegionalRemoteDecay
public import TFIMCKG.RegionalHaarLocalization
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Concrete bipartite tensor-register coordinates for the spin algebra. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators Kronecker
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SpinOutside (S : Finset ι) := {x : ι // x ∉ S}

def spinRegisterSplit (S : Finset ι) :
    SpinConfig ι ≃ SpinConfig S × SpinConfig (SpinOutside S) :=
  Equiv.piEquivPiSubtypeProd (fun x => x ∈ S) (fun _ => Bool)

def spinRightTensorAlgHom {i o : Type*} [DecidableEq i] [Fintype i] [DecidableEq o] [Fintype o] :
    Matrix o o ℂ →ₐ[ℂ] Matrix (i×o) (i×o) ℂ where
  toFun A := (1 : Matrix i i ℂ) ⊗ₖ A
  map_one' := Matrix.one_kronecker_one
  map_mul' A D := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' _ _ := Matrix.kronecker_add _ _ _
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Matrix.kronecker_smul,Matrix.one_kronecker_one,Algebra.algebraMap_eq_smul_one]

/-- The literal embedding of an arbitrary exterior matrix into the whole
spin register, in its original (unpermuted) computational basis. -/
def spinEmbedExterior (S : Finset ι) : SpinCutMatrix (SpinOutside S) →ₐ[ℂ] SpinCutMatrix ι :=
  (Matrix.reindexAlgEquiv ℂ ℂ (spinRegisterSplit S).symm).toAlgHom.comp spinRightTensorAlgHom

theorem spinEmbedExterior_entries (S : Finset ι) (A : SpinCutMatrix (SpinOutside S)) (u v : SpinConfig ι) :
    spinEmbedExterior S A u v = ((1 : Matrix (SpinConfig S) (SpinConfig S) ℂ) ⊗ₖ A) (spinRegisterSplit S u) (spinRegisterSplit S v) := rfl

omit [Fintype ι] in
private theorem split_flip_out (S : Finset ι) (x : SpinOutside S) (s : SpinConfig ι) :
    spinRegisterSplit S (flip x.1 s) =
      ((spinRegisterSplit S s).1, flip x ((spinRegisterSplit S s).2)) := by
  apply Prod.ext
  · funext z
    exact flip_apply_ne (fun h : z.1 = x.1 => x.2 (h ▸ z.2)) s
  · funext z
    by_cases h : z=x
    · subst z; change flip x.1 s x.1 = flip x _ x; simp; rfl
    · change flip x.1 s z.1 = flip x _ z
      rw [flip_apply_ne (fun e => h (Subtype.ext e)),flip_apply_ne h]
      rfl

private theorem spinEmbedExterior_X (S : Finset ι) (x : SpinOutside S) :
    spinEmbedExterior S (pauliX x) = pauliX x.1 := by
  classical
  let e := spinRegisterSplit S
  ext u v
  rw [spinEmbedExterior_entries]
  rw [Matrix.kronecker_apply, Matrix.one_apply]
  have iff : u = flip x.1 v ↔ (e u).1 = (e v).1 ∧ (e u).2 = flip x (e v).2 := by
    rw [← e.injective.eq_iff]
    change (e u = spinRegisterSplit S (flip x.1 v)) ↔ _
    rw [split_flip_out]; exact Prod.ext_iff
  change (if (e u).1=(e v).1 then 1 else 0) * (if (e u).2=flip x (e v).2 then 1 else 0) = (if u=flip x.1 v then (1:ℂ) else 0)
  by_cases h₁ : (e u).1 = (e v).1 <;> by_cases h₂ : (e u).2 = flip x (e v).2 <;> simp_all

private theorem spinEmbedExterior_Z (S : Finset ι) (x : SpinOutside S) :
    spinEmbedExterior S (pauliZ x) = pauliZ x.1 := by
  classical
  let e := spinRegisterSplit S
  ext u v
  rw [spinEmbedExterior_entries]
  rw [Matrix.kronecker_apply,Matrix.one_apply]
  have iff : u = v ↔ (e u).1=(e v).1 ∧ (e u).2=(e v).2 := by
    rw [← e.injective.eq_iff]; exact Prod.ext_iff
  change (if (e u).1=(e v).1 then 1 else 0) *
    (if (e u).2=(e v).2 then (spin (v x.1):ℂ) else 0) = if u=v then (spin (v x.1):ℂ) else 0
  by_cases h₁ : (e u).1 = (e v).1 <;> by_cases h₂ : (e u).2 = (e v).2 <;> simp_all

/-- Every matrix on the exterior registers belongs to the concrete
Pauli-generated exterior algebra in the full tensor product. -/
theorem spinEmbedExterior_mem (S : Finset ι) (A : SpinCutMatrix (SpinOutside S)) :
    spinEmbedExterior S A ∈ spinCutAlgebra ((↑S : Set ι)ᶜ) := by
  have h : spinCutAlgebra (Set.univ : Set (SpinOutside S)) ≤
      (spinCutAlgebra ((↑S : Set ι)ᶜ)).comap (spinEmbedExterior S) := by
    apply Algebra.adjoin_le
    rintro _ ⟨x,_,rfl|rfl⟩
    · change spinEmbedExterior S (pauliX x) ∈ spinCutAlgebra ((↑S : Set ι)ᶜ)
      rw [spinEmbedExterior_X]; exact pauliX_mem_spinCutAlgebra x.2
    · change spinEmbedExterior S (pauliZ x) ∈ spinCutAlgebra ((↑S : Set ι)ᶜ)
      rw [spinEmbedExterior_Z]; exact pauliZ_mem_spinCutAlgebra x.2
  rw [fullSpinAlgebra_eq_top] at h
  exact h (show A ∈ ⊤ from trivial)

/-- Exact range identification: the exterior Pauli algebra is precisely the
full matrix algebra on the exterior tensor factors. -/
theorem spinEmbedExterior_range (S : Finset ι) :
    (spinEmbedExterior S).range = spinCutAlgebra ((↑S : Set ι)ᶜ) := by
  apply le_antisymm
  · rintro M ⟨A,rfl⟩; exact spinEmbedExterior_mem S A
  · apply Algebra.adjoin_le
    rintro _ ⟨x,hx,rfl|rfl⟩
    · exact ⟨pauliX (⟨x,hx⟩ : SpinOutside S),spinEmbedExterior_X _ _⟩
    · exact ⟨pauliZ (⟨x,hx⟩ : SpinOutside S),spinEmbedExterior_Z _ _⟩
end TFIMCKG
