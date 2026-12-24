module
public import TFIMCKG.ProductColumnNorm
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! The squared-norm endpoint bounds in Section 7 use left and right
operators supported on the *physical* spin register. Here we prove that
their actual linear maps are strictly supported on the paired qubits,
with exterior identity, not just block diagonal in the exterior. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
set_option maxHeartbeats 1400000
variable {s n : Type*} [Fintype s] [DecidableEq s] [Fintype n] [DecidableEq n]

private theorem physicalPairedKronecker_eq (S : Finset s) (C P : SpinCutMatrix S) :
    ∃ B : SpinCutMatrix (excitationPairedSet S),
    (regionalMatrixReindex (physicalDoubledRegister s)).symm (spinEmbedInterior S C ⊗ₖ spinEmbedInterior S P)=
      spinEmbedInterior (excitationPairedSet S) B := by
  let X := excitationPairedSet S
  let I (k : Bool) (v : SpinConfig X) := fun a : S=>v ⟨(a.1,k),Finset.mem_product.mpr ⟨a.2,Finset.mem_univ _⟩⟩
  let B : SpinCutMatrix X := Matrix.of fun u v=>C (I false u) (I false v)*P (I true u) (I true v)
  have he : (regionalMatrixReindex (physicalDoubledRegister s)).symm (spinEmbedInterior S C ⊗ₖ spinEmbedInterior S P)=spinEmbedInterior X B := by
    ext z z'
    let F := spinRegisterSplit S
    let G := spinRegisterSplit X
    let c (v : SpinConfig (s×Bool)) := fun a : s=>v (a,false)
    let r (v : SpinConfig (s×Bool)) := fun a : s=>v (a,true)
    have hO : (G z).2=(G z').2 ↔ (F (c z)).2=(F (c z')).2 ∧ (F (r z)).2=(F (r z')).2 := by
      constructor
      · intro h
        constructor
        · funext y
          exact congrFun h ((excitationPairedExterior S).symm (y,false))
        · funext y
          exact congrFun h ((excitationPairedExterior S).symm (y,true))
      · rintro ⟨h₁,h₂⟩
        funext y
        obtain ⟨⟨v,k⟩,hy⟩ := y
        have hout : v∉S := fun hv=>hy (Finset.mem_product.mpr ⟨hv,Finset.mem_univ k⟩)
        cases k
        · exact congrFun h₁ ⟨v,hout⟩
        · exact congrFun h₂ ⟨v,hout⟩
    change (spinEmbedInterior S C ⊗ₖ spinEmbedInterior S P) (c z,r z) (c z',r z')=_
    rw [Matrix.kronecker_apply,spinEmbedInterior_entries,spinEmbedInterior_entries,spinEmbedInterior_entries]
    change (C ((F (c z)).1) ((F (c z')).1) * (1 : SpinCutMatrix (SpinOutside S)) ((F (c z)).2) ((F (c z')).2)) *
      (P ((F (r z)).1) ((F (r z')).1) * (1 : SpinCutMatrix (SpinOutside S)) ((F (r z)).2) ((F (r z')).2))=
      (C ((F (c z)).1) ((F (c z')).1)*P ((F (r z)).1) ((F (r z')).1))*
      (1 : SpinCutMatrix (SpinOutside X)) ((G z).2) ((G z').2)
    simp only [Matrix.one_apply,hO]
    by_cases h₁ : (F (c z)).2=(F (c z')).2 <;> by_cases h₂ : (F (r z)).2=(F (r z')).2 <;> simp [h₁,h₂]
  exact ⟨B,he⟩

/-- Kronecker products of two independent interior operators remain strictly
local when the row/column copies of each spin are paired at that site. -/
theorem physicalPairedKronecker_mem (S : Finset s) {C P : SpinCutMatrix s}
    (hC : C∈spinCutAlgebra (S : Set s)) (hP : P∈spinCutAlgebra (S : Set s)) :
    (regionalMatrixReindex (physicalDoubledRegister s)).symm (C ⊗ₖ P)∈
      spinCutAlgebra (excitationPairedSet S : Set (s×Bool)) := by
  have lift (A : SpinCutMatrix s) (h : A∈spinCutAlgebra (S : Set s)) :
      ∃a : SpinCutMatrix S,spinEmbedInterior S a=A := by
    change A∈(spinEmbedInterior S).range; rwa [spinEmbedInterior_range S]
  obtain ⟨c,rfl⟩ := lift C hC
  obtain ⟨p,rfl⟩ := lift P hP
  obtain ⟨B,hB⟩ := physicalPairedKronecker_eq S c p
  rw [hB];exact spinEmbedInterior_mem _ _

/-- Matrix of the vectorized two-sided multiplication Y ↦ P Y Cᵀ. -/
theorem physicalTwoSidedMatrix (C P : Matrix n n ℂ) :
    Matrix.toEuclideanLin.symm ((gaussianVectorizeEquiv n).conj
      (LinearMap.mulLeftRight ℂ (P,Cᵀ)))=C ⊗ₖ P := by
  apply Matrix.toEuclideanLin.injective
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext;intro v
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv n).surjective v
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  apply WithLp.ofLp_injective
  change (P*Y*Cᵀ).vec=(C ⊗ₖ P).mulVec Y.vec
  exact (Matrix.kronecker_mulVec_vec P Y C).symm

def physicalSignedMap (skew : Bool) (A : Matrix n n ℂ) :
    Module.End ℂ (EuclideanSpace ℂ (n×n)) :=
  (gaussianVectorizeEquiv n).conj
    (if skew then LinearMap.mulLeft ℂ A+LinearMap.mulRight ℂ Aᴴ
     else LinearMap.mulLeft ℂ A-LinearMap.mulRight ℂ Aᴴ)

theorem physicalSignedMap_vec (skew : Bool) (A Y : Matrix n n ℂ) :
    physicalSignedMap skew A (gaussianVectorizeEquiv n Y)=gaussianVectorizeEquiv n (partnerSignedAction skew A Y) := by
  simp only [physicalSignedMap,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  cases skew <;> rfl

private theorem spinEntryStar_mem (S : Finset s) {A : SpinCutMatrix s} (hA : A∈spinCutAlgebra (S : Set s)) :
    Aᴴᵀ∈spinCutAlgebra (S : Set s) := by
  rw [←spinEmbedInterior_range S] at hA
  obtain ⟨a,rfl⟩ := hA
  have he : (spinEmbedInterior S a)ᴴᵀ=spinEmbedInterior S aᴴᵀ := by
    ext i j
    simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply,spinEmbedInterior_entries,Matrix.kroneckerMap_apply,
      Matrix.one_apply];split <;> simp
  change (spinEmbedInterior S a)ᴴᵀ∈spinCutAlgebra (S : Set s)
  rw [he];exact spinEmbedInterior_mem S _

/-- The strictly supported approximants in regionalEntropyHSBound are true
local matrices on the paired register, including the skew/plus branch. -/
theorem physicalSignedMap_local {L : ℕ} (S : Finset (Site L)) (skew : Bool) {A : SpinCutMatrix (Site L)}
    (hA : A∈spinCutAlgebra (S : Set _)) :
    pairedPhysicalMatrix (physicalSignedMap skew A)∈spinCutAlgebra (excitationPairedSet S : Set _) := by
  let v := gaussianVectorizeEquiv (SpinConfig (Site L))
  let e := regionalMatrixReindex (physicalDoubledRegister (Site L))
  have hL : LinearMap.mulLeft ℂ A = LinearMap.mulLeftRight ℂ (A,(1 : SpinCutMatrix (Site L))ᵀ) := by
    ext1 Y;change A*Y=A*Y*1ᵀ;simp
  have hR : LinearMap.mulRight ℂ Aᴴ = LinearMap.mulLeftRight ℂ ((1 : SpinCutMatrix (Site L)),(Aᴴᵀ)ᵀ) := by
    ext1 Y;change Y*Aᴴ=1*Y*Aᴴᵀᵀ;simp
  have h1 := physicalPairedKronecker_mem S ((spinCutAlgebra _).one_mem) hA
  have h2 := physicalPairedKronecker_mem S (spinEntryStar_mem S hA) ((spinCutAlgebra _).one_mem)
  cases skew <;>
    simp only [pairedPhysicalMatrix,physicalSignedMap,Bool.false_eq_true,ite_false,ite_true,hL,hR,
      map_sub,map_add,physicalTwoSidedMatrix]
  · apply (spinCutAlgebra (excitationPairedSet S : Set (Site L×Bool))).sub_mem
    · exact h1
    · exact h2
  · apply (spinCutAlgebra (excitationPairedSet S : Set (Site L×Bool))).add_mem
    · exact h1
    · exact h2

end TFIMCKG
