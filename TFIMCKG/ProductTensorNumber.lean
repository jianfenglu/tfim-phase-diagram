module
public import TFIMCKG.ProductNumberSummation

/-! Lemma 6.1 in genuine product coordinates on the two-dimensional doubled
qubit lattice. The four-state basis at each site consists of its reference
purification and three orthogonal excitations. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Kronecker

abbrev ExcConfig (s : Type*) := s→Fin 4

def excitationSites {L : ℕ} (z : ExcConfig (Site L)) : Finset (Site L) := Finset.univ.filter (fun x=>z x≠0)

def excitationSplit {L : ℕ} (S : Finset (Site L)) : ExcConfig (Site L)≃ExcConfig S×ExcConfig (SpinOutside S) :=
  Equiv.piEquivPiSubtypeProd (fun x=>x∈S) (fun _=>Fin 4)

private theorem massComp {a b : Type*} [Fintype a] [Fintype b] (e : a≃b) (y : b→ℂ) :
    excitationVectorMass (y∘e)=excitationVectorMass y := e.sum_comp (fun i=>‖y i‖^2)

private theorem mvComp {a b : Type*} [Fintype a] [Fintype b] (e : b≃a) (K : Matrix a a ℂ) (y : a→ℂ) :
    (K.submatrix e e).mulVec (y∘e)=(K.mulVec y)∘e := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (y∘e)∘e.symm=y := by funext i; simp
  rw [he]

private theorem colComp {a b κ : Type*} [Fintype a] [Fintype b] [Fintype κ] (e : b≃a) (K : κ→Matrix a a ℂ) (y : a→ℂ) :
    excitationColumnMass (fun j=>(K j).submatrix e e) (y∘e)=excitationColumnMass K y := by
  simp only [excitationColumnMass,mvComp,massComp]

private theorem vacSplit {L : ℕ} (S : Finset (Site L)) :
    excitationLocalVac (0 : ExcConfig S) (Pi.single (0 : ExcConfig (SpinOutside S)) (1:ℂ))=
      (Pi.single (0 : ExcConfig (Site L)) (1:ℂ))∘(excitationSplit S).symm := by
  classical
  let e := excitationSplit S
  have hz : e 0=(0,0) := rfl
  have he (u : ExcConfig S) (v : ExcConfig (SpinOutside S)) : e.symm (u,v)=0 ↔ u=0 ∧ v=0 := by
    rw [←e.injective.eq_iff,e.apply_symm_apply,hz,Prod.ext_iff]
  funext ⟨u,v⟩
  change (if u=0 then (Pi.single 0 (1:ℂ) : ExcConfig (SpinOutside S)→ℂ) v else 0)=(Pi.single 0 (1:ℂ) : ExcConfig (Site L)→ℂ) (e.symm (u,v))
  by_cases h₁ : u=0 <;> by_cases h₂ : v=0 <;> simp [Pi.single_apply,he,h₁,h₂]

private theorem excSites_nonempty {L : ℕ} {i : ExcConfig (Site L)} (hi : i≠0) : excitationSites i≠∅ := by
  contrapose! hi
  funext x; by_contra hx
  have h : x∈excitationSites i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  rw [hi] at h; exact Finset.notMem_empty _ h

private theorem localVacForm {L : ℕ} (S : Finset (Site L)) (y : ExcConfig (Site L)→ℂ)
    (hy : ∀i,¬Disjoint (excitationSites i) S → y i=0) :
    ∃ ψ : ExcConfig (SpinOutside S)→ℂ,(y∘(excitationSplit S).symm)=excitationLocalVac (0 : ExcConfig S) ψ := by
  let e := excitationSplit S
  refine ⟨fun o=>y (e.symm (0,o)),?_⟩
  funext ⟨i,o⟩
  change y (e.symm (i,o))=(if i=0 then y (e.symm (0,o)) else 0)
  by_cases hi : i=0
  · simp [hi]
  · simp only [hi,ite_false]
    obtain ⟨z,hz⟩ : ∃z,i z≠0 := by
      by_contra! h
      exact hi (funext h)
    have he : e.symm (i,o) z=i z := congrFun (congrArg Prod.fst (e.apply_symm_apply (i,o))) z
    exact hy _ (Finset.not_disjoint_iff.mpr ⟨z.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [he] using hz⟩,z.2⟩)

private def pvStack {n κ : Type*} (K : κ→Matrix n n ℂ) : Matrix (κ×n) n ℂ := Matrix.of fun z j => K z.1 z.2 j

private theorem pvVec {n κ : Type*} [Fintype n] [Fintype κ] (K : κ→Matrix n n ℂ) (y : n→ℂ) :
    excitationVectorMass ((pvStack K).mulVec y)=excitationColumnMass K y := by
  rw [excitationVectorMass,Fintype.sum_prod_type]; rfl

set_option maxHeartbeats 1000000 in
/-- Tensor-local approximation of the actual conjugated columns suffices
for the transported number estimate. All test vectors, all Kraus labels,
and both choices of the square-lattice boundary are included. The constant
precedes the volume and the Kraus type. This theorem makes no inference
from ordinary operator sparsity to true tensor locality. -/
theorem productNumber_bound_of_tensor_cuts :
    ∃ D : ℝ, 0≤D ∧ ∀ (L : ℕ) (b : Boundary) {κ : Type*} [Fintype κ]
      (K : Site L→κ→Matrix (ExcConfig (Site L)) (ExcConfig (Site L)) ℂ) (C : ℝ), 0≤C →
    (∀x j,(K x j).mulVec (Pi.single (0 : ExcConfig (Site L)) (1:ℂ))=0) →
    (∀ (x : Site L) (k : ℕ),
      let S := spinLightConeBall b x k
      let e := (excitationSplit S).symm
      ∃ T : κ→Matrix (ExcConfig S) (ExcConfig S) ℂ,∀z,
        excitationColumnMass (fun j=>(K x j).submatrix e e-(T j ⊗ₖ (1 : Matrix (ExcConfig (SpinOutside S)) _ ℂ))) z
        ≤(C/(1+(k:ℝ))^4)^2*excitationVectorMass z) →
    ∀ y, ∑x,excitationColumnMass (K x) y ≤ (D*C)^2*excitationNumberMass excitationSites y := by
  classical
  obtain ⟨D,hD,h⟩ := productNumber_bound_of_nearVac
  refine ⟨2*D,mul_nonneg (by norm_num) hD,?_⟩
  intro L b κ _ K C hC hΩ hc y
  have hnull (x : Site L) (v : ExcConfig (Site L)→ℂ) (h : ∀i,excitationSites i≠∅ → v i=0) :
      (pvStack (K x)).mulVec v=0 := by
    have hh : v=v 0 • Pi.single (0 : ExcConfig (Site L)) (1:ℂ) := by
      funext i; by_cases hi : i=0
      · subst i; simp
      · have hz := h i (excSites_nonempty hi)
        simp [hz,hi]
    rw [hh,Matrix.mulVec_smul]
    have h' : (pvStack (K x)).mulVec (Pi.single 0 1)=0 := by
      funext i; exact congrFun (hΩ x i.1) i.2
    rw [h',smul_zero]
  have hl (x : Site L) (k : ℕ) (v : ExcConfig (Site L)→ℂ)
      (hk : ∀i,¬Disjoint (excitationSites i) (spinLightConeBall b x k) → v i=0) :
      excitationVectorMass ((pvStack (K x)).mulVec v)≤((2*C)/(1+(k:ℝ))^4)^2*excitationVectorMass v := by
    let S := spinLightConeBall b x k
    let e := (excitationSplit S).symm
    obtain ⟨T,hT⟩ := hc x k
    obtain ⟨ψ,hψ⟩ := localVacForm S v hk
    have hz (j : κ) : ((K x j).submatrix e e).mulVec
        (excitationLocalVac (0 : ExcConfig S) (Pi.single (0 : ExcConfig (SpinOutside S)) (1:ℂ)))=0 := by
      rw [vacSplit,mvComp,hΩ x j]; rfl
    have hh := excitationColumn_nearVac (fun j=>(K x j).submatrix e e) T 0 0 _ hz hT ψ
    rw [←hψ,colComp] at hh
    have hv : excitationVectorMass v=excitationVectorMass ψ :=
      (massComp e v).symm.trans ((congrArg excitationVectorMass hψ).trans (excitationVac_mass 0 ψ))
    exact (pvVec _ _).le.trans (hh.trans_eq (by rw [hv];ring))
  have hh := h L b excitationSites (fun x=>pvStack (K x)) (2*C) (by positivity) hnull hl y
  simp only [pvVec] at hh
  exact hh.trans_eq (by ring)

end TFIMCKG
