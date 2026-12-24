module
public import TFIMCKG.OrderedFKOpenBoxChart
public import TFIMCKG.OrderedFKRegisteredSlice

/-! Exact induced open mesh registered in its own open normalized
finite FK law. The time circle and temporal successor are unchanged. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedOpenBoxVertex {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L) (M : ℕ) :
    FKTrotterVertex S M↪FKTrotterVertex L M :=
  (orderedOpenBoxSite a b ha hb).prodMap (Function.Embedding.refl _)

def orderedOpenBoxEdge {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L) (M : ℕ) :
    FKTrotterEdge S M .free↪FKTrotterEdge L M .free :=
  ((orderedOpenBoxBond a b ha hb).prodMap (Function.Embedding.refl _)).sumMap
    (orderedOpenBoxVertex a b ha hb M)

theorem orderedOpenBoxMesh_incidence {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L) (M : ℕ) :
    OrderedFKSameUndirected (orderedOpenBoxVertex a b ha hb M∘fkTrotterSrc)
      (orderedOpenBoxVertex a b ha hb M∘fkTrotterDst)
      (fkTrotterSrc∘orderedOpenBoxEdge a b ha hb M) (fkTrotterDst∘orderedOpenBoxEdge a b ha hb M) := by
  rintro (⟨e,t⟩|⟨x,t⟩)
  · rcases orderedOpenBoxBond_incidence a b ha hb e with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact Or.inl ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
    · exact Or.inr ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem orderedOpenBoxVertex_range {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L)
    (M : ℕ) (p : FKTrotterVertex L M) :
    p∈Set.range (orderedOpenBoxVertex a b ha hb M)↔
      p.1∈Set.range (orderedOpenBoxSite a b ha hb) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.1,rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨(x,p.2),Prod.ext hx rfl⟩

theorem orderedOpenBoxMesh_range {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L)
    (M : ℕ) (p : FKTrotterEdge L M .free) :
    p∈Set.range (orderedOpenBoxEdge a b ha hb M)↔
      fkTrotterSrc p∈Set.range (orderedOpenBoxVertex a b ha hb M) ∧
      fkTrotterDst p∈Set.range (orderedOpenBoxVertex a b ha hb M) := by
  constructor
  · rintro ⟨e,rfl⟩
    rcases orderedOpenBoxMesh_incidence a b ha hb M e with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact ⟨⟨_,hs⟩,⟨_,hd⟩⟩
    · exact ⟨⟨_,hd⟩,⟨_,hs⟩⟩
  · intro h
    rcases p with ⟨e,t⟩|⟨x,t⟩
    · obtain ⟨f,hf⟩ := (orderedOpenBoxBond_range a b ha hb e).mpr
        ⟨(orderedOpenBoxVertex_range a b ha hb M (spinSpatialSrc e,t)).mp h.1,
          (orderedOpenBoxVertex_range a b ha hb M (spinSpatialDst e,t)).mp h.2⟩
      exact ⟨.inl (f,t),congrArg (fun f=>(Sum.inl (f,t) : FKTrotterEdge L M .free)) hf⟩
    · obtain ⟨u,hu⟩ := (orderedOpenBoxVertex_range a b ha hb M (x,t)).mp h.1
      exact ⟨.inr (u,t),congrArg (fun x=>(Sum.inr (x,t) : FKTrotterEdge L M .free)) hu⟩

theorem orderedOpenBoxMesh_coupling {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L)
    (M : ℕ) (K g : ℝ) (e : FKTrotterEdge S M .free) :
    fkTrotterCoupling K g (orderedOpenBoxEdge a b ha hb M e)=fkTrotterCoupling K g e := by
  rcases e with e|e <;> rfl

def orderedOpenBox_registeredSlice {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L)
    (M : ℕ) (K g : ℝ) :
    OrderedFKRegisteredSlice (@fkTrotterSrc L M .free) (@fkTrotterDst L M .free) (fkTrotterCoupling K g)
      (@fkTrotterSrc S M .free) (@fkTrotterDst S M .free) (fkTrotterCoupling K g) where
  v := orderedOpenBoxVertex a b ha hb M
  e := orderedOpenBoxEdge a b ha hb M
  weight := by
    let v := orderedOpenBoxVertex a b ha hb M
    let e := orderedOpenBoxEdge a b ha hb M
    let J := fkTrotterCoupling (L:=L) (M:=M) (b:=.free) K g
    rw [orderedFKCompareWeight_of_chart e v fkTrotterSrc fkTrotterDst _ _ J
      (orderedOpenBoxMesh_incidence a b ha hb M)]
    unfold orderedExteriorDomainWeight
    congr 1
    funext p
    rcases p with p|p
    · exact orderedOpenBoxMesh_coupling a b ha hb M K g p
    · rfl

end TFIMCKG
