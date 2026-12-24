module
public import TFIMCKG.OrderedFKCompareOrientation
public import TFIMCKG.CriticalTorusTranslation
public import TFIMCKG.CriticalSimonTorusEmbedding

/-! The actual free square of side 2r+1 embedded at an arbitrary
spatial location in the periodic finite Trotter mesh. The time
coordinate, including the temporal seam edges, is unchanged. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedTorusCompareVertex {r L : ℕ} [NeZero L] (h : 2*r+3≤L) (M : ℕ) (o : Site L) :
    FKTrotterVertex (2*r+1) M ↪ FKTrotterVertex L M :=
  (simonTorusInnerVertex h M).trans ((criticalSiteTranslate o).toEmbedding.prodMap (Function.Embedding.refl _))

def orderedTorusCompareEdge {r L : ℕ} [NeZero L] (h : 2*r+3≤L) (M : ℕ) (o : Site L) :
    FKTrotterEdge (2*r+1) M .free ↪ FKTrotterEdge L M .periodic :=
  (simonTorusInnerEdge h M).trans
    (((criticalBondTranslate o).toEmbedding.prodMap (Function.Embedding.refl _)).sumMap
      ((criticalSiteTranslate o).toEmbedding.prodMap (Function.Embedding.refl _)))

theorem orderedTorusCompare_incidence {r L : ℕ} [NeZero L] (h : 2*r+3≤L) (M : ℕ) (o : Site L) :
    OrderedFKSameUndirected ((orderedTorusCompareVertex h M o) ∘ fkTrotterSrc)
      ((orderedTorusCompareVertex h M o) ∘ fkTrotterDst)
      (fkTrotterSrc ∘ orderedTorusCompareEdge h M o)
      (fkTrotterDst ∘ orderedTorusCompareEdge h M o) := by
  let φ := (criticalSiteTranslate o).toEmbedding.prodMap
    (Function.Embedding.refl (Fin (M+1)))
  let ψ := ((criticalBondTranslate o).toEmbedding.prodMap (Function.Embedding.refl (Fin (M+1)))).sumMap φ
  have hₒ (e : FKTrotterEdge L M .periodic) :
      (φ (fkTrotterSrc e)=fkTrotterSrc (ψ e)∧φ (fkTrotterDst e)=fkTrotterDst (ψ e))∨
      (φ (fkTrotterSrc e)=fkTrotterDst (ψ e)∧φ (fkTrotterDst e)=fkTrotterSrc (ψ e)) := by
    rcases e with ⟨e,t⟩|⟨x,t⟩
    · rcases criticalBondTranslate_incidence o e with ⟨hs,hd⟩|⟨hs,hd⟩
      · exact Or.inl ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
      · exact Or.inr ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
  intro e
  rcases simonTorusInnerEdge_incidence h M e with ⟨hs,hd⟩|⟨hs,hd⟩ <;>
    rcases hₒ (simonTorusInnerEdge h M e) with ⟨hs',hd'⟩|⟨hs',hd'⟩
  · exact Or.inl ⟨(congrArg φ hs).trans hs',(congrArg φ hd).trans hd'⟩
  · exact Or.inr ⟨(congrArg φ hs).trans hs',(congrArg φ hd).trans hd'⟩
  · exact Or.inr ⟨(congrArg φ hs).trans hd',(congrArg φ hd).trans hs'⟩
  · exact Or.inl ⟨(congrArg φ hs).trans hd',(congrArg φ hd).trans hs'⟩

theorem orderedTorusCompare_coupling {r L : ℕ} [NeZero L] (h : 2*r+3≤L) (M : ℕ)
    (o : Site L) (K g : ℝ) (e : FKTrotterEdge (2*r+1) M .free) :
    fkTrotterCoupling (b:=.periodic) K g (orderedTorusCompareEdge h M o e) =
      fkTrotterCoupling (b:=.free) K g e := by
  rcases e with e|e <;> rfl

theorem orderedTorusCompare_weight_eq {r L : ℕ} [NeZero L] (h : 2*r+3≤L) (M : ℕ)
    (o : Site L) (K g : ℝ) :
    let e := orderedTorusCompareEdge h M o
    let v := orderedTorusCompareVertex h M o
    let s := @fkTrotterSrc L M .periodic
    let d := @fkTrotterDst L M .periodic
    let J := fkTrotterCoupling (L:=L) (M:=M) (b:=.periodic) K g
    orderedFKCompareWeight e s d J =
      fkBoundarySliceWeight
        (Sum.elim (v ∘ fkTrotterSrc) (fun p : orderedFKCompareExterior e=>s p.val))
        (Sum.elim (v ∘ fkTrotterDst) (fun p : orderedFKCompareExterior e=>d p.val))
        (Sum.elim (fkTrotterCoupling (b:=.free) K g)
          (fun p : orderedFKCompareExterior e=>J p.val)) := by
  intro e v s d J
  rw [orderedFKCompareWeight_of_chart e v s d _ _ J (orderedTorusCompare_incidence h M o)]
  have hJ : J ∘ orderedFKCompareSplit e =
      Sum.elim (fkTrotterCoupling (L:=2*r+1) (M:=M) (b:=.free) K g)
        (fun p : orderedFKCompareExterior e=>J p.val) := by
    funext z
    rcases z with z|z
    · exact orderedTorusCompare_coupling h M o K g z
    · rfl
  rw [hJ]

end TFIMCKG
