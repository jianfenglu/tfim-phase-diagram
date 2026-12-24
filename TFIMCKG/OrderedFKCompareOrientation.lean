module
public import TFIMCKG.OrderedFKComparisonLocalLaw

/-! Choosing an orientation for a spatial bond does not change the
finite joint Gibbs spin law or any exterior partition mass. This
permits a free-square chart to be used with arbitrary ambient
undirected bond enumeration. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E]

def OrderedFKSameUndirected (s d t u : E→V) : Prop :=
  ∀ e,(s e=t e∧d e=u e)∨(s e=u e∧d e=t e)

theorem orderedFKSameUndirected_compatible (s d t u : E→V)
    (h : OrderedFKSameUndirected s d t u) (a : E→Bool) (z : V→Bool) :
    fkColorCompatible s d a z↔fkColorCompatible t u a z := by
  constructor <;> intro hz e he
  · rcases h e with ⟨hs,hd⟩|⟨hs,hd⟩
    · simpa only [hs,hd] using hz e he
    · simpa only [hs,hd] using (hz e he).symm
  · rcases h e with ⟨hs,hd⟩|⟨hs,hd⟩
    · simpa only [hs,hd] using hz e he
    · simpa only [hs,hd] using (hz e he).symm

theorem orderedFKSameUndirected_marginal (s d t u : E→V)
    (h : OrderedFKSameUndirected s d t u) (J : E→ℝ) (a : E→Bool) :
    fkFreeBondMarginal s d J a=fkFreeBondMarginal t u J a := by
  unfold fkFreeBondMarginal
  apply Finset.sum_congr rfl
  intro z _
  simp only [fkJointWeight,orderedFKSameUndirected_compatible s d t u h a z]

theorem orderedFKSameUndirected_intrinsic (s d t u : E→V)
    (h : OrderedFKSameUndirected s d t u) (a : E→Bool) (x y : V) :
    fkIntrinsicConnected s d a x y↔fkIntrinsicConnected t u a x y := by
  have directional {s d t u : E→V} (hh : OrderedFKSameUndirected s d t u) :
      fkIntrinsicConnected s d a x y→fkIntrinsicConnected t u a x y := by
    intro he
    induction he with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    | rel v w h'
      => obtain ⟨e,he,hs,hd⟩ := h'
         rcases hh e with ⟨ls,ld⟩|⟨ls,ld⟩
         · exact Relation.EqvGen.rel _ _ ⟨e,he,ls.symm.trans hs,ld.symm.trans hd⟩
         · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e,he,ld.symm.trans hd,ls.symm.trans hs⟩)
  refine ⟨directional h,directional ?_⟩
  intro e
  rcases h e with ⟨hs,hd⟩|⟨hs,hd⟩
  · exact Or.inl ⟨hs.symm,hd.symm⟩
  · exact Or.inr ⟨hd.symm,hs.symm⟩

theorem orderedFKCompareWeight_of_chart {U F : Type*} [Fintype F]
    (e : E↪F) (i : U→V) (s d : F→V) (s₀ d₀ : E→U) (J : F→ℝ) :
    (∀ a,(i (s₀ a)=s (e a)∧i (d₀ a)=d (e a))∨(i (s₀ a)=d (e a)∧i (d₀ a)=s (e a))) →
    orderedFKCompareWeight e s d J =
      fkBoundarySliceWeight
        (Sum.elim (i∘s₀) (fun b : orderedFKCompareExterior e=>s b.val))
        (Sum.elim (i∘d₀) (fun b : orderedFKCompareExterior e=>d b.val))
        (J∘orderedFKCompareSplit e) := by
  intro h
  let S := Sum.elim (i∘s₀) (fun b : orderedFKCompareExterior e=>s b.val)
  let D := Sum.elim (i∘d₀) (fun b : orderedFKCompareExterior e=>d b.val)
  have hh : OrderedFKSameUndirected S D (s∘orderedFKCompareSplit e) (d∘orderedFKCompareSplit e) := by
    rintro (a|b)
    · exact h a
    · exact Or.inl ⟨rfl,rfl⟩
  funext z
  exact (orderedFKSameUndirected_marginal _ _ _ _ hh _ _).symm

end TFIMCKG
