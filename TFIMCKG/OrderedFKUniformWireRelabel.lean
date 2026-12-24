module
public import TFIMCKG.OrderedFKCompareOrientation
public import TFIMCKG.OrderedFKFixedWireBridge

/-! Reindex the inner bonds of a wired comparison while keeping
every exterior anchor and its coupling unchanged. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

universe u
variable {V E F G : Type u} [Fintype V] [Fintype E] [Fintype F] [Fintype G]

theorem orderedFKWireSlice_relabel_inner
    (e : E≃F) (s d : E→V) (t u : F→V) (hEnds : OrderedFKSameUndirected s d (t∘e) (u∘e))
    (J : E→ℝ) (K : F→ℝ) (hJ : ∀ a,J a=K (e a))
    (S D : G→V) (L : G→ℝ)
    (P : (E→Bool)→ℝ) (Q : (F→Bool)→ℝ) (hP : ∀ a,P (a∘e)=Q a) :
    orderedFKWireSliceAverage (Sum.elim s S) (Sum.elim d D) (Sum.elim J L) P =
      orderedFKWireSliceAverage (Sum.elim t S) (Sum.elim u D) (Sum.elim K L) Q := by
  let f := Equiv.sumCongr e (Equiv.refl G)
  let B := Equiv.arrowCongr e (Equiv.refl Bool)
  let s' := Sum.elim s S
  let d' := Sum.elim d D
  let T := Sum.elim t S
  let U := Sum.elim u D
  let J' := Sum.elim J L
  let K' := Sum.elim K L
  have hSD : OrderedFKSameUndirected s' d' (T∘f) (U∘f) := by
    rintro (a|b)
    · exact hEnds a
    · exact Or.inl ⟨rfl,rfl⟩
  have hJK : J'=K'∘f := by
    funext a
    rcases a with a|a
    · exact hJ a
    · rfl
  have hWeight (a : E→Bool) :
      fkBoundarySliceWeight s' d' J' (a,fun _=>true) =
        fkBoundarySliceWeight T U K' (B a,fun _=>true) := by
    unfold fkBoundarySliceWeight
    have hA : (Sum.elim (B a) (fun _=>true)) ∘ f=Sum.elim a (fun _=>true) := by
      funext z
      rcases z with z|z
      · change a (e.symm (e z))=a z
        rw [e.symm_apply_apply]
      · rfl
    rw [hJK,orderedFKSameUndirected_marginal _ _ _ _ hSD,←hA]
    exact orderedFKMarginal_relabel f T U K' _
  have hTest (a : E→Bool) : P a=Q (B a) := by
    have ha : B a∘e=a := by funext z; change a (e.symm (e z))=a z; rw [e.symm_apply_apply]
    simpa only [ha] using hP (B a)
  unfold orderedFKWireSliceAverage finiteSliceMean finiteSlicePartition
  apply congrArg₂ (·/·)
  · apply Fintype.sum_equiv B
    intro a
    exact congrArg₂ (·*·) (hWeight a) (hTest a)
  · exact Fintype.sum_equiv B _ _ hWeight

theorem orderedFKUniformWire_relabel_inner
    (e : E≃F) (s d : E→V) (t u : F→V) (hEnds : OrderedFKSameUndirected s d (t∘e) (u∘e))
    (J : E→ℝ) (K : F→ℝ) (hJ : ∀ a,J a=K (e a))
    (P : (E→Bool)→ℝ) (Q : (F→Bool)→ℝ) (hP : ∀ a,P (a∘e)=Q a) (δ : ℝ)
    (hb : OrderedUniformWireUpper s d J P δ) :
    OrderedUniformWireUpper t u K Q δ := by
  intro G _ S D L hL
  rw [←orderedFKWireSlice_relabel_inner e s d t u hEnds J K hJ S D L P Q hP]
  exact hb G S D L hL

end TFIMCKG
