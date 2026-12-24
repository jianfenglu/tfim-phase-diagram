module
public import TFIMCKG.OrderedFKCompareOrientation
public import TFIMCKG.OrderedFKIntrinsicEmbedding

/-! An exact supported subgraph chart, with orientation-free edges,
preserves all internal paths rather than only connection weights. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedIntrinsicConnected_embedding_unordered
    {V W E F : Type*} [Fintype V] [Fintype E] (ev : V↪W) (ee : E↪F)
    (s d : E→V) (S D : F→W) (a : E→Bool) (b : F→Bool)
    (hi : OrderedFKSameUndirected (ev∘s) (ev∘d) (S∘ee) (D∘ee))
    (hOpen : ∀ e,a e=b (ee e))
    (hOutside : ∀ e,b e=true → ((∃ x,ev x=S e)∨(∃ x,ev x=D e))→∃ z,ee z=e)
    (x y : V) :
    fkIntrinsicConnected s d a x y↔fkIntrinsicConnected S D b (ev x) (ev y) := by
  let test (e : E) := ev (s e)=S (ee e) ∧ ev (d e)=D (ee e)
  let s' (e : E) := if test e then s e else d e
  let d' (e : E) := if test e then d e else s e
  have hOrd (e) : ev (s' e)=S (ee e) ∧ ev (d' e)=D (ee e) := by
    by_cases ht : test e
    · exact ⟨by simpa only [s',if_pos ht] using ht.1,by simpa only [d',if_pos ht] using ht.2⟩
    · rcases hi e with h|h
      · exact (ht h).elim
      · have hs : ev (d e)=S (ee e) := h.2
        have hd : ev (s e)=D (ee e) := h.1
        exact ⟨by simpa only [s',if_neg ht] using hs,by simpa only [d',if_neg ht] using hd⟩
  have hSame : OrderedFKSameUndirected s d s' d' := by
    intro e
    by_cases hc : test e
    · exact Or.inl ⟨by simp [s',hc],by simp [d',hc]⟩
    · exact Or.inr ⟨by simp [d',hc],by simp [s',hc]⟩
  exact (orderedFKSameUndirected_intrinsic s d s' d' hSame a x y).trans
    (orderedIntrinsicConnected_embedding ev ee s' d' S D a b hOrd hOpen hOutside x y)

theorem orderedIntrinsicConnected_masked_chart
    {V W E F : Type*} [Fintype V] [Fintype E] (ev : V↪W) (ee : E↪F)
    (s d : E→V) (S D : F→W) (w : F→Bool) (R : V→Prop) (Q : W→Prop)
    (hi : OrderedFKSameUndirected (ev∘s) (ev∘d) (S∘ee) (D∘ee))
    (hQ : ∀ x,Q (ev x)↔R x)
    (hJ : ∀ f,Q (S f)→Q (D f)→∃ e,ee e=f)
    (x y : V) :
    fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R (w∘ee)) x y ↔
      fkIntrinsicConnected S D (orderedAnnulusRegionMask S D Q w) (ev x) (ev y) := by
  apply orderedIntrinsicConnected_embedding_unordered ev ee s d S D _ _ hi _ _ x y
  · intro e
    rcases hi e with ⟨hs,hd⟩|⟨hs,hd⟩
    · change ev (s e)=S (ee e) at hs
      change ev (d e)=D (ee e) at hd
      have h₁ : Q (S (ee e))↔R (s e) := by rw [←hs]; exact hQ (s e)
      have h₂ : Q (D (ee e))↔R (d e) := by rw [←hd]; exact hQ (d e)
      simp [orderedAnnulusRegionMask,Function.comp_def,h₁,h₂]
    · change ev (s e)=D (ee e) at hs
      change ev (d e)=S (ee e) at hd
      have h₁ : Q (D (ee e))↔R (s e) := by rw [←hs]; exact hQ (s e)
      have h₂ : Q (S (ee e))↔R (d e) := by rw [←hd]; exact hQ (d e)
      simp [orderedAnnulusRegionMask,Function.comp_def,h₁,h₂,and_comm]
  · intro f hf _
    change (w f && decide (Q (S f)∧Q (D f)))=true at hf
    have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp hf).2
    exact hJ f hh.1 hh.2

end TFIMCKG
