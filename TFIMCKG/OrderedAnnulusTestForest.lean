module
public import TFIMCKG.OrderedAnnulusNestedDrop

/-! Combine the actual outcome of a local test family with the
nested forest count. Each test is counted once, whether it kills
a label or realizes one of its prescribed parent joins. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedAnnulus_test_forest_drop {E V : Type*} [Fintype V]
    (s d : E → V) (R R' : V → Prop) (hR : ∀ u, R u → R' u) (a w : E → Bool)
    (hMask : orderedAnnulusRegionMask s d R a=w)
    (Source FrontOld FrontNew : V → Prop)
    (hSource : ∀ u, Source u → R u) (hFront : ∀ u, FrontNew u → ¬R u)
    (hCross : ∀ e u v, a e=true → R u → ¬R v →
      ((s e=u ∧ d e=v) ∨ (d e=u ∧ s e=v)) → FrontOld u) :
    let L := Quotient (fkClusterSetoid s d w)
    let Active := orderedAnnulusActiveLabels s d w Source FrontOld
    ∀ (T : Finset L) (_ : T⊆Active)
      (Death Success : L → Prop) (parent : L → L) (rank : L → ℕ),
      (∀ k∈T, Success k → ¬Death k → parent k∈Active ∧ rank (parent k)<rank k ∧ ∃ x y,
        Quotient.mk (fkClusterSetoid s d w) x=k ∧ Quotient.mk (fkClusterSetoid s d w) y=parent k ∧
        fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R' a) x y) →
      (∀ k∈T, Success k → Death k → ∃ x, R x ∧ Quotient.mk (fkClusterSetoid s d w) x=k ∧
        ∀ e u v, R u → ¬R v → ((s e=u ∧ d e=v) ∨ (d e=u ∧ s e=v)) →
          fkIntrinsicConnected s d w x u → a e=false) →
      (orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d R' a) Source FrontNew).card ≤
        Active.card-(T.filter Success).card := by
  dsimp only
  intro T hT Death Success parent rank hp hd
  let D := (T.filter Success).filter Death
  let J := (T.filter Success).filter (fun k => ¬Death k)
  have hD := (Finset.filter_subset Death (T.filter Success)).trans ((Finset.filter_subset Success T).trans hT)
  have hJ := (Finset.filter_subset (fun k => ¬Death k) (T.filter Success)).trans ((Finset.filter_subset Success T).trans hT)
  have hNo : Disjoint D J := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hN : D.card+J.card=(T.filter Success).card := by
    unfold D J
    exact Finset.card_filter_add_card_filter_not _
  have hP : ∀ k∈J, parent k∈orderedAnnulusActiveLabels s d w Source FrontOld ∧
      rank (parent k)<rank k ∧ ∃ x y, Quotient.mk (fkClusterSetoid s d w) x=k ∧
        Quotient.mk (fkClusterSetoid s d w) y=parent k ∧
        fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R' a) x y := by
    intro k hk
    obtain ⟨hp',hn⟩ := Finset.mem_filter.mp hk
    obtain ⟨ht,hq⟩ := Finset.mem_filter.mp hp'
    exact hp k ht hq hn
  have hF : ∀ k∈D, ∃ x, R x ∧ Quotient.mk (fkClusterSetoid s d w) x=k ∧
      ∀ e u v, R u → ¬R v → ((s e=u ∧ d e=v) ∨ (d e=u ∧ s e=v)) →
        fkIntrinsicConnected s d w x u → a e=false := by
    intro k hk
    obtain ⟨hp',hn⟩ := Finset.mem_filter.mp hk
    obtain ⟨ht,hq⟩ := Finset.mem_filter.mp hp'
    exact hd k ht hq hn
  have h := orderedAnnulus_nested_forest_drop s d R R' hR a w hMask Source FrontOld FrontNew hSource hFront hCross
    D J hD hJ hNo parent rank hP hF
  rwa [hN] at h

end TFIMCKG
