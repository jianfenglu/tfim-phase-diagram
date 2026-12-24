module
public import TFIMCKG.OrderedFKIntrinsicBoundary

/-! Deterministic contraction count for one exploration annulus:
successful joining tests form a forest oriented toward older roots.
Every tested child can be erased from the list of candidate
predecessors. Successful no-inward-bridge tests erase disjoint
dying labels. Overlap of the joining patches is immaterial. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

/-- Descendant labels may all choose representatives among the
un-erased old labels. The strict rank is a computational certificate
that successful parent joins do not form a cycle. -/
theorem orderedAnnulus_forest_count {L N : Type*}
    (old dying joined : Finset L) (new : Finset N)
    (hD : dying ⊆ old) (hJ : joined ⊆ old) (hDJ : Disjoint dying joined)
    (parent : L → L) (rank : L → ℕ) (desc : L → Option N)
    (hParent : ∀ x ∈ joined, parent x ∈ old ∧ rank (parent x) < rank x ∧ desc (parent x) = desc x)
    (hDie : ∀ x ∈ dying, desc x = none)
    (hNew : ∀ y ∈ new, ∃ x ∈ old, desc x = some y) :
    new.card ≤ old.card-(dying.card+joined.card) := by
  classical
  let remaining := old \ (dying ∪ joined)
  have hRep (y : N) (x : L) (hx : x ∈ old) (hDesc : desc x = some y) :
      ∃ a ∈ remaining, desc a = some y := by
    induction x using (measure rank).wf.induction with
    | h x ih =>
      have hNotD : x ∉ dying := by
        intro hd
        have he := (hDie x hd).symm.trans hDesc
        cases he
      by_cases hJ' : x ∈ joined
      · obtain ⟨hpar,hrank,heq⟩ := hParent x hJ'
        exact ih _ hrank hpar (heq.trans hDesc)
      · exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,by simp [hNotD,hJ']⟩,hDesc⟩
  have hSub : new.image Option.some ⊆ remaining.image desc := by
    intro o ho
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨x,hx,hDesc⟩ := hNew y hy
    obtain ⟨a,ha,hVal⟩ := hRep y x hx hDesc
    exact Finset.mem_image.mpr ⟨a,ha,hVal⟩
  have hCard := (Finset.card_le_card hSub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (Option.some_injective N)] at hCard
  have hU : dying ∪ joined ⊆ old := Finset.union_subset hD hJ
  have hR : remaining.card = old.card-(dying.card+joined.card) := by
    unfold remaining
    rw [Finset.card_sdiff_of_subset hU,Finset.card_union_of_disjoint hDJ]
  exact hCard.trans_eq hR

/-- The excess-past-one potential pays one unit for each successful
test when the test family has at most k-1 members. -/
theorem orderedAnnulus_excess_drop (k k' t : ℕ) (hDecrease : k' ≤ k-t) (hTest : t ≤ k-1) :
    t ≤ (k-1)-(k'-1) := by omega

end TFIMCKG
