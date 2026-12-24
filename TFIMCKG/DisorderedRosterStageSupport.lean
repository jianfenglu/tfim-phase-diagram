module
public import TFIMCKG.DisorderedRosterStageCuts
public import TFIMCKG.DisorderedResamplingLiveSlots
/-! At a well-formed stage checkpoint, deduplicated material support
is bounded by the actual GW population in that generation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V : Type*} [DecidableEq V]

theorem disorderedMaterialCard_le_stage {b n k : ℕ} (w : DisorderedGWCoinsForest b n k)
    (j : Fin (n+1)) (L : DisorderedMaterialAddress b n k→Option V)
    (hDepth : ∀ a x,L a=some x → a.2.1.val=j.val)
    (hLive : disorderedRosterIsLive (disorderedMaterialSlotLive w) L) :
    (disorderedMaterialSupport L).card≤
      disorderedGWForestGeneration b n k j.val (disorderedGWCoinsForestTree b n k w) := by
  let label (a : Fin k×(Fin j.val→Fin b)) := L (a.1,⟨j,a.2⟩)
  apply disorderedPhysicalSupport_card_from_live b n k j.val _ _ label
  intro x hx
  obtain ⟨a,ha⟩ := (disorderedmem_materialSupport _ _).1 hx
  rcases a with ⟨i,q,t⟩
  have hq : q=j := Fin.ext (hDepth _ _ ha)
  subst q
  exact ⟨(i,t), hLive _ _ ha,ha⟩

theorem disorderedMaterialCard_stageCut {b n k : ℕ}
    (e : Fin (Fintype.card (DisorderedForestAddress b n k))≃DisorderedForestAddress b n k)
    (w : DisorderedGWCoinsForest b n k) (j : Fin (n+1)) (t : ℕ)
    (hCut : ∀ i : Fin (Fintype.card (DisorderedForestAddress b n k)),
      i.val<t ↔ disorderedGWAddressDepth b n (e i).2<j.val)
    (L : DisorderedMaterialAddress b n k→Option V)
    (hWindow : disorderedRosterIsLive
      (disorderedRosterPending (disorderedActualSchedule b n k e) (fun a=>a.2.1.val=0) t) L)
    (hLive : disorderedRosterIsLive (disorderedMaterialSlotLive w) L) :
    (disorderedMaterialSupport L).card≤
      disorderedGWForestGeneration b n k j.val (disorderedGWCoinsForestTree b n k w) := by
  apply disorderedMaterialCard_le_stage w j L _ hLive
  intro a x hx
  exact disorderedPending_stage_depth e t j.val (Nat.le_of_lt_succ j.isLt) hCut a (hWindow _ _ hx)

end TFIMCKG
