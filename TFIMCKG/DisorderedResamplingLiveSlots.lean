module
public import TFIMCKG.DisorderedDependencyLabels
public import TFIMCKG.DisorderedResamplingGenerations
/-! Count active complete-tree addresses, including dummy labels, by
the actual GW tree. Filtering inactive slots prevents the cardinal bill
from charging the entire complete tree. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def disorderedGWLive (b : ℕ) : (d j : ℕ)→DisorderedGWTree b d→(Fin j→Fin b)→Bool
  | _,0,_,_ => true
  | 0,_+1,_,_ => false
  | _+1,_+1,.inl _,_ => false
  | d+1,j+1,.inr cs,i => disorderedGWLive b d j (cs (i 0)) (Fin.tail i)

theorem disorderedGWLive_count (b d j : ℕ) (w : DisorderedGWTree b d) :
    (∑ i : Fin j→Fin b,if disorderedGWLive b d j w i then (1:ℕ) else 0) =
      disorderedGWGeneration b d j w := by
  induction d generalizing j with
  | zero =>
    cases j with
    | zero => simp [disorderedGWLive,disorderedGWGeneration]
    | succ j => simp [disorderedGWLive,disorderedGWGeneration]
  | succ d ih =>
    cases j with
    | zero => simp [disorderedGWLive,disorderedGWGeneration]
    | succ j =>
      rcases w with (a|cs)
      · simp [disorderedGWLive,disorderedGWGeneration]
      · let e : Fin b×(Fin j→Fin b) ≃ (Fin (j+1)→Fin b) := Fin.consEquiv (fun _=>Fin b)
        rw [←Fintype.sum_equiv e
          (fun i=>if disorderedGWLive b d j (cs i.1) i.2 then (1:ℕ) else 0) _
          (fun i=>by
            change (if disorderedGWLive b d j (cs i.1) i.2 then 1 else 0)=
              if disorderedGWLive b d j (cs ((e i) 0)) (Fin.tail (e i)) then 1 else 0
            have he : Fin.tail (e i)=i.2 := by funext t; rfl
            rw [he]; rfl),Fintype.sum_prod_type]
        simp [ih,disorderedGWGeneration]

theorem disorderedGWForestLive_card (b d k j : ℕ) (w : DisorderedGWForest b d k) :
    ((Finset.univ : Finset (Fin k×(Fin j→Fin b))).filter
      (fun i=>disorderedGWLive b d j (w i.1) i.2)).card =
      disorderedGWForestGeneration b d k j w := by
  rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  unfold disorderedGWForestGeneration
  exact Finset.sum_congr rfl (fun i _=>disorderedGWLive_count b d j (w i))

theorem disorderedPhysicalSupport_card_from_live {V : Type*} [DecidableEq V]
    (b d k j : ℕ) (w : DisorderedGWForest b d k) (S : Finset V)
    (label : Fin k×(Fin j→Fin b)→Option V)
    (h : ∀ v∈S,∃ i,disorderedGWLive b d j (w i.1) i.2=true ∧ label i=some v) :
    S.card≤disorderedGWForestGeneration b d k j w := by
  let Q := (Finset.univ : Finset (Fin k×(Fin j→Fin b))).filter
    (fun i=>disorderedGWLive b d j (w i.1) i.2)
  have hq : Q.card=disorderedGWForestGeneration b d k j w := disorderedGWForestLive_card b d k j w
  rw [←hq]
  calc
    S.card = (S.map ⟨Option.some,Option.some_injective _⟩).card := by simp
    _ ≤ (Q.image label).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨i,hi,he⟩ := h v hv
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,he⟩
    _ ≤ _ := Finset.card_image_le
end TFIMCKG
