module
public import TFIMCKG.OrderedDualPrimalBondLabels
public import TFIMCKG.OrderedDualMeasuredBandContour
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The no-crossing contour gives exactly as many distinct closed
primal bonds as its dual length, not just a list with repetitions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedDualPath_distinct_primal_labels (W H : ℕ) (f : ℕ→ℕ→Bool)
    {a b : OrderedDualRectVertex W H} (p : (orderedDualRectGraph W H f).Walk a b) (hp : p.IsPath) :
    ∃ C : Finset OrderedPrimalBondKey,
      C.card=p.length ∧ ∀ k∈C,orderedPrimalLabelFits W H k ∧ orderedPrimalLabelIsCut f k := by
  let G := orderedDualRectGraph W H f
  let e := p.edges.toFinset
  let T := e.subtype (· ∈ G.edgeSet)
  let ι : G.edgeSet ↪ OrderedPrimalBondKey :=
    ⟨orderedDualChosenPrimal W H f,orderedDualChosenPrimal_injective W H f⟩
  let C := T.map ι
  have he : e.filter (·∈ G.edgeSet)=e := by
    apply Finset.filter_true_of_mem
    intro k hk
    exact p.edges_subset_edgeSet (List.mem_toFinset.mp hk)
  have hCard : C.card=p.length := by
    unfold C T
    rw [Finset.card_map,Finset.card_subtype,he]
    unfold e
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,p.length_edges]
  refine ⟨C,hCard,?_⟩
  intro k hk
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hk
  exact ⟨(orderedDualChosenPrimal_spec W H f v).1,(orderedDualChosenPrimal_spec W H f v).2.1⟩

def orderedClosedPrimalLabel {V : Type*} (G : SimpleGraph V) (site : ℕ→ℕ→V) : OrderedPrimalBondKey→Prop
  | .inl (i,j) => ¬G.Adj (site i j) (site (i+1) j)
  | .inr (i,j) => ¬G.Adj (site i j) (site i (j+1))

theorem orderedDual_no_cross_has_many_distinct_closed_bonds {V : Type*}
    (G : SimpleGraph V) (left right : V→Prop) (site : ℕ→ℕ→V)
    (W H : ℕ) (hH : 0<H) (hL : ∀ j≤H,left (site 0 j)) (hR : ∀ j≤H,right (site W j))
    (hNo : ¬∃ a b,left a∧right b∧G.Reachable a b) :
    ∃ C : Finset OrderedPrimalBondKey, H+1≤C.card ∧
      ∀ k∈C,orderedPrimalLabelFits W H k ∧ orderedClosedPrimalLabel G site k := by
  let col := fun i j => orderedPrimalReachColor G left (site i j)
  obtain ⟨p,hp,hLen⟩ := orderedDual_measuredBand_extract G left right site W H hH hL hR hNo
  obtain ⟨C,hCard,hCut⟩ := orderedDualPath_distinct_primal_labels W H col p hp
  refine ⟨C,by rw [hCard]; exact hLen,?_⟩
  intro k hk
  obtain ⟨hf,hc⟩ := hCut k hk
  refine ⟨hf,?_⟩
  rcases k with ⟨i,j⟩|⟨i,j⟩
  · exact orderedPrimalReachColor_cut_is_closed G left hc
  · exact orderedPrimalReachColor_cut_is_closed G left hc

end TFIMCKG
