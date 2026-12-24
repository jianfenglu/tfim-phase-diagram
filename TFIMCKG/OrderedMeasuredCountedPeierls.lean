module
public import TFIMCKG.OrderedDualCountedMeasuredBand
public import TFIMCKG.OrderedFiniteContourPeierls

/-! The Peierls union is now over the explicit geometric families.
Only the probabilistic payment for distinct physical closed bonds
remains as a supplier, not any contour-cardinality assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedMeasured_no_signed_cross_peierls {V Ω : Type*} [Fintype Ω]
    (w : Ω→ℝ) (hw : ∀ ω,0≤w ω)
    (G : SimpleGraph V) (labels : Ω→OrderedBlockLabels V) (left right : V→Prop)
    (site : ℕ→ℕ→V) (W H : ℕ) (hH : 0<H)
    (hL : ∀ j≤H,left (site 0 j)) (hR : ∀ j≤H,right (site W j))
    (hSite : Set.InjOn (fun p : ℕ×ℕ=>site p.1 p.2) (orderedPrimalRectSites W H))
    (hDisj : ∀ x,left x→¬right x)
    (hGrid : ∀ z,orderedPrimalLabelFits W H z → orderedPrimalPhysicalKeyEdge site z∈G.edgeSet)
    (q : ℝ) (hq : 0≤q) (h3 : 3*q<1)
    (hCost : ∀ C : Finset (Sym2 V),
      orderedMeasuredEventMass w (fun ω=>∀ e∈C,e∈G.edgeSet ∧ e∉(orderedMeasuredOpenGraph G (labels ω)).edgeSet)≤q^C.card) :
    orderedMeasuredEventMass w
      (fun ω=>¬∃ P∈orderedPhysicalCrossingPaths G left right,∃ s,monochromaticPath (labels ω) P s)≤
      ((4*W:ℕ):ℝ)*(3*q)^(H+1)/(1-3*q) := by
  apply orderedMeasured_no_cross_contour_sum w hw
    (fun e ω=>e∈G.edgeSet ∧ e∉(orderedMeasuredOpenGraph G (labels ω)).edgeSet)
    (H+1) (W*H+2) (4*W) q hq h3 (orderedDualPhysicalSupports site W H) _
  · intro ω h
    obtain ⟨k,hk,C,hC,hClosed⟩ := orderedMeasured_no_signed_cross_counted_contour G (labels ω)
      left right site W H hH hL hR hDisj h
    refine ⟨k,hk,C,hC,fun e he=>⟨?_,hClosed e he⟩⟩
    rw [orderedDualPhysicalSupports,if_neg (by have := (Finset.mem_Ico.mp hk).1; omega)] at hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    exact hGrid z ((Finset.mem_filter.mp hD).2.2 z hz)
  · exact fun k _ => orderedDualPhysicalSupports_card site W H k
  · exact fun k _ C hc => (orderedDualPhysicalSupports_size site W H k hSite C hc).ge
  · exact hCost

end TFIMCKG
