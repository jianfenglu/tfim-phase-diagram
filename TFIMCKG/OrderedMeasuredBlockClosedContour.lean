module
public import TFIMCKG.OrderedMeasuredBandGraph
public import TFIMCKG.OrderedDualPhysicalBondEmbedding

/-! The measured sign test itself, rather than an auxiliary
graph event: absence of a nonzero constant-sign crossing yields
many different actual closed bonds in the physical block model. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedMeasured_missing_signed_cross_has_closed_bonds {V : Type*}
    (G : SimpleGraph V) (labels : OrderedBlockLabels V) (left right : V→Prop)
    (site : ℕ→ℕ→V) (W H : ℕ) (hH : 0<H)
    (hL : ∀ j≤H,left (site 0 j)) (hR : ∀ j≤H,right (site W j))
    (hSite : Set.InjOn (fun p : ℕ×ℕ=>site p.1 p.2) (orderedPrimalRectSites W H))
    (hDisj : ∀ x,left x→¬right x)
    (hBad : ¬∃ P∈orderedPhysicalCrossingPaths G left right,∃ s,monochromaticPath labels P s) :
    ∃ C : Finset (Sym2 V), H+1≤C.card ∧
      ∀ e∈C,e∉(orderedMeasuredOpenGraph G labels).edgeSet := by
  apply orderedDual_no_cross_has_distinct_closed_physical_edges
    (orderedMeasuredOpenGraph G labels) left right site W H hH hL hR hSite
  exact fun h => hBad (orderedMeasuredOpen_crossing_gives_signed_path G labels left right hDisj h)

end TFIMCKG
