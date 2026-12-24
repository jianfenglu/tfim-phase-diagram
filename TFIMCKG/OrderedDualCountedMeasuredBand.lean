module
public import TFIMCKG.OrderedDualContourFamily
public import TFIMCKG.OrderedMeasuredBlockClosedContour

/-! Measure-independent contour family for one measured band. Both
the number of candidates and the number of distinct physical bonds
in each candidate are controlled in the identical block chart. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedDualPhysicalSupports {V : Type*} (site : ℕ→ℕ→V) (W H k : ℕ) :
    Finset (Finset (Sym2 V)) :=
  if k=0 then ∅ else (orderedDualWordSupports W H (k-1)).image
    (Finset.image (orderedPrimalPhysicalKeyEdge site))

theorem orderedDualPhysicalSupports_card {V : Type*} (site : ℕ→ℕ→V) (W H k : ℕ) :
    (orderedDualPhysicalSupports site W H k).card≤(4*W)*3^k := by
  by_cases hk : k=0
  · simp [orderedDualPhysicalSupports,hk]
  · rw [orderedDualPhysicalSupports,if_neg hk]
    apply Finset.card_image_le.trans
    simpa only [show k-1+1=k by omega] using orderedDualWordSupports_card W H (k-1)

theorem orderedDualPhysicalSupports_size {V : Type*} (site : ℕ→ℕ→V) (W H k : ℕ)
    (hSite : Set.InjOn (fun p : ℕ×ℕ=> site p.1 p.2) (orderedPrimalRectSites W H))
    (C : Finset (Sym2 V)) (hC : C∈orderedDualPhysicalSupports site W H k) :
    C.card=k := by
  by_cases hk : k=0
  · simp [orderedDualPhysicalSupports,hk] at hC
  · rw [orderedDualPhysicalSupports,if_neg hk] at hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    have hd := (Finset.mem_filter.mp hD).2
    rw [Finset.card_image_of_injOn (fun i hi j hj he =>
      orderedPrimalPhysicalKeyEdge_injOn site W H hSite (hd.2 i hi) (hd.2 j hj) he),hd.1]
    omega

theorem orderedDual_no_cross_counted_contour {V : Type*}
    (G : SimpleGraph V) (left right : V→Prop) (site : ℕ→ℕ→V)
    (W H : ℕ) (hH : 0<H)
    (hL : ∀ j≤H,left (site 0 j)) (hR : ∀ j≤H,right (site W j))
    (hNo : ¬∃ a b,left a∧right b∧G.Reachable a b) :
    ∃ k∈Finset.Ico (H+1) (W*H+2),∃ C∈orderedDualPhysicalSupports site W H k,
      ∀ e∈C,e∉G.edgeSet := by
  let col := fun i j => orderedPrimalReachColor G left (site i j)
  obtain ⟨p,hp,hLen⟩ := orderedDual_measuredBand_extract G left right site W H hH hL hR hNo
  have hEnd := hp.support_nodup.length_le_card
  rw [p.length_support] at hEnd
  simp only [OrderedDualRectVertex,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] at hEnd
  have hM : 2≤p.length := by omega
  have hk : p.length=p.length-1+1 := by omega
  obtain ⟨D,hD,_,hCut⟩ := orderedDualPath_mem_wordSupports p hp hk hM
  let C := D.image (orderedPrimalPhysicalKeyEdge site)
  refine ⟨p.length,Finset.mem_Ico.mpr ⟨hLen,by omega⟩,C,?_,?_⟩
  · rw [orderedDualPhysicalSupports,if_neg (by omega)]
    exact Finset.mem_image.mpr ⟨D,hD,rfl⟩
  · intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    have hc : orderedPrimalLabelIsCut col z := (hCut z hz).2
    rcases z with ⟨i,j⟩|⟨i,j⟩
    · exact orderedPrimalReachColor_cut_is_closed G left hc
    · exact orderedPrimalReachColor_cut_is_closed G left hc

theorem orderedMeasured_no_signed_cross_counted_contour {V : Type*}
    (G : SimpleGraph V) (labels : OrderedBlockLabels V) (left right : V→Prop)
    (site : ℕ→ℕ→V) (W H : ℕ) (hH : 0<H)
    (hL : ∀ j≤H,left (site 0 j)) (hR : ∀ j≤H,right (site W j))
    (hDisj : ∀ x,left x→¬right x)
    (hBad : ¬∃ P∈orderedPhysicalCrossingPaths G left right,∃ s,monochromaticPath labels P s) :
    ∃ k∈Finset.Ico (H+1) (W*H+2),∃ C∈orderedDualPhysicalSupports site W H k,
      ∀ e∈C,e∉(orderedMeasuredOpenGraph G labels).edgeSet :=
  orderedDual_no_cross_counted_contour (orderedMeasuredOpenGraph G labels)
    left right site W H hH hL hR
    (fun h => hBad (orderedMeasuredOpen_crossing_gives_signed_path G labels left right hDisj h))

end TFIMCKG
