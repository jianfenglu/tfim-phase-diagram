module
public import TFIMCKG.OrderedDualContourDecode
public import TFIMCKG.OrderedDualPhysicalBondEmbedding
public import TFIMCKG.OrderedDualMeasuredBandContour

/-! Static finite support family enumerated by a column and a direction
word. Filtering out repeated/nonfitting bonds is deterministic and
depends on no measured sign or FK configuration. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedDualWordKey {W k : ℕ} (s : Fin W×OrderedDualNonbacktrackWord orderedDualBack k)
    (i : Fin (k+1)) : OrderedPrimalBondKey :=
  let pos := orderedDualRun (s.1.val,-1) (fun n=>if h : n<k+1 then s.2.val ⟨n,h⟩ else 0)
  orderedDualCoordPrimalKey (pos i) (pos (i.val+1))

def orderedDualWordSupports (W H k : ℕ) : Finset (Finset OrderedPrimalBondKey) :=
  (Finset.univ.image (fun s : Fin W×OrderedDualNonbacktrackWord orderedDualBack k =>
      Finset.univ.image (orderedDualWordKey s))).filter
    (fun C=> C.card=k+1 ∧ ∀ z∈C,orderedPrimalLabelFits W H z)

theorem orderedDualWordSupports_card (W H k : ℕ) :
    (orderedDualWordSupports W H k).card≤(4*W)*3^(k+1) := by
  let S := Fin W×OrderedDualNonbacktrackWord orderedDualBack k
  have h : (orderedDualWordSupports W H k).card≤Nat.card S := by
    unfold orderedDualWordSupports
    rw [Nat.card_eq_fintype_card,←Finset.card_univ]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  have hCard := orderedDual_contour_count_of_code orderedDualBack k (id : S→S) Function.injective_id
  calc
    _ ≤ _ := h.trans hCard
    _ = (4*W)*3^k := by rw [Nat.card_eq_fintype_card]; simp; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem orderedDualPath_mem_wordSupports {W H k : ℕ} {f : ℕ→ℕ→Bool}
    (p : (orderedDualRectGraph W H f).Walk (.inl false) (.inl true)) (hp : p.IsPath)
    (hk : p.length=k+1) (hLen : 2≤p.length) :
    ∃ C∈orderedDualWordSupports W H k, C.card=p.length ∧
      ∀ z∈C,orderedPrimalLabelFits W H z∧orderedPrimalLabelIsCut f z := by
  obtain ⟨lo,hi,d,hlo,hhi,hRun⟩ := orderedDualPath_nonbacktracking_code p hp hk hLen
  let s := (lo,d)
  let C := Finset.univ.image (orderedDualWordKey s)
  have hCode (i : Fin (k+1)) :
      orderedDualLabelSpec W H f s(p.getVert i,p.getVert (i.val+1)) (orderedDualWordKey s i) := by
    unfold orderedDualWordKey
    change orderedDualLabelSpec W H f _ (orderedDualCoordPrimalKey
      (orderedDualRun (lo.val,-1) _ i) (orderedDualRun (lo.val,-1) _ (i.val+1)))
    rw [hRun i.val i.isLt.le,hRun (i.val+1) i.isLt]
    exact orderedDualPath_decode p hp hLen lo hi hlo hhi ⟨i.val,by rw [hk]; exact i.isLt⟩
  have hInj : Function.Injective (orderedDualWordKey s) := by
    intro i j h
    have hi := (hCode i).2.2
    have hj := (hCode j).2.2
    rw [h] at hi
    have he : s(p.getVert i,p.getVert (i.val+1))=s(p.getVert j,p.getVert (j.val+1)) :=
      Sym2.map.injective (orderedDualTag_injective W H) (hi.trans hj.symm)
    have hi' : i.val < p.edges.length := by rw [p.length_edges,hk]; exact i.isLt
    have hj' : j.val<p.edges.length := by rw [p.length_edges,hk]; exact j.isLt
    have he' : p.edges[i.val]=p.edges[j.val] := by
      rw [SimpleGraph.Walk.getElem_edges hi',SimpleGraph.Walk.getElem_edges hj',he]
    apply Fin.ext
    exact List.Nodup.getElem_inj_iff hp.isTrail.edges_nodup |>.mp he'
  have hCard : C.card=k+1 := by
    unfold C
    rw [Finset.card_image_of_injective _ hInj]
    simp
  have hFits (z) (hz : z∈C) : orderedPrimalLabelFits W H z ∧ orderedPrimalLabelIsCut f z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hCode i).1,(hCode i).2.1⟩
  refine ⟨C,?_,hCard.trans hk.symm,hFits⟩
  unfold orderedDualWordSupports
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,hCard,
    fun z hz=>(hFits z hz).1⟩

end TFIMCKG
