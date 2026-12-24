module
public import TFIMCKG.OrderedDualContourLatticeWord

/-! Concrete coordinate word for the measured cut graph, independent of
the colors once the contact column and directions have been recorded. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedDualPath_internal_face {W H : ℕ} {f : ℕ→ℕ→Bool}
    (p : (orderedDualRectGraph W H f).Walk (.inl false) (.inl true)) (hp : p.IsPath)
    (i : ℕ) (hi : 0 < i) (hj : i < p.length) :
    ∃ x : Fin W,∃ y : Fin H,p.getVert i=.inr (x,y) := by
  cases h : p.getVert i with
  | inl b =>
    cases b
    · have hh := h.trans p.getVert_zero.symm
      have hIdx := hp.getVert_injOn (by simpa using hj.le) (by simp) hh
      omega
    · have hh := h.trans p.getVert_length.symm
      have hIdx := hp.getVert_injOn (by simpa using hj.le) (by simp) hh
      omega
  | inr hv =>
    exact ⟨hv.1,hv.2,rfl⟩

theorem orderedDualPath_lattice_steps {W H : ℕ} {f : ℕ→ℕ→Bool}
    (p : (orderedDualRectGraph W H f).Walk (.inl false) (.inl true)) (hp : p.IsPath)
    (hLen : 2≤p.length) :
    ∃ lo hi : Fin W,(∃ y : Fin H,p.getVert 1=.inr (lo,y)) ∧
      (∃ y : Fin H,p.getVert (p.length-1)=.inr (hi,y)) ∧
      ∀ i : Fin p.length,∃ d,
      orderedDualStep (orderedDualGhostCoord lo.val hi.val (p.getVert i)) d =
        orderedDualGhostCoord lo.val hi.val (p.getVert (i.val+1)) := by
  obtain ⟨lo,y,hlo⟩ := orderedDualPath_internal_face p hp 1 (by omega) (by omega)
  obtain ⟨hi,v,hhi⟩ := orderedDualPath_internal_face p hp (p.length-1) (by omega) (by omega)
  refine ⟨lo,hi,⟨y,hlo⟩,⟨v,hhi⟩,?_⟩
  intro i
  have hStep := p.adj_getVert_succ (i := i.val) i.isLt
  by_cases h0 : i.val=0
  · rw [h0,p.getVert_zero,Nat.zero_add,hlo] at hStep ⊢
    have hy : y.val=0 := by
      rcases hStep with hf|hf
      · exact hf.1
      · exact hf.elim
    exact ⟨2,by simp [orderedDualStep,orderedDualDelta,orderedDualGhostCoord,hy]⟩
  · by_cases hLast : i.val+1=p.length
    · have he : i.val=p.length-1 := by omega
      rw [show p.getVert i.val=.inr (hi,v) by rw [he,hhi],hLast,p.getVert_length] at hStep ⊢
      have hv : v.val+1=H := by
        rcases hStep with hf|hf
        · exact hf.1
        · exact hf.elim
      refine ⟨2,Prod.ext ?_ ?_⟩ <;>
        simp [orderedDualStep,orderedDualDelta,orderedDualGhostCoord] <;> omega
    · obtain ⟨x,y,hA⟩ := orderedDualPath_internal_face p hp i.val (by omega) i.isLt
      obtain ⟨u,v,hB⟩ := orderedDualPath_internal_face p hp (i.val+1) (by omega) (by omega)
      rw [hA,hB] at hStep ⊢
      exact orderedDualInterior_step lo.val hi.val hStep

theorem orderedDualPath_nonbacktracking_code {W H k : ℕ} {f : ℕ→ℕ→Bool}
    (p : (orderedDualRectGraph W H f).Walk (.inl false) (.inl true)) (hp : p.IsPath)
    (hk : p.length=k+1) (hLen : 2≤p.length) :
    ∃ lo hi : Fin W,∃ d : OrderedDualNonbacktrackWord orderedDualBack k,
      (∃ y : Fin H,p.getVert 1=.inr (lo,y)) ∧
      (∃ y : Fin H,p.getVert (p.length-1)=.inr (hi,y)) ∧
      ∀ n≤k+1,
        orderedDualRun (lo.val,-1)
          (fun n=>if h : n<k+1 then d.val ⟨n,h⟩ else 0) n =
          orderedDualGhostCoord lo.val hi.val (p.getVert n) := by
  obtain ⟨lo,hi,hlo,hhi,hStep⟩ := orderedDualPath_lattice_steps p hp hLen
  have h : ∀ i : Fin (k+1),∃ d,
      orderedDualStep (orderedDualGhostCoord lo.val hi.val (p.getVert i)) d =
        orderedDualGhostCoord lo.val hi.val (p.getVert (i.val+1)) := by
    intro i
    exact hStep ⟨i.val,by simpa [hk] using i.isLt⟩
  choose d hd using h
  have hNB := orderedDualWord_nonbacktracking (orderedDualRectGraph W H f) p hp
    (orderedDualGhostCoord lo.val hi.val) (orderedDualGhostCoord_injective lo.val hi.val) k hk d hd
  refine ⟨lo,hi,⟨d,hNB⟩,hlo,hhi,?_⟩
  have run := orderedDualRun_recovers (fun n => orderedDualGhostCoord lo.val hi.val (p.getVert n)) d hd
  simpa only [p.getVert_zero,orderedDualGhostCoord] using run

/-- In dual coordinates, vertical travel crosses a horizontal primal
bond, at the intervening row; horizontal travel crosses a vertical
bond, at the intervening column. The lo/hi faces have heights -1/H. -/
def orderedDualCoordPrimalKey (a b : ℤ×ℤ) : OrderedPrimalBondKey :=
  if a.1=b.1 then .inl (a.1.toNat,(max a.2 b.2).toNat)
  else .inr ((max a.1 b.1).toNat,a.2.toNat)

end TFIMCKG
