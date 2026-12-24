module
public import TFIMCKG.OrderedDualRectInterface

/-! A dual contour certifying absence of a horizontal crossing
has at least H+1 genuine closed primal edges. Boundary superfaces
are counted at heights 0 and H+1, with no free jump. -/
@[expose] public section
namespace TFIMCKG

def orderedDualRectHeight {W H : ℕ} : OrderedDualRectVertex W H → ℕ
  | .inl false => 0
  | .inl true => H+1
  | .inr (_,y) => y.val+1

theorem orderedDualRectForward_height_step (W H : ℕ) (f : ℕ→ℕ→Bool)
    {x y : OrderedDualRectVertex W H} (h : orderedDualRectForward W H f x y) :
    orderedDualRectHeight y≤orderedDualRectHeight x+1 ∧
      orderedDualRectHeight x≤orderedDualRectHeight y+1 := by
  rcases x with b|⟨i,j⟩ <;> rcases y with c|⟨i',j'⟩
  · cases b <;> cases c <;> exact h.elim
  · cases b
    · have h0 : j'.val=0 := h.1
      simp [orderedDualRectHeight,h0] <;> omega
    · exact h.elim
  · cases c
    · exact h.elim
    · have h0 : j.val+1=H := h.1
      simp [orderedDualRectHeight,h0] <;> omega
  · rcases h with ⟨_,hj,_⟩|⟨_,hj,_⟩ <;> simp only [orderedDualRectHeight] <;> omega

theorem orderedDualRect_adj_height_step {W H : ℕ} (f : ℕ→ℕ→Bool)
    {x y : OrderedDualRectVertex W H} (h : (orderedDualRectGraph W H f).Adj x y) :
    orderedDualRectHeight y≤orderedDualRectHeight x+1 := by
  rcases h with h|h
  · exact (orderedDualRectForward_height_step W H f h).1
  · exact (orderedDualRectForward_height_step W H f h).2

theorem orderedDualRect_walk_height_le {W H : ℕ} (f : ℕ→ℕ→Bool)
    {x y : OrderedDualRectVertex W H} (p : (orderedDualRectGraph W H f).Walk x y) :
    orderedDualRectHeight y≤orderedDualRectHeight x+p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hstep := orderedDualRect_adj_height_step f h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem orderedDualRect_contour_length (W H : ℕ) (f : ℕ→ℕ→Bool)
    (p : (orderedDualRectGraph W H f).Walk (.inl false) (.inl true)) : H+1≤p.length := by
  simpa [orderedDualRectHeight] using orderedDualRect_walk_height_le f p

end TFIMCKG
