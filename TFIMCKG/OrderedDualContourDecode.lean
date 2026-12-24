module
public import TFIMCKG.OrderedDualContourPathCode

/-! The decoder spends the actual crossed primal bond; it never counts
extra edges from the reachability cut. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedDualCoordPrimalKey_swap {a b : ℤ×ℤ} (h : a.1≠b.1 → a.2=b.2) :
    orderedDualCoordPrimalKey a b=orderedDualCoordPrimalKey b a := by
  by_cases hx : a.1=b.1
  · unfold orderedDualCoordPrimalKey
    rw [if_pos hx,if_pos hx.symm,hx,max_comm]
  · unfold orderedDualCoordPrimalKey
    rw [if_neg hx,if_neg (Ne.symm hx),h hx,max_comm]

theorem orderedDualInteriorKey_forward {W H : ℕ} {f : ℕ→ℕ→Bool}
    {x u : Fin W} {y v : Fin H} (lo hi : ℤ)
    (h : orderedDualRectForward W H f (.inr (x,y)) (.inr (u,v))) :
    let a := orderedDualGhostCoord lo hi (.inr (x,y))
    let b := orderedDualGhostCoord lo hi (.inr (u,v))
    let k := orderedDualCoordPrimalKey a b
    (a.1≠b.1 → a.2=b.2) ∧ orderedDualLabelSpec W H f s(.inr (x,y),.inr (u,v)) k := by
  rcases h with ⟨hx,hy,hCut⟩|⟨hx,hy,hCut⟩
  · have hne : (x.val:ℤ)≠u.val := by omega
    have hmax : max (x.val:ℤ) u.val=u.val := max_eq_right (by omega)
    have hsub : u.val-1=x.val := by omega
    simp only [orderedDualGhostCoord,orderedDualCoordPrimalKey,hne,ite_false,hmax,Int.toNat_natCast]
    refine ⟨fun _=>by exact_mod_cast hy.symm,⟨u.isLt.le,y.isLt⟩,hCut,?_⟩
    simpa [orderedDualDecodeBondLabels,orderedDualTag,hsub,hy]
  · have he : u=x := Fin.ext hx
    subst u
    have hmax : max (y.val:ℤ) v.val=v.val := max_eq_right (by omega)
    have hsub : v.val-1=y.val := by omega
    have hv₀ : v.val≠0 := by omega
    simp only [orderedDualGhostCoord,orderedDualCoordPrimalKey,if_pos rfl,hmax,Int.toNat_natCast]
    refine ⟨fun hn=> (hn rfl).elim,⟨x.isLt,v.isLt.le⟩,hCut,?_⟩
    simpa [orderedDualDecodeBondLabels,orderedDualTag,hsub,hv₀,v.isLt.ne]

theorem orderedDualInteriorKey_adj {W H : ℕ} {f : ℕ→ℕ→Bool}
    {x u : Fin W} {y v : Fin H} (lo hi : ℤ)
    (h : (orderedDualRectGraph W H f).Adj (.inr (x,y)) (.inr (u,v))) :
    orderedDualLabelSpec W H f s(.inr (x,y),.inr (u,v))
      (orderedDualCoordPrimalKey (orderedDualGhostCoord lo hi (.inr (x,y)))
        (orderedDualGhostCoord lo hi (.inr (u,v)))) := by
  rcases h with h|h
  · exact (orderedDualInteriorKey_forward lo hi h).2
  · have hr := orderedDualInteriorKey_forward lo hi h
    rw [←orderedDualCoordPrimalKey_swap hr.1,Sym2.eq_swap]
    exact hr.2

theorem orderedDualPath_decode {W H : ℕ} {f : ℕ→ℕ→Bool}
    (p : (orderedDualRectGraph W H f).Walk (.inl false) (.inl true)) (hp : p.IsPath)
    (hLen : 2≤p.length) (lo hi : Fin W)
    (hlo : ∃ y : Fin H,p.getVert 1=.inr (lo,y))
    (hhi : ∃ y : Fin H,p.getVert (p.length-1)=.inr (hi,y))
    (i : Fin p.length) :
    orderedDualLabelSpec W H f s(p.getVert i,p.getVert (i.val+1))
      (orderedDualCoordPrimalKey (orderedDualGhostCoord lo.val hi.val (p.getVert i))
        (orderedDualGhostCoord lo.val hi.val (p.getVert (i.val+1)))) := by
  have hStep := p.adj_getVert_succ (i := i.val) i.isLt
  by_cases h0 : i.val=0
  · obtain ⟨y,hy⟩ := hlo
    rw [h0,p.getVert_zero,Nat.zero_add,hy] at hStep ⊢
    have hb : y.val=0 ∧ f lo.val 0≠f (lo.val+1) 0 := by
      rcases hStep with h|h
      · exact h
      · exact h.elim
    have hH : H≠0 := by have := y.isLt; omega
    have hm : max (-1:ℤ) y.val=0 := by omega
    simp only [orderedDualGhostCoord,orderedDualCoordPrimalKey,if_pos rfl,hm,Int.toNat_zero,Int.toNat_natCast]
    refine ⟨⟨lo.isLt,Nat.zero_le _⟩,hb.2,?_⟩
    simp [orderedDualDecodeBondLabels,orderedDualTag,Ne.symm hH,hb.1]
  · by_cases hLast : i.val+1=p.length
    · obtain ⟨y,hy⟩ := hhi
      have he : i.val=p.length-1 := by omega
      rw [show p.getVert i.val=.inr (hi,y) by rw [he,hy],hLast,p.getVert_length] at hStep ⊢
      have ht : y.val+1=H ∧ f hi.val H≠f (hi.val+1) H := by
        rcases hStep with h|h
        · exact h
        · exact h.elim
      have hH : H≠0 := by omega
      have hm : max (y.val:ℤ) H=H := max_eq_right (by have := y.isLt; omega)
      have hPred : H-1=y.val := by omega
      simp only [orderedDualGhostCoord,orderedDualCoordPrimalKey,if_pos rfl,hm,Int.toNat_natCast]
      refine ⟨⟨hi.isLt,le_rfl⟩,ht.2,?_⟩
      simp [orderedDualDecodeBondLabels,orderedDualTag,hH,hPred]
    · obtain ⟨x,y,hA⟩ := orderedDualPath_internal_face p hp i.val (by omega) i.isLt
      obtain ⟨u,v,hB⟩ := orderedDualPath_internal_face p hp (i.val+1) (by omega) (by omega)
      rw [hA,hB] at hStep ⊢
      exact orderedDualInteriorKey_adj lo.val hi.val hStep

end TFIMCKG
