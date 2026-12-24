module
public import TFIMCKG.OrderedDualInteriorDegree
public import TFIMCKG.OrderedDualRectPathLength

/-! The literal no-crossing event produces a long closed dual
contour once the elementary interior four-side degree chart has
been established. Each dual link is tied to one actual closed
nearest-neighbor bond, including the two boundary rows. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedDual_forward_closed_primal {V : Type*} (G : SimpleGraph V)
    (left : V → Prop) (site : ℕ → ℕ → V) (W H : ℕ)
    {x y : OrderedDualRectVertex W H}
    (h : orderedDualRectForward W H (fun i j => orderedPrimalReachColor G left (site i j)) x y) :
    (∃ i<W, ∃ j≤H, ¬G.Adj (site i j) (site (i+1) j)) ∨
      (∃ i≤W, ∃ j<H, ¬G.Adj (site i j) (site i (j+1))) := by
  rcases x with a|⟨i,j⟩ <;> rcases y with b|⟨u,v⟩
  · cases a <;> cases b <;> exact h.elim
  · cases a
    · exact Or.inl ⟨u.val,u.isLt,0,Nat.zero_le _,orderedPrimalReachColor_cut_is_closed G left h.2⟩
    · exact h.elim
  · cases b
    · exact h.elim
    · exact Or.inl ⟨i.val,i.isLt,H,le_rfl,orderedPrimalReachColor_cut_is_closed G left h.2⟩
  · rcases h with ⟨_,_,hCut⟩|⟨_,_,hCut⟩
    · exact Or.inr ⟨u.val,u.isLt.le,j.val,j.isLt,orderedPrimalReachColor_cut_is_closed G left hCut⟩
    · exact Or.inl ⟨i.val,i.isLt,v.val,v.isLt.le,orderedPrimalReachColor_cut_is_closed G left hCut⟩

theorem orderedDual_measuredBand_no_cross_long_contour {V : Type*}
    (G : SimpleGraph V) (left right : V → Prop) (site : ℕ → ℕ → V)
    (W H : ℕ) (hL : left (site 0 0)) (hR : right (site W 0))
    (hNo : ¬∃ a b,left a∧right b∧G.Reachable a b) :
    let col := fun i j => orderedPrimalReachColor G left (site i j)
    let Dual := orderedDualRectGraph W H col
    OrderedDualRectDegreeChart W H col →
      ∃ p : Dual.Walk (.inl false) (.inl true), p.IsPath ∧ H+1≤p.length := by
  intro col Dual hChart
  have hlo := orderedPrimalReachColor_left G left _ hL
  have hhi := orderedPrimalReachColor_right_closed G left right _ hR hNo
  have hEnds : col 0 0≠col W 0 := by
    change orderedPrimalReachColor G left (site 0 0) ≠ orderedPrimalReachColor G left (site W 0)
    simp [hlo,hhi]
  obtain ⟨p,hp⟩ := orderedDual_rect_path_of_degree_chart W H col hChart hEnds
  exact ⟨p,hp,orderedDualRect_contour_length W H col p⟩

theorem orderedDual_measuredBand_extract {V : Type*}
    (G : SimpleGraph V) (left right : V → Prop) (site : ℕ → ℕ → V)
    (W H : ℕ) (hH : 0<H) (hL : ∀ j≤H,left (site 0 j)) (hR : ∀ j≤H,right (site W j))
    (hNo : ¬∃ a b,left a∧right b∧G.Reachable a b) :
    let col := fun i j => orderedPrimalReachColor G left (site i j)
    let Dual := orderedDualRectGraph W H col
    ∃ p : Dual.Walk (.inl false) (.inl true), p.IsPath ∧ H+1≤p.length := by
  exact orderedDual_measuredBand_no_cross_long_contour G left right site W H
    (hL 0 (Nat.zero_le _)) (hR 0 (Nat.zero_le _)) hNo
    (orderedDual_interior_degree_chart W H hH _
      (fun j hj => orderedPrimalReachColor_left G left _ (hL j hj))
      (fun j hj => orderedPrimalReachColor_right_closed G left right _ (hR j hj) hNo))

end TFIMCKG
