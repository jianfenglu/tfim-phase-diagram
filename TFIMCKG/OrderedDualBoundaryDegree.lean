module
public import TFIMCKG.OrderedDualRectInterface
public import Mathlib.Algebra.BigOperators.Fin

/-! Exact top and bottom degrees in the literal dual cut graph.
The remaining interior step counts the four separate incident
sides of an arbitrary cell. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def orderedDualBoundaryRow (H : ℕ) (b : Bool) : ℕ := if b then H else 0

def orderedDualAdjacentFaceRow (H : ℕ) (hH : 0<H) (b : Bool) : Fin H :=
  if b then ⟨H-1,by omega⟩ else ⟨0,hH⟩

theorem orderedDual_terminal_adj_iff (W H : ℕ) (hH : 0<H) (f : ℕ→ℕ→Bool)
    (b : Bool) (x : Fin W) (y : Fin H) :
    (orderedDualRectGraph W H f).Adj (.inl b) (.inr (x,y)) ↔
      y=orderedDualAdjacentFaceRow H hH b ∧
      f x.val (orderedDualBoundaryRow H b)≠f (x.val+1) (orderedDualBoundaryRow H b) := by
  cases b
  · simp [orderedDualRectGraph,orderedDualRectForward,orderedDualAdjacentFaceRow,orderedDualBoundaryRow,Fin.ext_iff]
  · simp [orderedDualRectGraph,orderedDualRectForward,orderedDualAdjacentFaceRow,orderedDualBoundaryRow,Fin.ext_iff]
    omega

def orderedDualTerminalNeighborEquiv (W H : ℕ) (hH : 0<H) (f : ℕ→ℕ→Bool) (b : Bool) :
    (orderedDualRectGraph W H f).neighborSet (.inl b) ≃
      {x : Fin W // f x.val (orderedDualBoundaryRow H b) ≠
        f (x.val+1) (orderedDualBoundaryRow H b)} where
  toFun := by
    rintro ⟨c|⟨x,y⟩,h⟩
    · change (orderedDualRectGraph W H f).Adj (.inl b) (.inl c) at h
      cases b <;> cases c <;> simp [orderedDualRectGraph,orderedDualRectForward] at h
    · exact ⟨x,((orderedDual_terminal_adj_iff W H hH f b x y).mp h).2⟩
  invFun x := ⟨.inr (x.val,orderedDualAdjacentFaceRow H hH b),
    (orderedDual_terminal_adj_iff W H hH f b x.val _).mpr ⟨rfl,x.property⟩⟩
  left_inv := by
    rintro ⟨c|⟨x,y⟩,h⟩
    · change (orderedDualRectGraph W H f).Adj (.inl b) (.inl c) at h
      cases b <;> cases c <;> simp [orderedDualRectGraph,orderedDualRectForward] at h
    · have he := ((orderedDual_terminal_adj_iff W H hH f b x y).mp h).1
      apply Subtype.ext
      change Sum.inr (x,orderedDualAdjacentFaceRow H hH b)=Sum.inr (x,y)
      rw [he]
  right_inv := by rintro ⟨x,h⟩; rfl

theorem orderedDual_terminal_degree (W H : ℕ) (hH : 0<H) (f : ℕ→ℕ→Bool) (b : Bool) :
    (orderedDualRectGraph W H f).degree (.inl b)=
      ∑ x∈Finset.range W, orderedCutToggle
        (f x (orderedDualBoundaryRow H b)) (f (x+1) (orderedDualBoundaryRow H b)) := by
  let y := orderedDualBoundaryRow H b
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (orderedDualTerminalNeighborEquiv W H hH f b),Fintype.card_subtype,
    Finset.card_eq_sum_ones,Finset.sum_filter,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i.val y=f (i.val+1) y <;> simp [y,orderedCutToggle,h]

end TFIMCKG
