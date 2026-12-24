module

public import TFIMCKG.OrderedGraphTrotter

/-!
# Refreshing one rod

Appendix J.7.3–4, p. 132 L5246 and p. 133 L5254. Keep the exact time
and label of each retained spatial bridge. The operation changes only
the time bonds at the chosen site and its incident spatial bridges.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {R E : Type} {M : ℕ} (s d : E → R) (z : R)
  (C : Set (E × Fin (M+1))) (U : GraphFKEdge R E M → Bool)

/-- Open the entire rod at z, retaining precisely C among incident bridges. -/
def refreshRod : GraphFKEdge R E M → Bool
  | .inl j => if s j.1 = z ∨ d j.1 = z then decide (j ∈ C) else U (.inl j)
  | .inr (a,t) => if a = z then true else U (.inr (a,t))

@[simp] theorem refreshRod_inl (j : E × Fin (M+1)) :
    refreshRod s d z C U (.inl j) =
      if s j.1 = z ∨ d j.1 = z then decide (j ∈ C) else U (.inl j) := rfl

@[simp] theorem refreshRod_inr (a : R) (t : Fin (M+1)) :
    refreshRod s d z C U (.inr (a,t)) = if a = z then true else U (.inr (a,t)) := rfl

/-- Only the exterior data of the input enter the refreshed graph. -/
theorem refreshRod_congr {U V : GraphFKEdge R E M → Bool}
    (hs : ∀ j : E × Fin (M+1), s j.1 ≠ z → d j.1 ≠ z → U (.inl j) = V (.inl j))
    (ht : ∀ a t, a ≠ z → U (.inr (a,t)) = V (.inr (a,t))) :
    refreshRod s d z C U = refreshRod s d z C V := by
  funext e
  rcases e with j | ⟨a,t⟩
  · rw [refreshRod_inl, refreshRod_inl]
    split
    · rfl
    next h => exact hs j (not_or.mp h).1 (not_or.mp h).2
  rw [refreshRod_inr, refreshRod_inr]
  split
  · rfl
  next h => exact ht a t h

end TFIMCKG
