module
public import TFIMCKG.DisorderedTerminalVariation
/-! First small material generation in the manuscript stopping window.
If the terminal material set is still large, there was no small material
set in that window. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def disorderedStoppingGeneration (n : ℕ) (ε : ℝ) (material : ℕ→ℕ) : ℕ :=
  Nat.find (show ∃ j, (n+1)/2≤j ∧ j≤n ∧
    ((material j:ℝ)≤ε*(n:ℝ) ∨ j=n) from ⟨n,by omega,le_rfl,Or.inr rfl⟩)

theorem disorderedStoppingGeneration_mem (n : ℕ) (ε : ℝ) (material : ℕ→ℕ) :
    (n+1)/2 ≤ disorderedStoppingGeneration n ε material ∧ disorderedStoppingGeneration n ε material≤n ∧
    ((material (disorderedStoppingGeneration n ε material):ℝ)≤ε*(n:ℝ) ∨
      disorderedStoppingGeneration n ε material=n) := by
  unfold disorderedStoppingGeneration
  exact Nat.find_spec (show ∃ j, (n+1)/2≤j ∧ j≤n ∧
    ((material j:ℝ)≤ε*(n:ℝ) ∨ j=n) from ⟨n,by omega,le_rfl,Or.inr rfl⟩)

theorem disorderedStoppingGeneration_noSmall (n : ℕ) (ε : ℝ) (material : ℕ→ℕ)
    (hFinal : ε*(n:ℝ)<(material (disorderedStoppingGeneration n ε material):ℝ)) :
    ∀ j,(n+1)/2≤j → j≤n → ε*(n:ℝ)<(material j:ℝ) := by
  have hn : disorderedStoppingGeneration n ε material=n :=
    (disorderedStoppingGeneration_mem n ε material).2.2.resolve_left (not_le_of_gt hFinal)
  intro j hj hJ
  rcases hJ.eq_or_lt with heq|hlt
  · simpa [heq,hn] using hFinal
  · by_contra! hS
    have h := Nat.find_min' (H:= (show ∃ j, (n+1)/2≤j ∧ j≤n ∧
        ((material j:ℝ)≤ε*(n:ℝ) ∨ j=n) from ⟨n,by omega,le_rfl,Or.inr rfl⟩))
      (m:=j) ⟨hj,hlt.le,Or.inl hS⟩
    change disorderedStoppingGeneration n ε material≤j at h
    omega
end TFIMCKG
