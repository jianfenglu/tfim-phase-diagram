module

public import TFIMCKG.NewResults.Seams.Toggle

/-!
# Interior support and vertex marks at two bond seams

Appendix J.5, p. 129, L5157–5159. Removing both seams leaves the
vertex set intact. The mark at a vertex counts the incident ends on
the second seam modulo two, with both ends counted on a loop.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} {A B : Set E} {Q U W : E → Bool}

/-- The support left after deleting every edge in either seam. -/
def seamInterior (A B : Set E) (U : E → Bool) (e : E) : Bool :=
  if e ∈ A ∪ B then false else U e

@[simp] theorem seamInterior_eq_true {e : E} :
    seamInterior A B U e = true ↔ e ∉ A ∪ B ∧ U e = true := by
  by_cases he : e ∈ A ∪ B <;> simp only [seamInterior, he, ↓reduceIte, Bool.false_eq_true,
    not_true_eq_false, false_and, not_false_eq_true, true_and]

theorem seamInterior_le (A B : Set E) (U : E → Bool) : seamInterior A B U ≤ U := by
  intro e
  unfold seamInterior
  split
  · exact bot_le
  exact le_rfl

theorem seamInterior_mono (A B : Set E) (h : U ≤ W) :
    seamInterior A B U ≤ seamInterior A B W := by
  intro e
  unfold seamInterior
  split
  · exact le_rfl
  exact h e

variable [Fintype E] (s d : E → V)

/-- The parity of the seam occurrences incident to each vertex. -/
def seamMarks (B : Set E) (Q : E → Bool) : V → ZMod 2 :=
  binaryIncidence s d (B.indicator (binaryBit ∘ Q))

theorem SeamMovable.mono {s d : E → V} (h : SeamMovable s d A B Q U) (hu : U ≤ W) :
    SeamMovable s d A B Q W := by
  obtain ⟨T, ht, hU, hA, hB⟩ := h
  exact ⟨T, ht, hU.trans hu, hA, hB⟩

/-- Deleting the two disjoint seams toggles the two sets of marks. -/
theorem binaryIncidence_seamInterior (hab : Disjoint A B) (Q : E → Bool) :
    binaryIncidence s d (binaryBit ∘ seamInterior A B Q) =
      binaryIncidence s d (binaryBit ∘ Q) + seamMarks s d A Q + seamMarks s d B Q := by
  rw [seamMarks, seamMarks, ← map_add, ← map_add]
  refine congrArg _ (funext fun e => ?_)
  by_cases ha : e ∈ A
  · simp [seamInterior, ha, Set.disjoint_left.mp hab ha, ZModModule.add_self]
  by_cases hb : e ∈ B <;> simp [seamInterior, ha, hb, ZModModule.add_self]

/-- Only the marked edges of B must be in the support. The remaining
choice is exactly an assignment on the interior with the given boundary. -/
theorem seamMovable_iff_exists_interior (hab : Disjoint A B) (hu : ∀ e ∈ B, Q e ≤ U e) :
    SeamMovable s d A B Q U ↔ ∃ R : E → Bool, R ≤ seamInterior A B U ∧
      binaryIncidence s d (binaryBit ∘ R) = seamMarks s d B Q := by
  constructor
  · rintro ⟨T, ht, hU, hA, hB⟩
    refine ⟨seamInterior A B T, seamInterior_mono _ _ hU, ?_⟩
    have ha : A.indicator (binaryBit ∘ T) = 0 := by
      funext e
      by_cases he : e ∈ A
      · simp [he, hA e he]
      simp [he]
    have hb : B.indicator (binaryBit ∘ T) = B.indicator (binaryBit ∘ Q) := by
      funext e
      by_cases he : e ∈ B
      · simp [he, hB e he]
      simp [he]
    rw [binaryIncidence_seamInterior s d hab, ht, zero_add, seamMarks, ha, map_zero,
      zero_add, seamMarks, hb]
    rfl
  rintro ⟨R, hR, hr⟩
  have hz (e : E) (he : e ∈ A ∪ B) : R e = false := by
    have h := hR e
    rw [seamInterior, ite_eq_left he] at h
    exact le_bot_iff.mp h
  let T := fun e => if e ∈ B then Q e else R e
  have hT : binaryBit ∘ T = binaryBit ∘ R + B.indicator (binaryBit ∘ Q) := by
    funext e
    by_cases he : e ∈ B
    · simp [T, he, hz e (Or.inr he)]
    simp [T, he]
  refine ⟨T, ?_, ?_, fun e he => ?_, fun e he => ite_eq_left he⟩
  · rw [hT, map_add, hr, seamMarks, ZModModule.add_self]
  · intro e
    by_cases he : e ∈ B
    · exact (ite_eq_left he : T e = Q e).le.trans (hu e he)
    exact (ite_eq_right he : T e = R e).le.trans ((hR.trans (seamInterior_le _ _ _)) e)
  · exact (ite_eq_right (Set.disjoint_left.mp hab he) : T e = R e).trans (hz e (Or.inl he))

end TFIMCKG
