module

public import TFIMCKG.NewResults.Seams.Marks
public import TFIMCKG.NewResults.Currents.Parts

/-!
# The physical component test for a seam switch

Appendix J.5, p. 129, L5157–5159. Apply the binary incidence theorem
with one labeled occurrence per available edge. This leaves all physical
vertices in the test, including those isolated by deleting the seams.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V)

/-- The prescribed boundary can be realized inside a given support
exactly when it sums to zero on each unwired support component. -/
theorem exists_binaryIncidence_le_iff (U : E → Bool) (b : V → ZMod 2) :
    (∃ T : E → Bool, T ≤ U ∧ binaryIncidence s d (binaryBit ∘ T) = b) ↔
      ∀ c : OddPart s d U, (∑ v with oddPart s d U v = c, b v) = 0 := by
  let N := fun e => (U e).toNat
  let p := (Sigma.fst : CurrentOccurrence N → E)
  have hs : fkClusterSetoid (s ∘ p) (d ∘ p) (fun _ => true) = fkClusterSetoid s d U := by
    rw [fkClusterSetoid_currentOccurrence]
    congr 1
    funext e
    change decide (0 < (U e).toNat) = U e
    cases U e <;> rfl
  have h := exists_binaryIncidence_eq_iff (s ∘ p) (d ∘ p) b
  rw [hs] at h
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨T, ht, rfl⟩
    refine ⟨(binaryBit ∘ T) ∘ p, ?_⟩
    have hmul : (fun e => (N e : ZMod 2) * (binaryBit ∘ T) e) = binaryBit ∘ T := by
      funext e
      exact (show ∀ a b : Bool, a ≤ b → (b.toNat : ZMod 2) * binaryBit a = binaryBit a
        by decide) _ _ (ht e)
    rw [binaryIncidence, LinearMap.add_apply, binaryFiberSum_currentOccurrence,
      binaryFiberSum_currentOccurrence, hmul]
    rfl
  rintro ⟨x, rfl⟩
  let T := fun e => decide (binaryFiberSum p x e = 1)
  have ht : binaryBit ∘ T = binaryFiberSum p x := by
    funext e
    exact (show ∀ a : ZMod 2, binaryBit (decide (a = 1)) = a by decide) _
  refine ⟨T, ?_, ?_⟩
  · intro e
    cases he : U e
    · have hz : binaryFiberSum p x e = 0 := by
        rw [binaryFiberSum_apply]
        refine Finset.sum_eq_zero fun i hi => False.elim ?_
        have hpos : 0 < (U (p i)).toNat := i.2.pos
        rw [(Finset.mem_filter.mp hi).2, he] at hpos
        exact Nat.lt_irrefl _ hpos
      simp [T, hz]
    exact le_top
  simp only [ht, binaryIncidence, LinearMap.add_apply, binaryFiberSum_comp]

variable {A B : Set E} {Q U : E → Bool}

/-- The mark test needs the support bound only along the moved seam. -/
theorem seamMovable_iff_component_even_of_le_on (hab : Disjoint A B)
    (hu : ∀ e ∈ B, Q e ≤ U e) :
    SeamMovable s d A B Q U ↔ ∀ c : OddPart s d (seamInterior A B U),
      (∑ v with oddPart s d (seamInterior A B U) v = c, seamMarks s d B Q v) = 0 :=
  (seamMovable_iff_exists_interior s d hab hu).trans
    (exists_binaryIncidence_le_iff s d _ _)

/-- Appendix J.5. A cycle carrying the prescribed B seam and avoiding A
exists exactly when every interior component has even B mark parity. -/
theorem seamMovable_iff_component_even (hab : Disjoint A B) (hu : Q ≤ U) :
    SeamMovable s d A B Q U ↔ ∀ c : OddPart s d (seamInterior A B U),
      (∑ v with oddPart s d (seamInterior A B U) v = c, seamMarks s d B Q v) = 0 :=
  seamMovable_iff_component_even_of_le_on s d hab (fun e _ => hu e)

end TFIMCKG
