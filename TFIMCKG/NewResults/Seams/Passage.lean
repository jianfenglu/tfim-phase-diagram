module

public import TFIMCKG.NewResults.Seams.Components

/-!
# Failure of a seam switch forces a single-current passage

Appendix J.8.2, p. 135, L5305. If the switch fails on the pooled
support, it already fails on the first parity graph. On that graph,
each interior component has the same mark parity at the two seams.
An odd component therefore touches occupied edges of both seams.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} (s d : E → V)

/-- An internal passage joins ends of two occupied seam edges. The
ends may coincide. All edges of the connecting path belong to the
same parity graph and avoid both seams. -/
def SeamPassage (A B : Set E) (P : E → Bool) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, P a = true ∧ P b = true ∧ ∃ x y,
    (s a = x ∨ d a = x) ∧ (s b = y ∨ d b = y) ∧
    fkIntrinsicConnected s d (seamInterior A B P) x y

variable [Fintype E] {A B : Set E} {P U : E → Bool}

/-- Every marked vertex is incident to an occupied edge of the seam. -/
theorem exists_edge_of_seamMarks_ne_zero {x : V} (h : seamMarks s d B P x ≠ 0) :
    ∃ e ∈ B, P e = true ∧ (s e = x ∨ d e = x) := by
  by_contra hn
  have he (e : E) (hx : s e = x ∨ d e = x) : B.indicator (binaryBit ∘ P) e = 0 := by
    by_cases hb : e ∈ B
    · have hp : P e ≠ true := fun hp => hn ⟨e, hb, hp, hx⟩
      simp [hb, Bool.eq_false_iff.mpr hp]
    simp [hb]
  apply h
  rw [seamMarks, binaryIncidence_apply]
  rw [Finset.sum_eq_zero (fun e h => he e (Or.inl (Finset.mem_filter.mp h).2)), zero_add]
  exact Finset.sum_eq_zero fun e h => he e (Or.inr (Finset.mem_filter.mp h).2)

variable [Fintype V]

/-- For an even graph the two seam parities agree separately in each
component of its own interior. -/
theorem sum_seamMarks_eq (hab : Disjoint A B)
    (hP : binaryIncidence s d (binaryBit ∘ P) = 0) (c : OddPart s d (seamInterior A B P)) :
    (∑ v with oddPart s d (seamInterior A B P) v = c, seamMarks s d A P v) =
      ∑ v with oddPart s d (seamInterior A B P) v = c, seamMarks s d B P v := by
  have h := (exists_binaryIncidence_le_iff s d (seamInterior A B P)
    (binaryIncidence s d (binaryBit ∘ seamInterior A B P))).mp ⟨_, le_rfl, rfl⟩ c
  rw [binaryIncidence_seamInterior s d hab, hP, zero_add] at h
  rw [← sub_eq_zero, ZModModule.sub_eq_add]
  simpa only [Pi.add_apply, Finset.sum_add_distrib] using h

/-- The path is in the first parity graph even if the failed switch
was tested on a larger pooled support. -/
theorem seamPassage_of_not_seamMovable (hab : Disjoint A B)
    (hP : binaryIncidence s d (binaryBit ∘ P) = 0) (hu : P ≤ U)
    (h : ¬ SeamMovable s d A B P U) : SeamPassage s d A B P := by
  have hs : ¬ SeamMovable s d A B P P := fun hm => h (hm.mono hu)
  rw [seamMovable_iff_component_even s d hab le_rfl] at hs
  obtain ⟨c, hb⟩ := not_forall.mp hs
  have ha := (sum_seamMarks_eq s d hab hP c).trans_ne hb
  obtain ⟨x, hx, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨y, hy, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain ⟨a, ha, hpa, hax⟩ := exists_edge_of_seamMarks_ne_zero s d hm
  obtain ⟨b, hb, hpb, hby⟩ := exists_edge_of_seamMarks_ne_zero s d hn
  exact ⟨a, ha, b, hb, hpa, hpb, x, y, hax, hby,
    Quotient.exact ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)⟩

/-- Absence of internal passages suffices for a switch on any larger support. -/
theorem seamMovable_of_not_seamPassage (hab : Disjoint A B)
    (hP : binaryIncidence s d (binaryBit ∘ P) = 0) (hu : P ≤ U)
    (h : ¬ SeamPassage s d A B P) : SeamMovable s d A B P U :=
  by_contra fun hn => h (seamPassage_of_not_seamMovable s d hab hP hu hn)

end TFIMCKG
