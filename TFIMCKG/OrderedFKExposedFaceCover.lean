module
public import TFIMCKG.OrderedFKExposedFaceSparse

/-! Exact decreasing-event argument for locating an interval with
an arm. A cover of the source line, not independent subrectangles,
drives the extraction. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E I : Type*} [Fintype V] [Fintype E]

private theorem orderedFKAllEvent_strict_lower (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (D : Finset I) (A : I → (E → Bool) → Prop)
    (hA : ∀ i ∈ D, ∀ ⦃w v⦄, w ≤ v → A i v → A i w)
    (p : ℝ) (hp : 0 < p) (hn : D.Nonempty)
    (hLower : ∀ i ∈ D, p * fkFreePartition s d J < orderedFKEventMass s d J (A i)) :
    p^D.card * fkFreePartition s d J < orderedFKEventMass s d J (fun w => ∀ i ∈ D, A i w) := by
  classical
  let Z := fkFreePartition s d J
  have hZ : 0 < Z := fkFreePartition_pos s d J hJ
  induction D using Finset.induction_on with
  | empty => simp at hn
  | insert i D hi ih =>
    have hii : i ∈ insert i D := Finset.mem_insert_self _ _
    have hOne := hLower i hii
    by_cases hD : D.Nonempty
    · have hTail := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)) hD
        (fun j hj => hLower j (Finset.mem_insert_of_mem hj))
      have hTail' :
          ∀ ⦃w v⦄, w ≤ v → (∀ j ∈ D, A j v) → ∀ j ∈ D, A j w := by
        intro w v hwv hv j hj
        exact hA j (Finset.mem_insert_of_mem hj) hwv (hv j hj)
      have hJoin := orderedFKEventMass_decreasing_assoc s d J hJ (A i)
        (fun w => ∀ j ∈ D, A j w) (hA i hii) hTail'
      have hEq := orderedFKEventMass_congr s d J (fun w => A i w ∧ ∀ j ∈ D, A j w)
        (fun w => ∀ j ∈ insert i D, A j w) (fun _ => by simp)
      rw [hEq] at hJoin
      rw [Finset.card_insert_of_notMem hi,pow_succ]
      apply lt_of_mul_lt_mul_left _ (le_of_lt hZ)
      calc
        Z * (p^D.card * p * Z) = (p*Z)*(p^D.card*Z) := by ring
        _ < orderedFKEventMass s d J (A i) *
              orderedFKEventMass s d J (fun w => ∀ j ∈ D, A j w) :=
            (mul_lt_mul_of_pos_right hOne (mul_pos (pow_pos hp _) hZ)).trans_le
              (mul_le_mul_of_nonneg_left hTail.le (le_of_lt ((mul_pos hp hZ).trans hOne)))
        _ ≤ _ := hJoin
    · obtain rfl : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      simpa using hOne

/-- If the global failure probability is at most p^k and its event is
the intersection of k decreasing local failure events, at least one
of the local failure probabilities is at most p. -/
theorem orderedFKExposedCover_some_lowFailure (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (D : Finset I) (hn : D.Nonempty)
    (A : I → (E → Bool) → Prop) (hA : ∀ i ∈ D, ∀ ⦃w v⦄, w ≤ v → A i v → A i w)
    (p : ℝ) (hp : 0 < p)
    (hUpper : orderedFKEventMass s d J (fun w => ∀ i ∈ D, A i w) ≤
      p^D.card * fkFreePartition s d J) :
    ∃ i ∈ D, orderedFKEventMass s d J (A i) ≤ p * fkFreePartition s d J := by
  by_contra hh
  push Not at hh
  exact (not_lt_of_ge hUpper) (orderedFKAllEvent_strict_lower s d J hJ D A hA p hp hn hh)

end TFIMCKG
