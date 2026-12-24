module

public import TFIMCKG.NewResults.Charge.Peel

/-!
# Exploration up to the first charged component

Appendix I.6.1, p. 115, L4749–4753. We may reveal any component at
an endpoint of a still active bond. Every exposure reduces the number of
active bonds, even when the chosen vertex is isolated in the parity graph.
-/

public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) {J : E → ℝ}

private theorem afterRoot_card_lt (e : E) (he : J e ≠ 0) (P : E → Bool) :
    (Finset.univ.filter fun a => afterRoot s d J (s e) P a ≠ 0).card <
      (Finset.univ.filter fun a => J a ≠ 0).card := by
  apply Finset.card_lt_card
  constructor
  · intro a ha
    have h := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hz => ?_⟩
    exact h (by simp [afterRoot,simonInsideWeight,hz])
  · intro h
    have hx := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))).2
    exact hx (by simp [afterRoot,simonInsideWeight])

variable [Fintype V] (p : E → Bool) (f g : ℕ → ℝ)

private theorem chargeSum_le_of_inactive (hJ : 0 ≤ J) (h : ¬ ∃ e, J e ≠ 0) (h0 : f 0 ≤ g 0) :
    chargeSum s d J p f ≤ chargeSum s d J p g := by
  refine Finset.sum_le_sum fun Q _ => ?_
  by_cases hQ : cycleMass s d J Q = 0
  · simp [hQ]
  have hz (e : E) : Q e = false := by
    cases he : Q e
    · rfl
    · exact (h ⟨e,coupling_ne_zero_of_cycleMass_ne_zero s d J Q hQ he⟩).elim
  have hc : chargedCount s d Q p = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨fun i => i.property ?_⟩
    simp [partCharge,seamCharge,partEdges,hz]
  rw [hc]
  exact mul_le_mul_of_nonneg_right h0 (cycleMass_nonneg s d J hJ Q)

/-- It suffices to check the comparison at zero and after adding one charged
component to an ordinary cycle graph with any reduced couplings. -/
theorem chargeSum_le_of_shift (hJ : 0 ≤ J) (h0 : f 0 ≤ g 0)
    (hstep : ∀ K : E → ℝ, 0 ≤ K → K ≤ J →
      chargeSum s d K p (fun n => f (1 + n)) ≤ chargeSum s d K p (fun n => g (1 + n))) :
    chargeSum s d J p f ≤ chargeSum s d J p g := by
  suffices h : ∀ n : ℕ, ∀ K : E → ℝ, 0 ≤ K → K ≤ J →
      (Finset.univ.filter fun e => K e ≠ 0).card = n →
      chargeSum s d K p f ≤ chargeSum s d K p g from h _ J hJ le_rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K hK hKJ hn
    by_cases h : ∃ e, K e ≠ 0
    swap
    · exact chargeSum_le_of_inactive s d p f g hK h h0
    obtain ⟨e,he⟩ := h
    rw [chargeSum_root s d K (s e) p f,chargeSum_root s d K (s e) p g]
    refine Finset.sum_le_sum fun P _ => ?_
    split
    · refine mul_le_mul_of_nonneg_left ?_ (cycleMass_nonneg s d K hK P)
      have hL := afterRoot_nonneg s d K (s e) P hK
      have hLJ := (afterRoot_le s d K (s e) P hK).trans hKJ
      by_cases hc : seamCharge P p ≠ 0
      · simp only [ite_eq_left hc]
        exact hstep _ hL hLJ
      · simp only [ite_eq_right hc,zero_add]
        exact ih _ ((afterRoot_card_lt s d e he P).trans_eq hn) _ hL hLJ rfl
    · exact le_rfl

end TFIMCKG
