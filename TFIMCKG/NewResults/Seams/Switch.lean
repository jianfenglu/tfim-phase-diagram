module

public import TFIMCKG.NewResults.Seams.IntegerPair
public import TFIMCKG.NewResults.Seams.Ratio
public import TFIMCKG.NewResults.Seams.Components

/-!
# Switching in the literal pair of integer currents

Appendix J.5, L5157–5159. The two currents have different coupling
functions and are normalized separately. Restoring arbitrary dummy
support bits on the deleted seams leaves the event unchanged. Only the
first parity on B and the actual pooled interior support enter the test.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ) (A B : Set E)

theorem SeamMovable.fill {Q U : E → Bool} (h : Q ≤ U) :
    SeamMovable s d A B Q (fun e => decide (e ∈ A ∪ B) || U e) ↔
    SeamMovable s d A B Q U := by
  refine SeamMovable.congr s d (fun _ _ => rfl) (fun e he => by
    rw [decide_eq_false he, Bool.false_or]) ?_ h
  exact fun e => (h e).trans (by cases U e <;> simp)

omit [Fintype E] in
theorem integerParity_le_pairSupport (N R : E → ℕ) :
    integerParity N ≤ integerSupport (N+R) := by
  rw [integerSupport_add]
  exact (integerParity_le_integerSupport N).trans le_sup_left

variable [Fintype V] [DecidableEq V]

theorem neutralCurrent_pair_seam_switch (hab : Disjoint A B) :
    let J' := fun e => if e ∈ A ∪ B then 0 else J e
    (∑' N : (E → ℕ) × (E → ℕ),
      neutralCurrentMass s d J N.1 * neutralCurrentMass s d J' N.2 *
        (if SeamMovable s d A B (integerParity N.1) (integerSupport (N.1+N.2)) then 1 else 0)) /
      (neutralCurrentZ s d J * neutralCurrentZ s d J') =
    Real.exp (-bondSeamInteraction s d J A B) := by
  intro J'
  have h := (hasSum_neutralCurrentMass_pair_deleted s d J (A ∪ B)
    (fun P _ U => if SeamMovable s d A B P U then 1 else 0)).tsum_eq
  have hu (P R ω : E → Bool) : P ≤ P ⊔ R ⊔ ω := le_trans le_sup_left le_sup_left
  simp only [SeamMovable.fill s d A B (integerParity_le_pairSupport _ _),
    SeamMovable.fill s d A B (hu _ _ _)] at h
  unfold J'
  rw [h,neutralCurrentZ_eq_sum_cycleMass,neutralCurrentZ_eq_sum_cycleMass,
    mul_mul_mul_comm (∏ e, Real.cosh (J e)) (∑ P, cycleMass s d J P),
    mul_div_mul_left _ _ (mul_ne_zero (prod_pos fun _ _ => Real.cosh_pos _).ne'
      (prod_pos fun _ _ => Real.cosh_pos _).ne')]
  exact cycleMass_switch_probability s d J A B hab

/-- The event of (J.27) uses components after deleting both bond sets. -/
def seamComponentsEven (N R : E → ℕ) : Prop :=
  let U := seamInterior A B (integerSupport (N+R))
  ∀ c : OddPart s d U,
    (∑ v with oddPart s d U v = c, seamMarks s d B (integerParity N) v) = 0

/-- Equation (J.27) for any finite graph, including loops and parallel edges. -/
theorem neutralCurrent_pair_component_even (hab : Disjoint A B) :
    let J' := fun e => if e ∈ A ∪ B then 0 else J e
    (∑' N : (E → ℕ) × (E → ℕ),
      neutralCurrentMass s d J N.1 * neutralCurrentMass s d J' N.2 *
        (if seamComponentsEven s d A B N.1 N.2 then 1 else 0)) /
      (neutralCurrentZ s d J * neutralCurrentZ s d J') =
    Real.exp (-bondSeamInteraction s d J A B) := by
  intro J'
  refine Eq.trans ?_ (neutralCurrent_pair_seam_switch s d J A B hab)
  refine congrArg (· / _) (tsum_congr fun N => congrArg _ ?_)
  exact if_congr (seamMovable_iff_component_even s d hab
    (integerParity_le_pairSupport N.1 N.2)).symm rfl rfl

end TFIMCKG
