module

public import TFIMCKG.OrderedFiniteContourCost
import TFIMCKG.OrderedFiniteContourPeierls

/-!
# Counting the outputs of a rod modification

Appendix J.7.4, p. 133, L5252–5258. A priority field has one fair
bit at each site, selecting an order or its reverse. Refreshing the
bit at the chosen site costs a factor of two. For each of the two
orientations the output determines the site and retained bridge set.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R Ω C : Type} [Fintype R] [Fintype Ω] [Fintype C]

-- Count sites first. Different witnesses at a single site need not be disjoint.
private theorem rodGlue_inputs (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (m : ℕ) (F : Ω → Prop) (W : R → C → Bool → Ω → Prop)
    (hw : ∀ ω, F ω → m ≤ #{z | ∃ c i, W z c i ω}) :
    m * orderedMeasuredEventMass μ F ≤
      ∑ k : Bool × R × C, orderedMeasuredEventMass μ (W k.2.1 k.2.2 k.1) := by
  rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
  refine le_trans (b := ∑ z, orderedMeasuredEventMass μ (fun ω => ∃ c i, W z c i ω)) ?_ ?_
  · simp only [orderedMeasuredEventMass, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    refine le_trans (b := ∑ _z ∈ univ.filter (fun z => ∃ c i, W z c i ω), μ ω) ?_ ?_
    · rw [sum_const, nsmul_eq_mul]
      split
      next hf => exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hw ω hf)) (hμ ω)
      rw [mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hμ ω)
    rw [sum_filter]
    refine le_of_eq (sum_congr rfl fun z _ => ?_)
    by_cases hz : ∃ c i, W z c i ω <;> simp only [hz, ite_true, ite_false]
  refine sum_le_sum fun z _ => ?_
  simpa only [mem_univ, true_and, Prod.exists, Fintype.sum_prod_type] using
    orderedMeasuredEventMass_finset_union_le μ hμ univ (fun a : C × Bool => W z a.1 a.2)

-- At one fixed orientation and field, at most one site and retained set contribute.
private theorem rodGlue_outputs (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (V : R → C → Bool → Ω → Prop)
    (hv : ∀ ω i z c z' c', V z c i ω → V z' c' i ω → z = z' ∧ c = c') :
    (∑ k : Bool × R × C, orderedMeasuredEventMass μ (V k.2.1 k.2.2 k.1)) ≤
      2 * ∑ ω, μ ω := by
  have h (i : Bool) :
      (∑ a : R × C, orderedMeasuredEventMass μ (V a.1 a.2 i)) ≤ ∑ ω, μ ω := by
    simp only [orderedMeasuredEventMass]
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (hμ ω) (Nat.cast_le_one.mpr (card_le_one_iff.mpr ?_))
    intro a b ha hb
    obtain ⟨hz,hc⟩ := hv ω i a.1 a.2 b.1 b.2 (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact Prod.ext hz hc
  rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
  exact add_le_add (h true) (h false)

variable [DecidableEq R]

-- Swap the spare bit with the selected bit. This preserves counting measure.
private theorem rodGlue_refresh (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (z : R) (V : (R → Bool) → Ω → Prop) :
    (∑ φ, orderedMeasuredEventMass μ (fun ω => ∃ b, V (Function.update φ z b) ω)) ≤
      2 * ∑ φ, orderedMeasuredEventMass μ (V φ) := by
  let swapBit (x : (R → Bool) × Bool) := (Function.update x.1 z x.2, x.1 z)
  have hi : Function.Involutive swapBit := by
    rintro ⟨φ,b⟩
    simp only [swapBit, Function.update_self, Function.update_idem, Function.update_eq_self]
  have he : (∑ x : (R → Bool) × Bool, orderedMeasuredEventMass μ
      (V (Function.update x.1 z x.2))) =
      ∑ x : (R → Bool) × Bool, orderedMeasuredEventMass μ (V x.1) :=
    Equiv.sum_comp (hi.toPerm _) (fun x => orderedMeasuredEventMass μ (V x.1))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  refine le_trans ?_ (he.trans (by simp only [Fintype.sum_bool, ← two_mul, ← mul_sum])).le
  refine sum_le_sum fun φ _ => ?_
  simpa only [mem_univ, true_and] using
    orderedMeasuredEventMass_finset_union_le μ hμ univ (fun b => V (Function.update φ z b))

/-- Final finite counting step of (J.30). The comparison of event masses
is made before charging for the refreshed priority and the orientation.
The measure need not be normalized and the bound includes zero choices. -/
theorem rodGlue_count (μ : Ω → ℝ) (r : ℝ) (m : ℕ) (F : Ω → Prop)
    (W V : R → C → Bool → (R → Bool) → Ω → Prop)
    (hμ : ∀ ω, 0 ≤ μ ω) (hr : 0 ≤ r)
    (hcount : ∀ ω, F ω → ∀ φ, m ≤ #{z | ∃ c i, W z c i φ ω})
    (hcost : ∀ z c i φ, r * orderedMeasuredEventMass μ (W z c i φ) ≤
      orderedMeasuredEventMass μ (fun ω => ∃ b, V z c i (Function.update φ z b) ω))
    (hrecover : ∀ φ ω i z c z' c', V z c i φ ω → V z' c' i φ ω → z = z' ∧ c = c') :
    r * m * orderedMeasuredEventMass μ F ≤ 4 * ∑ ω, μ ω := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (R → Bool) : ℝ))
  calc
    _ = ∑ _φ : R → Bool, r * (m * orderedMeasuredEventMass μ F) := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc r]
    _ ≤ ∑ φ, ∑ k : Bool × R × C, r * orderedMeasuredEventMass μ (W k.2.1 k.2.2 k.1 φ) := by
      refine sum_le_sum fun φ _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (rodGlue_inputs μ hμ m F (fun z c i => W z c i φ)
        (fun ω h => hcount ω h φ)) hr
    _ ≤ ∑ φ, ∑ k : Bool × R × C, 2 * orderedMeasuredEventMass μ (V k.2.1 k.2.2 k.1 φ) := by
      conv_lhs => rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sum (s := univ) (a := (2:ℝ))]
      exact (sum_le_sum fun φ _ => hcost k.2.1 k.2.2 k.1 φ).trans
        (rodGlue_refresh μ hμ k.2.1 (V k.2.1 k.2.2 k.1))
    _ ≤ ∑ _φ : R → Bool, (2:ℝ) * (2 * ∑ ω, μ ω) := by
      refine sum_le_sum fun φ _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (rodGlue_outputs μ hμ (fun z c i => V z c i φ)
        (hrecover φ)) zero_le_two
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end TFIMCKG
