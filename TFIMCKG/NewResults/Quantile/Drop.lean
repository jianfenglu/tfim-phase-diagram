module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-!
# First drop in the number of high-load shifts

Appendix J.2.5, p. 121, L4938. Working with cardinalities keeps the
factor of one hundred and the lower bound on the source fraction exact.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {Z : Type} [Fintype Z]

/-- Shifts with at least `t` vertices of low cross degree. -/
def highLoadShifts (L : Z → ℕ) (t : ℝ) : Finset Z :=
  Finset.univ.filter fun z => t ≤ (L z : ℝ)

@[simp] theorem mem_highLoadShifts {L : Z → ℕ} {t : ℝ} {z : Z} :
    z ∈ highLoadShifts L t ↔ t ≤ (L z : ℝ) := by
  simp only [highLoadShifts, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At least a `1/20000` fraction of shifts reach the first threshold
where the count drops by a factor of at least one hundred. -/
theorem first_highLoad_drop [Nonempty Z] (L : Z → ℕ) {m : ℕ} {s : ℕ → ℝ}
    (hL : ∀ z, L z ≤ 4 * m) (hs : (4 : ℝ) * m < s 3)
    (h₀ : Fintype.card Z ≤ 2 * (highLoadShifts L (s 0)).card) :
    ∃ i : ℕ, i < 3 ∧
      (∀ j, j < i → (highLoadShifts L (s j)).card < 100 * (highLoadShifts L (s (j+1))).card) ∧
      100 * (highLoadShifts L (s (i+1))).card ≤ (highLoadShifts L (s i)).card ∧
      Fintype.card Z ≤ 20000 * (highLoadShifts L (s i)).card ∧ s i ≤ (4 : ℝ) * m := by
  let p (i : ℕ) := (highLoadShifts L (s i)).card
  have hbound (z : Z) : (L z : ℝ) ≤ 4 * m := by exact_mod_cast hL z
  have h₃ : p 3 = 0 := Finset.card_filter_eq_zero_iff.mpr fun z _ =>
    not_le.mpr ((hbound z).trans_lt hs)
  have hlast : 100 * p (2+1) ≤ p 2 := by rw [h₃, Nat.mul_zero]; exact Nat.zero_le _
  have hex : ∃ i, 100 * p (i+1) ≤ p i := ⟨2, hlast⟩
  let i := Nat.find hex
  have hi : i ≤ 2 := Nat.find_min' hex hlast
  have hprev (j : ℕ) (hj : j < i) : p j < 100 * p (j+1) :=
    lt_of_not_ge (Nat.find_min hex hj)
  have hcount : Fintype.card Z ≤ 20000 * p i := by
    change Fintype.card Z ≤ 2 * p 0 at h₀
    have h₁ : 0 < i → p 0 < 100 * p 1 := hprev 0
    have h₂ : 1 < i → p 1 < 100 * p 2 := hprev 1
    obtain e | e | e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals rw [e]; omega
  refine ⟨i, Nat.lt_succ_of_le hi, hprev, Nat.find_spec hex, hcount, ?_⟩
  have hpos : 0 < p i := by
    have := Fintype.card_pos (α := Z)
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  exact (mem_highLoadShifts.mp hz).trans (hbound z)

end TFIMCKG
