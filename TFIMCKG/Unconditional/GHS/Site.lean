module

public import TFIMCKG.SpinBasis
import Mathlib.Tactic.Ring

/-!
# Four replicas at a single Ising site

The rows of a signed Hadamard transform are chosen so that their product
is pointwise nonnegative. Spin permutations force every nonzero monomial
sum to have equal parities in the four rows.
-/

@[expose] public noncomputable section
namespace TFIMCKG.GHS

/-- The spins of two pairs of replicas at one site. -/
abbrev Quad := (Bool × Bool) × (Bool × Bool)

def A (p : Quad) : ℝ :=
  (spin p.1.1 + spin p.1.2) + (spin p.2.1 + spin p.2.2)

def B (p : Quad) : ℝ :=
  (spin p.1.1 + spin p.1.2) - (spin p.2.1 + spin p.2.2)

def C (p : Quad) : ℝ :=
  (spin p.1.1 - spin p.1.2) + (spin p.2.1 - spin p.2.2)

def D (p : Quad) : ℝ :=
  (spin p.2.1 - spin p.2.2) - (spin p.1.1 - spin p.1.2)

private theorem product_nonneg (p : Quad) : 0 ≤ A p * B p * C p * D p := by
  rcases p with ⟨⟨s,t⟩,⟨u,v⟩⟩
  cases s <;> cases t <;> cases u <;> cases v <;> norm_num [A, B, C, D, spin]

private theorem parity {a b : ℕ} {f : Quad → ℝ} (hne : ∑ p, f p ≠ 0)
    (e : Quad → Quad) (he : Function.Involutive e)
    (hf : ∀ p, f (e p) = (-1 : ℝ) ^ (a+b) * f p) : Even a ↔ Even b := by
  have hs : (-1 : ℝ) ^ (a+b) * (∑ p, f p) = 1 * (∑ p, f p) := by
    rw [Finset.mul_sum, one_mul]
    exact (Finset.sum_congr rfl (fun p _ => (hf p).symm)).trans
      (Equiv.sum_comp (Function.Involutive.toPerm e he) f)
  exact Nat.even_add.mp ((neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp
    (mul_right_cancel₀ hne hs))

private theorem all_odd_nonneg (p : Quad) {a b c d : ℕ}
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Odd d) :
    0 ≤ A p ^ a * B p ^ b * C p ^ c * D p ^ d := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨l, rfl⟩ := hd
  have ht := mul_nonneg (product_nonneg p)
    (sq_nonneg (A p ^ i * B p ^ j * C p ^ k * D p ^ l))
  convert ht using 1
  ring

/-- Positivity of all four-row moments under the single-site counting measure. -/
theorem sum_monomial_nonneg (a b c d : ℕ) :
    0 ≤ ∑ p : Quad, A p ^ a * B p ^ b * C p ^ c * D p ^ d := by
  by_cases h : (∑ p : Quad, A p ^ a * B p ^ b * C p ^ c * D p ^ d) = 0
  · exact le_of_eq h.symm
  have hab : Even a ↔ Even b := by
    let e (p : Quad) := ((!p.1.2,!p.1.1),(!p.2.2,!p.2.1))
    refine parity h e (by intro p; simp [e]) ?_
    intro p
    rw [show A (e p) = -1 * A p by simp only [e,A,spin_not]; ring,
        show B (e p) = -1 * B p by simp only [e,B,spin_not]; ring, mul_pow, mul_pow]
    simp only [e,A,B,C,D,spin_not]
    ring
  have hac : Even a ↔ Even c := by
    let e (p : Quad) := ((!p.2.1,!p.2.2),(!p.1.1,!p.1.2))
    refine parity h e (by intro p; simp [e]) ?_
    intro p
    rw [show A (e p) = -1 * A p by simp only [e,A,spin_not]; ring,
        show C (e p) = -1 * C p by simp only [e,C,spin_not]; ring, mul_pow, mul_pow]
    simp only [e,A,B,C,D,spin_not]
    ring
  have had : Even a ↔ Even d := by
    let e (p : Quad) := ((!p.2.2,!p.2.1),(!p.1.2,!p.1.1))
    refine parity h e (by intro p; simp [e]) ?_
    intro p
    rw [show A (e p) = -1 * A p by simp only [e,A,spin_not]; ring,
        show D (e p) = -1 * D p by simp only [e,D,spin_not]; ring, mul_pow, mul_pow]
    simp only [e,A,B,C,D,spin_not]
    ring
  refine Finset.sum_nonneg fun p _ => ?_
  by_cases ha : Even a
  · exact mul_nonneg (mul_nonneg (mul_nonneg (ha.pow_nonneg _)
      ((hab.mp ha).pow_nonneg _)) ((hac.mp ha).pow_nonneg _)) ((had.mp ha).pow_nonneg _)
  · exact all_odd_nonneg p (Nat.not_even_iff_odd.mp ha)
      (Nat.not_even_iff_odd.mp (mt hab.mpr ha)) (Nat.not_even_iff_odd.mp (mt hac.mpr ha))
      (Nat.not_even_iff_odd.mp (mt had.mpr ha))

end TFIMCKG.GHS
