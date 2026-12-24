module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A finite two-core comparison

Appendix K.4.2, pp. 151–152, L5662–5674. Here `D` bounds the multiplicative
cross ratio, so it is the exponential of the log bound in the manuscript.
Summing the four-corner inequalities gives an elementary comparison with
independent core samples. This gives a larger multiplier in the variance
estimate and works directly with unnormalized masses.
-/

@[expose] public noncomputable section

namespace TFIMCKG

variable {Ω A B : Type*} [Fintype Ω] [DecidableEq A] [DecidableEq B]

/-- Joint mass of the two core values after summing out all other coordinates. -/
def blockMass (w : Ω → ℝ) (u : Ω → A) (v : Ω → B) (a : A) (b : B) : ℝ :=
  ∑ z, if u z = a ∧ v z = b then w z else 0

variable [Fintype A] [Fintype B]

/-- Summation against the joint core mass evaluates the test on both cores. -/
theorem sum_blockMass_mul (w : Ω → ℝ) (u : Ω → A) (v : Ω → B) (F : A → B → ℝ) :
    ∑ a, ∑ b, blockMass w u v a b * F a b = ∑ z, w z * F (u z) (v z) := by
  simp only [blockMass, Finset.sum_mul, ite_mul, zero_mul]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq]

private theorem sum_block_independent_le (w : Ω → ℝ) (u : Ω → A) (v : Ω → B) (D : ℝ)
    (hcross : ∀ a a' b b', blockMass w u v a b' * blockMass w u v a' b ≤
      D * blockMass w u v a b * blockMass w u v a' b')
    (F : A → B → ℝ) (hF : ∀ a b, 0 ≤ F a b) :
    ∑ y, w y * (∑ x, w x * F (u x) (v y)) ≤
      ∑ y, w y * (D * ∑ x, w x * F (u x) (v x)) := by
  let H := blockMass w u v
  have hW : ∑ a, ∑ b, H a b = ∑ z, w z := by
    simpa only [mul_one] using sum_blockMass_mul w u v (fun _ _ => 1)
  have hm (a : A) (b : B) :
      (∑ b', H a b') * (∑ a', H a' b) ≤ D * H a b * ∑ z, w z := by
    rw [← hW, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a' _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun b' _ => hcross a a' b b'
  have hA (G : A → ℝ) : ∑ a, (∑ b, H a b) * G a = ∑ z, w z * G (u z) := by
    simp only [Finset.sum_mul]
    exact sum_blockMass_mul w u v (fun a _ => G a)
  have hB (G : B → ℝ) : ∑ b, (∑ a, H a b) * G b = ∑ z, w z * G (v z) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_blockMass_mul w u v (fun _ b => G b)
  calc
    _ = ∑ b, ∑ a, ((∑ b', H a b') * (∑ a', H a' b)) * F a b := by
      rw [← hB (fun b => ∑ x, w x * F (u x) b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hA (fun a => F a b), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, mul_comm (∑ a', H a' b)]
    _ ≤ ∑ b, ∑ a, (D * H a b * ∑ z, w z) * F a b :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (hm a b) (hF a b)
    _ = _ := by
      rw [Finset.sum_comm, ← Finset.sum_mul, ← sum_blockMass_mul w u v F]
      conv_rhs => simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold H
      ac_rfl

/-- A four-corner bound on the joint core masses controls the error of a
constant approximation by the sum of the two core approximation errors. -/
theorem exists_sq_error_le_of_block_cross [Nonempty Ω]
    (w : Ω → ℝ) (hw : ∀ z, 0 < w z) (u : Ω → A) (v : Ω → B)
    (D : ℝ) (hD : 1 ≤ D)
    (hcross : ∀ a a' b b', blockMass w u v a b' * blockMass w u v a' b ≤
      D * blockMass w u v a b * blockMass w u v a' b')
    (f : Ω → ℝ) (g : A → ℝ) (h : B → ℝ) :
    ∃ c : ℝ, ∑ z, w z * (f z - c) ^ 2 ≤ (6 * D) *
      ((∑ z, w z * (f z - g (u z)) ^ 2) + (∑ z, w z * (f z - h (v z)) ^ 2)) := by
  let G := g ∘ u
  let H := h ∘ v
  let E (p q : Ω → ℝ) := ∑ z, w z * (p z - q z) ^ 2
  have nonneg (p q) : 0 ≤ E p q :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hw z).le (sq_nonneg _)
  have tri (p q r) : E p r ≤ 2 * (E p q + E q r) := by
    unfold E
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← mul_add, mul_left_comm (2 : ℝ) (w z)]
    apply mul_le_mul_of_nonneg_left _ (hw z).le
    rw [← sub_add_sub_cancel (p z) (q z) (r z)]
    exact add_sq_le
  have hgf : E G f = E f G :=
    Finset.sum_congr rfl fun z _ => by rw [sub_sq_comm]
  have hgh : E G H ≤ 2 * (E f G + E f H) := by
    rw [← hgf]
    exact tri G f H
  have hfg : E f G ≤ D * (E f G + E f H) :=
    (le_add_of_nonneg_right (nonneg f H)).trans
      (le_mul_of_one_le_left (add_nonneg (nonneg f G) (nonneg f H)) hD)
  -- An independent sample of the second core supplies a candidate center.
  obtain ⟨y, _, hy⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
    (sum_block_independent_le w u v D hcross (fun a b => (g a - h b) ^ 2)
      (fun _ _ => sq_nonneg _))
  have hc : E G (fun _ => H y) ≤ D * E G H := (mul_le_mul_iff_right₀ (hw y)).mp hy
  refine ⟨H y, ?_⟩
  change E f (fun _ => H y) ≤ (6 * D) * (E f G + E f H)
  calc
    _ ≤ 2 * (E f G + E G (fun _ => H y)) := tri _ _ _
    _ ≤ 2 * (D * (E f G + E f H) + D * (2 * (E f G + E f H))) :=
      mul_le_mul_of_nonneg_left (add_le_add hfg (hc.trans
        (mul_le_mul_of_nonneg_left hgh (zero_le_one.trans hD)))) zero_le_two
    _ = _ := by ring

end TFIMCKG
