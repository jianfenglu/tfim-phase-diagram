module

public import TFIMCKG.NewResults.Skeleton.Inverse
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Binomial moments under thinning and independent addition

Appendix J.2.4, pp. 120–121, L4912–4914. Each fixed set of `r`
marked objects survives fair thinning with probability `2⁻ʳ`. Under
independent addition the two factorial bounds combine by Vandermonde's
identity and the binomial theorem.
-/

public section
namespace TFIMCKG
open scoped Classical

/-- Exact binomial moments of the number of retained objects satisfying `A`. -/
theorem fairSubsets_choose_filter {X : Type} (F : Finset X) (A : X → Prop) (r : ℕ) :
    2^r * fairSubsets (fun S => (((S.filter A).card.choose r : ℕ) : ℝ)) F =
      (((F.filter A).card.choose r : ℕ) : ℝ) := by
  let R := (F.filter A).powersetCard r
  have count (S) (hS : S ∈ F.powerset) :
      (((S.filter A).card.choose r : ℕ) : ℝ) =
        ∑ T ∈ R, if T ⊆ S then (1:ℝ) else 0 := by
    have hfilter : R.filter (fun T => T ⊆ S) = (S.filter A).powersetCard r := by
      ext T
      simp only [R, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨ht,hc⟩,hs⟩
        exact ⟨fun x hx => Finset.mem_filter.mpr ⟨hs hx,(Finset.mem_filter.mp (ht hx)).2⟩,hc⟩
      · rintro ⟨ht,hc⟩
        exact ⟨⟨ht.trans (Finset.filter_subset_filter A (Finset.mem_powerset.mp hS)),hc⟩,
          ht.trans (Finset.filter_subset _ _)⟩
    rw [Finset.sum_boole, hfilter, Finset.card_powersetCard]
  have copies (T) (hT : T ∈ R) :
      (2:ℝ)^r * (∑ S ∈ F.powerset, if T ⊆ S then (1:ℝ) else 0) = 2^F.card := by
    obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp hT
    have hf := ht.trans (Finset.filter_subset _ _)
    rw [Finset.sum_boole, ← Finset.Icc_eq_filter_powerset, Finset.card_Icc_finset hf,
      Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← hc,
      Nat.add_sub_of_le (Finset.card_le_card hf)]
  rw [fairSubsets, ← mul_div_assoc, div_eq_iff (by positivity), Finset.sum_congr rfl count,
    Finset.sum_comm, Finset.mul_sum, Finset.sum_congr rfl copies, Finset.sum_const,
    nsmul_eq_mul, show R.card = (F.filter A).card.choose r from Finset.card_powersetCard _ _]

/-- Binomial moment bounds with parameters `a` and `b` give the same bound
with parameter `a+b` for the sum under the product law. -/
theorem choose_pair_le {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {m : X → ℕ} {n : Y → ℕ} {a b : ℝ}
    (_hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hm : ∀ r, ∑ x, μ x * (m x).choose r ≤ a^r / (r.factorial : ℝ))
    (hn : ∀ r, ∑ y, ν y * (n y).choose r ≤ b^r / (r.factorial : ℝ)) (r : ℕ) :
    ∑ t : X × Y, (μ t.1 * ν t.2) * (m t.1 + n t.2).choose r ≤
      (a+b)^r / (r.factorial : ℝ) := by
  simp_rw [Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm, (Commute.all a b).add_pow', Finset.sum_div]
  refine Finset.sum_le_sum fun ij hij => ?_
  calc
    _ = (∑ x, μ x * (m x).choose ij.1) * (∑ y, ν y * (n y).choose ij.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        mul_mul_mul_comm _ _ _ _
    _ ≤ a^ij.1 / (ij.1.factorial : ℝ) * (b^ij.2 / (ij.2.factorial : ℝ)) :=
      mul_le_mul (hm _) (hn _)
        (Finset.sum_nonneg fun y _ => mul_nonneg (hν y) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by
      rw [nsmul_eq_mul, ← Finset.mem_antidiagonal.mp hij, Nat.cast_add_choose]
      field_simp

end TFIMCKG
