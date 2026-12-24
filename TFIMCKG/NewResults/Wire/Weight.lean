module

public import TFIMCKG.NewResults.Local.Reserve
import TFIMCKG.NewResults.Anchor.Flat

/-!
# Cost of toggling a two-bridge cycle

Appendix J.9.2, pp. 139–140, L5379–5381. Charge both spatial bridges
and at most two whole rods. An overlap with the original graph can
only lower the cost because the common edges cancel under XOR.
-/

public section
namespace TFIMCKG.Wire
open Finset
open scoped Classical

private theorem mass_mul_le_xor {V A : Type} [Fintype A] (s d : A → V)
    {K : A → ℝ} (hK : 0 ≤ K) (P Q : A → Bool)
    (he : binaryIncidence s d (binaryBit ∘ P) = 0) :
    cycleMass s d K P * cycleMass s d K Q ≤ cycleMass s d K (exteriorSpinXor Q P) := by
  rw [cycleMass_eq, cycleMass_eq, cycleMass_eq, binaryIncidence_xor, he, add_zero]
  by_cases hQ : binaryIncidence s d (binaryBit ∘ Q) = 0
  · simp only [hQ, ↓reduceIte, ← prod_mul_distrib]
    have ht (a : A) : Real.tanh (K a) ∈ Set.Icc (0 : ℝ) 1 := tanh_mem_Icc_of_nonneg hK a
    refine prod_le_prod₀ (fun a _ => mul_nonneg (ite_nonneg (ht a).1 zero_le_one)
      (ite_nonneg (ht a).1 zero_le_one)) (fun a _ => ?_)
    cases hp : P a <;> cases hq : Q a <;> simp [exteriorSpinXor, hp, hq]
    exact (mul_le_of_le_one_right (ht a).1 (ht a).2).trans (ht a).2
  simp [hQ]

variable {R E : Type} [Fintype R] [Fintype E] {M : ℕ}

omit [Fintype E] in
private theorem temporal_bound (a b : R) {g : ℝ} (hg : 0 < g)
    (P : GraphFKEdge R E M → Bool)
    (ht : ∀ r t, P (.inr (r,t)) = true → r = a ∨ r = b) :
    Real.exp (-4 * g) ≤ ∏ x : GraphFKVertex R M,
      if P (.inr x) then Real.tanh (trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ))) else 1 := by
  let T := univ.filter (fun x : GraphFKVertex R M => P (.inr x) = true)
  have hT : T.card ≤ 2 * (M+1) := by
    have hsub : T ⊆ ({a,b} : Finset R) ×ˢ univ := by
      rintro ⟨r,t⟩ h
      simpa only [mem_product, mem_insert, mem_singleton, mem_univ, and_true] using
        ht r t (mem_filter.mp h).2
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ card_le_two
  rw [← prod_filter, prod_const, tanh_trotterTemporalIsing (by positivity),
    ← Real.exp_nat_mul, Real.exp_le_exp]
  calc
    -4 * g = (2 * (↑(M+1 : ℕ) : ℝ)) * (-2 * (g / (↑(M+1 : ℕ) : ℝ))) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonpos_right (by exact_mod_cast hT)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

/-- Any even toggle supported on the two endpoint rods and the indicated
two bridges has this lower bound on the resulting unnormalized mass. -/
theorem toggle_cost (s d : E → R) {J : E → ℝ} (hJ : 0 ≤ J) {g : ℝ} (hg : 0 < g)
    (e : E) (i j : Fin (M+1)) (hij : i < j) (P : GraphFKEdge R E M → Bool)
    (he : binaryIncidence (graphFKSrc s) (graphFKDst d) (binaryBit ∘ P) = 0)
    (hs : ∀ f t, P (.inl (f,t)) = true ↔ f = e ∧ (t = i ∨ t = j))
    (ht : ∀ r t, P (.inr (r,t)) = true → r = s e ∨ r = d e)
    (Q : GraphFKEdge R E M → Bool) :
    Real.exp (-4*g) * Real.tanh (J e / (↑(M+1 : ℕ) : ℝ))^2 *
        cycleMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) Q ≤
      cycleMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) (exteriorSpinXor Q P) := by
  have hK : 0 ≤ graphFKCoupling (V := R) M J g := graphFKCoupling_nonneg M J g hg hJ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (cycleMass_nonneg _ _ _ hK Q))
    (mass_mul_le_xor _ _ hK P Q he)
  rw [cycleMass_eq, ite_eq_left he, Fintype.prod_sum_type, ← prod_filter]
  have hp : (univ.filter (fun x : E × Fin (M+1) => P (.inl x) = true)) =
      {(e,i),(e,j)} := by
    ext ⟨f,t⟩
    simp [hs, and_or_left]
  have hne : (e,i) ≠ (e,j) := fun h => hij.ne (congrArg Prod.snd h)
  rw [hp, prod_pair hne, mul_comm (Real.exp _), sq]
  exact mul_le_mul_of_nonneg_left (temporal_bound _ _ hg P ht) (mul_self_nonneg _)

end TFIMCKG.Wire
