module

public import TFIMCKG.Unconditional.Sharpness.Transcript

/-!
Finite decision-tree inequality for monotone measures. The covariance cost
of a query is charged only if it is forced by the current transcript.
The algorithm is specified by a local progress condition.
-/
@[expose] public noncomputable section
namespace TFIMCKG.Sharpness.Law
open Function Finset
open scoped Classical
variable {E : Type} [Fintype E] [DecidableEq E]
variable (μ : Law E) (f : (E → Bool) → ℝ) (r : E → (E → Bool) → ℝ)

def Queries : Prop :=
  ∀ (S : Finset E) (x : E → Bool), (¬ ∀ y, Set.EqOn x y (↑S : Set E) → f y = f x) →
    ∃ e, e ∉ S ∧ ∀ y, Set.EqOn x y (↑S : Set E) → r e y = 1

private def budget (S : Finset E) (x : E → Bool) : ℝ :=
  ∑ i ∈ univ \ S, μ.cond S (r i) x * μ.cov f (bit i)

private theorem split_budget {S : Finset E} {x : E → Bool} {e : E} (he : e ∉ S)
    (hr : ∀ y, Set.EqOn x y (↑S : Set E) → r e y = 1) :
    μ.budget f r S x = μ.cov f (bit e) +
      ((1 - μ.cond S (bit e) x) * μ.budget f r (insert e S) (update x e false) +
        μ.cond S (bit e) x * μ.budget f r (insert e S) (update x e true)) := by
  have h : e ∈ (univ \ S) := mem_sdiff.mpr ⟨mem_univ e,he⟩
  unfold budget
  conv_lhs => rw [← sum_erase_add _ _ h]
  rw [μ.cond_const_on _ _ _ _ hr, one_mul, add_comm, sdiff_insert, mul_sum, mul_sum,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [μ.cond_split (r i) x he, add_mul, mul_assoc, mul_assoc]

private theorem explore (hf : 0 ≤ f) (hm : Monotone f) (hb : ∀ x, f x = 0 ∨ f x = 1)
    (hr : ∀ i, 0 ≤ r i) (hq : Queries f r) (S : Finset E) (x : E → Bool) :
    ∃ D : Transcript μ S f x, μ.cond S f x * (1 - μ.avg f) ≤ μ.avg D.d + μ.budget f r S x := by
  by_cases hdet : ∀ y, Set.EqOn x y (↑S : Set E) → f y = f x
  · refine ⟨Transcript.leaf μ hf hm hb hdet, ?_⟩
    change μ.cond S f x * (1 - μ.avg f) ≤
      μ.avg (fun y => f x * (1 - μ.cond S f y)) + μ.budget f r S x
    rw [μ.cond_const_on _ _ _ _ hdet, avg_mul, avg_sub, avg_const, avg_cond]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg
      (μ.cond_nonneg S (r i) x (hr i)) (μ.cov_nonneg _ _ hf (bit_nonneg i) hm (bit_mono i)))
  obtain ⟨e, he, hforce⟩ := hq S x hdet
  obtain ⟨D₀,h₀⟩ := explore hf hm hb hr hq (insert e S) (update x e false)
  obtain ⟨D₁,h₁⟩ := explore hf hm hb hr hq (insert e S) (update x e true)
  refine ⟨Transcript.step he D₀ D₁, ?_⟩
  rw [μ.cond_split f x he, μ.split_budget f r he hforce, add_mul, mul_assoc, mul_assoc]
  have hp := μ.cond_bit_mem S x e
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left h₁ hp.1)).trans ?_
  rw [mul_add,mul_add]
  linarith only [Transcript.step_bound D₀ D₁ he hf hm]
termination_by (univ \ S).card
decreasing_by
  all_goals rw [sdiff_insert]; exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨mem_univ _, he⟩)

/-- OSSS for a strictly positive finite log-supermodular density.
The functions r majorize revealment and need not themselves be monotone. -/
theorem osss (hf : 0 ≤ f) (hm : Monotone f) (hb : ∀ x, f x = 0 ∨ f x = 1)
    (hr : ∀ i, 0 ≤ r i) (hq : Queries f r) :
    μ.avg f * (1 - μ.avg f) ≤ ∑ i, μ.avg (r i) * μ.cov f (bit i) := by
  obtain ⟨D,h⟩ := μ.explore f r hf hm hb hr hq ∅ (fun _ => false)
  have hd : D.d = fun _ => 0 := by
    funext y
    exact (D.localize (show Set.EqOn y (fun _ => false) (↑(∅ : Finset E) : Set E)
      from fun _ hi => (notMem_empty _ hi).elim)).trans D.diag
  simpa only [hd, budget, sdiff_empty, cond_empty, avg_const, zero_add] using h

end TFIMCKG.Sharpness.Law
