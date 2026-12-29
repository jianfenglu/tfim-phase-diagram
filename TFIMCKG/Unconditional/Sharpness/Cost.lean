module

public import TFIMCKG.Unconditional.Sharpness.Conditional
public import TFIMCKG.OrderedFKConditionalBatch

/-!
A comparison of influences by conditioning. If a bit has no influence on
an increasing test once a cut is closed, its covariance is charged to the
edges of that cut, with a gain equal to the probability of a closed bit.
-/
@[expose] public noncomputable section

namespace TFIMCKG.Sharpness.Law
open Finset Function
open scoped Classical
variable {E : Type} [Fintype E] [DecidableEq E]
variable (μ : Law E) (f : (E → Bool) → ℝ)

def hit (H : Finset E) (a : E → Bool) : ℝ :=
  if orderedFKAllValue H false a then 0 else 1

omit [Fintype E] [DecidableEq E] in
theorem hit_nonneg (H : Finset E) : 0 ≤ hit H := fun _ => ite_nonneg le_rfl zero_le_one

omit [Fintype E] [DecidableEq E] in
theorem hit_mono (H : Finset E) : Monotone (hit H) := by
  intro a b hab
  by_cases hb : orderedFKAllValue H false b
  · have ha : orderedFKAllValue H false a :=
      fun e he => le_antisymm ((hab e).trans (hb _ he).le) (Bool.false_le _)
    simp [hit,ha,hb]
  · simp only [hit,hb,ite_false]
    split <;> norm_num

omit [Fintype E] in
theorem hit_insert (H : Finset E) (e : E) (a : E → Bool) :
    hit (insert e H) a = hit H a + bit e a - hit H a * bit e a := by
  have hi : orderedFKAllValue (insert e H) false a ↔
      a e = false ∧ orderedFKAllValue H false a := by simp [orderedFKAllValue]
  cases h : a e <;> by_cases hc : orderedFKAllValue H false a <;> simp [hit,hi,h,hc,bit]

theorem cov_hit_le (hf : 0 ≤ f) (hm : Monotone f) (H : Finset E) :
    μ.cov f (hit H) ≤ ∑ i ∈ H, μ.cov f (bit i) := by
  induction H using Finset.induction_on with
  | empty =>
    have : hit (∅ : Finset E) = fun _ => 0 := by ext; simp [hit,orderedFKAllValue]
    simp [this,cov,avg_const]
  | @insert i H hi ih =>
    have h := μ.cov_nonneg f (fun a => hit H a * bit i a) hf
      (fun a => mul_nonneg (hit_nonneg H a) (bit_nonneg i a)) hm
      (fun a b hab => mul_le_mul (hit_mono H hab) (bit_mono i hab)
        (bit_nonneg i a) (hit_nonneg H b))
    have eq : μ.cov f (hit (insert i H)) =
        μ.cov f (hit H) + μ.cov f (bit i) - μ.cov f (fun a => hit H a * bit i a) := by
      rw [show hit (insert i H) = _ from funext (hit_insert H i)]
      simp only [cov,mul_sub,mul_add,avg_add,avg_sub]
      ring
    rw [eq, sum_insert hi, add_comm (μ.cov f (bit i))]
    exact (sub_le_self _ h).trans (add_le_add_left ih _)

omit [Fintype E] [DecidableEq E] in
theorem restrict_zero_eq (H : Finset E) (a : E → Bool) :
    μ.restrict H ⊥ a = μ.w a - μ.w a * hit H a := by
  have h : Set.EqOn (⊥ : E → Bool) a (↑H : Set E) ↔ orderedFKAllValue H false a :=
    ⟨fun h i hi => (h hi).symm,fun h _ hi => (h _ hi).symm⟩
  unfold restrict hit
  rw [if_congr h rfl rfl]
  split <;> simp

theorem cov_hit (H : Finset E) :
    μ.cov f (hit H) = μ.mass H ⊥ / μ.total * (μ.avg f - μ.cond H f ⊥) := by
  have hm : μ.mass H ⊥ / μ.total = 1 - μ.avg (hit H) := by
    simp only [mass,restrict_zero_eq,sum_sub_distrib,sub_div,avg]
    rw [show (∑ y,μ.w y) = μ.total from rfl,div_self μ.total_pos.ne']
  have hf : μ.mass H ⊥ / μ.total * μ.cond H f ⊥ =
      μ.avg f - μ.avg (fun a => f a * hit H a) := by
    unfold cond
    rw [div_mul_div_comm, mul_comm μ.total, mul_div_mul_left _ _ (μ.mass_pos H ⊥).ne']
    simp only [restrict_zero_eq,sub_mul,mul_assoc,mul_comm (hit H _) (f _),
      sum_sub_distrib,sub_div,avg]
  rw [mul_sub,hf,hm,cov]
  ring

theorem cond_more_zero (hf : 0 ≤ f) (hm : Monotone f) (H S : Finset E) :
    μ.cond (H ∪ S) f ⊥ ≤ μ.cond S f ⊥ := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert i H _ ih =>
    rw [insert_union]
    by_cases h : i ∈ H ∪ S
    · rwa [insert_eq_of_mem h]
    refine le_trans ?_ ih
    rw [μ.cond_split f ⊥ h]
    have he : update (⊥ : E → Bool) i false = ⊥ := update_eq_self _ _
    rw [he]
    have hq := μ.cond_mono (insert i (H ∪ S)) f hf hm
      (show (⊥ : E → Bool) ≤ update ⊥ i true from bot_le)
    linarith only [mul_le_mul_of_nonneg_left hq (μ.cond_bit_mem (H ∪ S) ⊥ i).1]

omit [Fintype E] [DecidableEq E] in
theorem hit_singleton (i : E) : hit {i} = bit i := by
  funext a
  cases h : a i <;> simp [hit, bit, orderedFKAllValue,h]

theorem cov_cut_le (hf : 0 ≤ f) (hm : Monotone f) (H : Finset E) (i : E)
    (h : μ.cond (insert i H) f ⊥ = μ.cond H f ⊥) :
    μ.cov f (bit i) ≤ (μ.mass {i} ⊥ / μ.total) / (μ.mass H ⊥ / μ.total) *
      ∑ j ∈ H, μ.cov f (bit j) := by
  have hH : 0 < μ.mass H ⊥ / μ.total := div_pos (μ.mass_pos ..) μ.total_pos
  have hi : 0 < μ.mass {i} ⊥ / μ.total := div_pos (μ.mass_pos ..) μ.total_pos
  have hle : μ.cond H f ⊥ ≤ μ.cond {i} f ⊥ := by
    rw [← h, ← singleton_union, union_comm]
    exact μ.cond_more_zero f hf hm _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (μ.cov_hit_le f hf hm H)
    (div_nonneg hi.le hH.le))
  rw [← hit_singleton,μ.cov_hit,μ.cov_hit,← mul_assoc, div_mul_cancel₀ _ hH.ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) hi.le

end TFIMCKG.Sharpness.Law
