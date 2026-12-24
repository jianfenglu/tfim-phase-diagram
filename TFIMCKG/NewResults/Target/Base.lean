module

public import TFIMCKG.NewResults.Flags.Vertical
import TFIMCKG.NewResults.Anchor.Flat

/-!
# Independent full-rod flags for the two-target estimate

Appendix J.7.5, pp. 133–134, L5264–5273. Split the additional tanh
coins before adjoining the fixed parity graph. The all-open atom of
one whole rod then has mass exactly exp(−2g). Adjoining the parity
graph afterwards can leave a target rod fully open even in the base.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R E : Type} {M : ℕ}

/-- A flag opens all time bonds of its target rod and no spatial bond. -/
def saturated (S : Set R) (φ : R → Bool) : GraphFKEdge R E M → Bool
  | .inl _ => false
  | .inr (v, _) => decide (v ∈ S) && φ v

@[simp] theorem saturated_inl (S : Set R) (φ : R → Bool) (e : E × Fin (M+1)) :
    saturated S φ (.inl e : GraphFKEdge R E M) = false := rfl

@[simp] theorem saturated_inr (S : Set R) (φ : R → Bool) (v : R) (t : Fin (M+1)) :
    saturated S φ (.inr (v,t) : GraphFKEdge R E M) = true ↔ v ∈ S ∧ φ v = true := by
  simp only [saturated, Bool.and_eq_true, decide_eq_true_eq]

section Single

variable {X : Type} [Fintype X] [DecidableEq X] [Top X]

-- Subtract the prescribed atom only at a target site.
private def rodBase (μ : X → ℝ) (p : ℝ) (a : Bool) (x : X) : ℝ :=
  if a then (μ x - if x = ⊤ then p else 0) / (1-p) else μ x

omit [Fintype X] in
private theorem rodBase_nonneg {μ : X → ℝ} (hμ : 0 ≤ μ) {p : ℝ}
    (hp : p < 1) (ht : p ≤ μ ⊤) (a : Bool) (x : X) : 0 ≤ rodBase μ p a x := by
  refine ite_nonneg (div_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr hp.le)) (hμ x)
  split
  next hx => exact hx.symm ▸ ht
  exact hμ x

private theorem rodBase_sum (μ : X → ℝ) (hμ : ∑ x, μ x = 1) {p : ℝ} (hp : p < 1)
    (a : Bool) : ∑ x, rodBase μ p a x = 1 := by
  cases a
  · exact hμ
  simp only [rodBase, ite_true, ← sum_div, sum_sub_distrib, hμ, Fintype.sum_ite_eq',
    div_self (sub_pos.mpr hp).ne']

-- A local identity for every resulting state, including the all-open state.
private theorem rodBase_restore (μ : X → ℝ) (hμ : ∑ x, μ x = 1) {p : ℝ} (hp : p < 1)
    (a : Bool) (y : X) :
    μ y = ∑ x, rodBase μ p a x * ∑ b : Bool,
      if (if a && b then ⊤ else x) = y then bernoulliBitMass p b else 0 := by
  cases a
  · simp [rodBase, bernoulliBitMass]
  simp only [Fintype.sum_bool, Bool.true_and, ite_true, Bool.false_eq_true, ite_false,
    bernoulliBitMass, mul_add, sum_add_distrib, sum_ite_irrel, sum_const_zero,
    ← sum_mul, rodBase_sum μ hμ hp,
    one_mul, mul_ite_zero, Fintype.sum_ite_eq']
  simp only [rodBase, ite_true, div_mul_cancel₀ _ (sub_pos.mpr hp).ne', eq_comm (a := (⊤ : X))]
  exact (add_sub_cancel _ _).symm

end Single

-- Multiply the one-rod identities before testing an arbitrary function of
-- all the rods. In particular, that function need not factor over the rods.
private theorem rodBase_product [Fintype R] {X : Type} [Fintype X] [DecidableEq X] [Top X]
    (μ : X → ℝ) (hμ : ∑ x, μ x = 1) {p : ℝ} (hp : p < 1) (S : Set R)
    (F : (R → X) → ℝ) :
    (∑ y, (∏ i, μ (y i)) * F y) =
      ∑ x : R → X, (∏ i, rodBase μ p (decide (i ∈ S)) (x i)) *
        ∑ φ : R → Bool, bernoulliProductMass (fun _ => p) φ *
          F (fun i => if decide (i ∈ S) && φ i then ⊤ else x i) := by
  let f (x : R → X) (φ : R → Bool) (i : R) :=
    if decide (i ∈ S) && φ i then ⊤ else x i
  let w (x : R → X) := ∏ i, rodBase μ p (decide (i ∈ S)) (x i)
  let ν := bernoulliProductMass (fun _ : R => p)
  have he (y : R → X) : (∏ i, μ (y i)) =
      ∑ x, w x * ∑ φ, if f x φ = y then ν φ else 0 := by
    conv_lhs =>
      arg 2
      ext i
      rw [rodBase_restore μ hμ hp (decide (i ∈ S))]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [prod_mul_distrib, Fintype.prod_sum]
    refine congrArg (w x * ·) (sum_congr rfl fun φ _ => ?_)
    simp only [Fintype.prod_ite_zero, funext_iff]
    rfl
  simp_rw [he, sum_mul, mul_assoc, sum_mul, ite_zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, sum_comm]
  exact congrArg (w x * ·) (sum_congr rfl fun φ _ =>
    Fintype.sum_ite_eq (f x φ) (fun y => ν φ * F y))

variable [Fintype R] [Fintype E]

-- Separate the time bonds by rod while keeping the entire spatial sample.
private theorem rodBase_mesh (M : ℕ) (S : Set R)
    (η : ((E × Fin (M+1)) → Bool) → ℝ)
    (μ : (Fin (M+1) → Bool) → ℝ) (hμ : ∑ x, μ x = 1) {p : ℝ} (hp : p < 1)
    (F : (GraphFKEdge R E M → Bool) → ℝ) :
    (∑ ω, (η (ω ∘ Sum.inl) * ∏ i, μ (fun t => ω (.inr (i,t)))) * F ω) =
      ∑ ω : GraphFKEdge R E M → Bool,
        (η (ω ∘ Sum.inl) * ∏ i, rodBase μ p (decide (i ∈ S)) (fun t => ω (.inr (i,t)))) *
          ∑ φ : R → Bool, bernoulliProductMass (fun _ => p) φ * F (ω ⊔ saturated S φ) := by
  let e := (Equiv.sumArrowEquivProdArrow (E × Fin (M+1)) (R × Fin (M+1)) Bool).trans
    ((Equiv.refl _).prodCongr (Equiv.curry R (Fin (M+1)) Bool))
  conv_lhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  change (∑ y, (η u * ∏ i, μ (y i)) * F (e.symm (u,y))) =
    ∑ x : R → Fin (M+1) → Bool, (η u * ∏ i, rodBase μ p (decide (i ∈ S)) (x i)) *
      ∑ φ : R → Bool, bernoulliProductMass (fun _ => p) φ * F (e.symm (u,x) ⊔ saturated S φ)
  simp only [mul_assoc (η u), ← mul_sum]
  rw [rodBase_product μ hμ hp S (fun y => F (e.symm (u,y)))]
  refine congrArg (η u * ·) (sum_congr rfl fun x _ => congrArg (_ * ·)
    (sum_congr rfl fun φ _ => congrArg (_ * ·) (congrArg F ?_)))
  funext z
  rcases z with z | ⟨i,t⟩
  · exact (sup_bot_eq _).symm
  change (if decide (i ∈ S) && φ i then ⊤ else x i) t = x i t ⊔ (decide (i ∈ S) && φ i)
  cases decide (i ∈ S) && φ i
  · exact (sup_bot_eq _).symm
  · exact (sup_top_eq _).symm

omit [Fintype R] [Fintype E] in
private theorem rodCoins_full (M : ℕ) {g : ℝ} (hg : 0 < g) :
    bernoulliProductMass (fun _ : Fin (M+1) =>
      Real.tanh (trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ)))) ⊤ = Real.exp (-2*g) := by
  have ht := tanh_trotterTemporalIsing (show 0 < g / (↑(M+1 : ℕ) : ℝ) by positivity)
  simp only [bernoulliProductMass, Pi.top_apply, show (⊤ : Bool) = true from rfl,
    bernoulliBitMass, ite_true, ht, prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1
  field_simp

/-- Sample the base once, then saturate each target rod with an independent
flag of probability exp(−2g). The equality holds for any real observable.
For a fixed parity graph Q one can test the union of Q with the argument. -/
theorem exists_targetBase (M : ℕ) (J : E → ℝ) (hJ : 0 ≤ J) {g : ℝ} (hg : 0 < g) (S : Set R) :
    ∃ w : (GraphFKEdge R E M → Bool) → ℝ, 0 ≤ w ∧ (∑ ω, w ω) = 1 ∧
      ∀ F : (GraphFKEdge R E M → Bool) → ℝ,
      (∑ ω, bernoulliProductMass (Real.tanh ∘ graphFKCoupling (V := R) M J g) ω * F ω) =
        ∑ ω, w ω * ∑ φ : R → Bool,
          bernoulliProductMass (fun _ => Real.exp (-2*g)) φ * F (ω ⊔ saturated S φ) := by
  let K := Real.tanh ∘ graphFKCoupling (V := R) M J g
  let η := bernoulliProductMass (K ∘ Sum.inl)
  let q := Real.tanh (trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ)))
  let μ := bernoulliProductMass (fun _ : Fin (M+1) => q)
  let p := Real.exp (-2*g)
  let w := fun ω : GraphFKEdge R E M → Bool =>
    η (ω ∘ Sum.inl) * ∏ i, rodBase μ p (decide (i ∈ S)) (fun t => ω (.inr (i,t)))
  have hp : p < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) hg)
  have hμ : ∑ x, μ x = 1 := by
    refine Eq.trans ?_ (bernoulliProduct_totalMass (fun _ : Fin (M+1) => q))
    exact sum_congr (by ext; simp) fun _ _ => rfl
  have hw (F : (GraphFKEdge R E M → Bool) → ℝ) :
      (∑ ω, bernoulliProductMass K ω * F ω) =
        ∑ ω, w ω * ∑ φ : R → Bool, bernoulliProductMass (fun _ => p) φ *
          F (ω ⊔ saturated S φ) := by
    refine Eq.trans ?_ (rodBase_mesh M S η μ hμ hp F)
    refine sum_congr rfl fun ω _ => congrArg (· * F ω) ?_
    rw [bernoulliProductMass, Fintype.prod_sum_type]
    refine congrArg (η (ω ∘ Sum.inl) * ·) ?_
    rw [Fintype.prod_prod_type]
    rfl
  refine ⟨w, ?_, ?_, hw⟩
  · have hK := tanh_mem_Icc_of_nonneg (show 0 ≤ graphFKCoupling (V := R) M J g from
      graphFKCoupling_nonneg M J g hg hJ)
    have hq : q ∈ Set.Icc (0:ℝ) 1 := by
      unfold q
      rw [tanh_trotterTemporalIsing (by positivity)]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))⟩
    intro ω
    refine mul_nonneg (bernoulliProductMass_nonneg _ (fun e => hK (.inl e)) _)
      (prod_nonneg fun i _ => rodBase_nonneg ?_ hp (rodCoins_full M hg).ge _ _)
    exact bernoulliProductMass_nonneg _ (fun _ => hq)
  · have ht := hw (fun _ => 1)
    simp only [mul_one, bernoulliProduct_totalMass] at ht
    refine ht.symm.trans (Eq.trans ?_ (bernoulliProduct_totalMass K))
    exact sum_congr (by ext; simp) fun _ _ => rfl

end TFIMCKG
