module
public import TFIMCKG.ExteriorWeylBasis
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Option

/-! The scalar convolution estimate used to control the fourth moment of a
Pauli expansion. A weight of three per nonzero bit suffices, by tensorizing
the two-point estimate in its trilinear form. -/

@[expose] public noncomputable section
namespace TFIMCKG.Gross
open scoped BigOperators

private def ConvolutionBound {α : Type*} [Fintype α] (add : α → α → α) (w : α → ℝ) : Prop :=
  ∀ a b c : α → ℝ,
    (∑ x, ∑ y, a x * b y * c (add x y)) ≤
    Real.sqrt (∑ x, w x * a x ^ 2) * Real.sqrt (∑ x, w x * b x ^ 2) *
    Real.sqrt (∑ x, c x ^ 2)

private theorem bool_square (a b u v : ℝ) :
    (a * u + b * v)^2 + (a * v + b * u)^2 ≤ (a^2 + 3*b^2) * (u^2 + 3*v^2) := by
  linarith only [sq_nonneg (a*v - b*u), sq_nonneg (b*v)]

private theorem bool_convolution :
    ConvolutionBound Bool.xor (fun x => if x then 3 else 1) := by
  intro a b c
  let f (x : Bool) := a false * b x + a true * b (!x)
  calc
    _ = ∑ x, f x * c x := by simp [f]; ring
    _ ≤ Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ x, c x ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [← Real.sqrt_mul (by apply Finset.sum_nonneg; intro x _; cases x <;> simp <;> positivity)]
      apply Real.sqrt_le_sqrt
      simpa [f, add_comm] using
        bool_square (a false) (a true) (b false) (b true)

variable {α β : Type*} [Fintype α] [Fintype β]

private theorem ConvolutionBound.of_equiv {add : α → α → α} {w : α → ℝ}
    (h : ConvolutionBound add w) (e : β ≃ α) (add' : β → β → β) (w' : β → ℝ)
    (he : ∀ a b, e (add' a b) = add (e a) (e b)) (hw : ∀ x, w' x = w (e x)) :
    ConvolutionBound add' w' := by
  intro a b c
  have h' := h (a ∘ e.symm) (b ∘ e.symm) (c ∘ e.symm)
  simp only [← e.sum_comp, Function.comp_apply, e.symm_apply_apply, ← he, ← hw] at h'
  exact h'

private theorem product_weight (w : α → ℝ) (v : β → ℝ) (hv : ∀ x, 0 ≤ v x)
    (a : α × β → ℝ) :
    (∑ x, w x * (Real.sqrt (∑ y, v y * a (x,y) ^ 2)) ^ 2) =
    ∑ z : α × β, (w z.1 * v z.2) * a z ^ 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (sq_nonneg _))),
    Finset.mul_sum]
  simp only [mul_assoc]

private theorem ConvolutionBound.prod {add : α → α → α} {add' : β → β → β}
    {w : α → ℝ} {v : β → ℝ} (h : ConvolutionBound add w)
    (h' : ConvolutionBound add' v) (hv : ∀ x, 0 ≤ v x) :
    ConvolutionBound (fun x y : α × β => (add x.1 y.1, add' x.2 y.2))
      (fun x => w x.1 * v x.2) := by
  intro a b c
  let D (f : α × β → ℝ) (x : α) := Real.sqrt (∑ i, v i * f (x,i)^2)
  let E (x : α) := Real.sqrt (∑ i, c (x,i)^2)
  calc
    _ ≤ ∑ x, ∑ y, D a x * D b y * E (add x y) := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun y _ =>
        h' (fun i => a (x,i)) (fun j => b (y,j)) (fun k => c (add x y,k))
    _ ≤ _ := by
      have H := h (D a) (D b) E
      have hE : (∑ x, E x ^ 2) = ∑ z, c z ^ 2 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (by positivity)
      unfold D at H
      rw [product_weight w v hv, product_weight w v hv, hE] at H
      exact H

/-- Product weight for a single binary string in a Weyl label. -/
def bitWeight {s : Type*} [Fintype s] (x : SpinConfig s) : ℝ :=
  ∏ i, if x i then 3 else 1

theorem bitWeight_nonneg {s : Type*} [Fintype s] (x : SpinConfig s) : 0 ≤ bitWeight x :=
  Finset.prod_nonneg fun _ _ => by split <;> norm_num

private theorem string_convolution (s : Type*) [Fintype s] [DecidableEq s] :
    ConvolutionBound (exteriorSpinXor (s := s)) bitWeight := by
  classical
  suffices h : ∀ _ : DecidableEq s, ConvolutionBound (exteriorSpinXor (s := s)) bitWeight from
    h inferInstance
  refine Fintype.induction_empty_option
    (P := fun s _ => ∀ _ : DecidableEq s, ConvolutionBound (exteriorSpinXor (s := s)) bitWeight)
    ?_ ?_ ?_ s
  · intro α β _ e ih _
    let _ := Fintype.ofEquiv β e.symm
    let E : SpinConfig β ≃ SpinConfig α := e.symm.arrowCongr (Equiv.refl _)
    apply (ih (Classical.decEq α)).of_equiv E
    · intro x y; rfl
    · intro x
      exact (e.prod_comp (fun i => if x i then (3:ℝ) else 1)).symm
  · intro _ a b c
    simp only [Fintype.sum_unique, bitWeight, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul, Real.sqrt_sq_eq_abs, ← abs_mul]
    have h (x y z t) : a x * b y * c z ≤ |a x * b y * c t| := by
      rw [Subsingleton.elim z t]
      exact le_abs_self _
    exact h _ _ _ _
  · intro α _ ih _
    let E : SpinConfig (Option α) ≃ Bool × SpinConfig α := Equiv.piOptionEquivProd
    apply (bool_convolution.prod (ih (Classical.decEq α)) bitWeight_nonneg).of_equiv E
    · intro x y; rfl
    · intro x
      exact Fintype.prod_option (fun i => if x i then (3:ℝ) else 1)

/-- A scalar bound on the trilinear convolution arising from the pair of
binary labels of each Pauli word. -/
theorem weyl_convolution {s : Type*} [Fintype s] [DecidableEq s]
    (a b c : SpinConfig s × SpinConfig s → ℝ) :
    (∑ x, ∑ y, a x * b y * c (exteriorSpinXor x.1 y.1, exteriorSpinXor x.2 y.2)) ≤
    Real.sqrt (∑ x, (bitWeight x.1 * bitWeight x.2) * a x ^ 2) *
    Real.sqrt (∑ x, (bitWeight x.1 * bitWeight x.2) * b x ^ 2) *
    Real.sqrt (∑ x, c x ^ 2) :=
  ((string_convolution s).prod (string_convolution s) bitWeight_nonneg) a b c

end TFIMCKG.Gross
