module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite products of edge series

Summing a weight over finite observations of each coordinate commutes
with taking a finite product. The weights may be signed. We use absolute
convergence of real families for the product and then finite sums to
recover an arbitrary test function of the observations.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

/-- Multiply independent real series with possibly different index types. -/
theorem hasSum_real_pair {A B : Type} {f : A → ℝ} {g : B → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun n : A × B => f n.1 * g n.2) (x * y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

variable {E A B C : Type} [hE : Fintype E]

/-- Multiply series indexed by the coordinates of an arbitrary finite type. -/
theorem hasSum_prod_coordinates (f : E → A → ℝ) (x : E → ℝ)
    (h : ∀ e, HasSum (f e) (x e)) :
    HasSum (fun n : E → A => ∏ e, f e (n e)) (∏ e, x e) := by
  revert f x
  refine Fintype.induction_empty_option ?_ ?_ ?_ E (h_fintype := hE)
  · intro S T inst b ih w y hw
    let := Fintype.ofEquiv T b.symm
    rw [← b.prod_comp y]
    apply (b.arrowCongr (Equiv.refl A)).hasSum_iff.mp
    refine (ih (w ∘ b) (y ∘ b) fun i => hw (b i)).congr_fun fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← b.prod_comp]
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
  · intro w y _
    simp only [Fintype.prod_empty]
    exact hasSum_unique (fun _ : PEmpty → A => (1 : ℝ))
  · intro T inst ih w y hw
    simp only [Fintype.prod_option]
    have hm := hasSum_real_pair (hw none) (ih (w ∘ some) (y ∘ some) fun i => hw (some i))
    have hs := (Equiv.piOptionEquivProd (β := fun _ : Option T => A)).hasSum_iff.mpr hm
    exact hs

variable [Fintype C] [DecidableEq C]

private theorem sum_prod_indicators (w : E → ℝ) (P : E → C) (F : (E → C) → ℝ) :
    (∑ U : E → C, (∏ e, if P e = U e then w e else 0) * F U) =
      (∏ e, w e) * F P := by
  have he (U : E → C) : (∀ e, P e = U e) ↔ P = U := funext_iff.symm
  simp only [Fintype.prod_ite_zero, he, ite_mul, zero_mul, Fintype.sum_ite_eq]

/-- Replace each series by a finite sum with the same masses for each
observed value. The test function may depend jointly on all coordinates. -/
theorem hasSum_product_fibers [Fintype B] (a : E → A → ℝ) (b : E → B → ℝ)
    (p : E → A → C) (q : E → B → C)
    (h : ∀ e u, HasSum (fun i => if p e i = u then a e i else 0)
      (∑ j, if q e j = u then b e j else 0)) (F : (E → C) → ℝ) :
    HasSum (fun n : E → A => (∏ e, a e (n e)) * F (fun e => p e (n e)))
      (∑ m : E → B, (∏ e, b e (m e)) * F (fun e => q e (m e))) := by
  have hu (U : E → C) := (hasSum_prod_coordinates
    (fun e i => if p e i = U e then a e i else 0)
    (fun e => ∑ j, if q e j = U e then b e j else 0) (fun e => h e (U e))).mul_right (F U)
  have hs := hasSum_sum (s := Finset.univ) (fun U _ => hu U)
  simp only [Fintype.prod_sum, Finset.sum_mul] at hs
  conv at hs =>
    arg 2
    rw [Finset.sum_comm]
  simp only [sum_prod_indicators] at hs
  exact hs

end TFIMCKG
