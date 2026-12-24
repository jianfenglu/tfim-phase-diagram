module
public import TFIMCKG.ExteriorWordGradient
public import TFIMCKG.ExteriorGaussianWindow
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Fin

/-! A fixed-clock squared energy budget for ordered proposal words.
Combining the per-factor Gaussian truncation lemma with this finite-list
estimate does not assume that the word is a commuting product. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_word_squared_gradient {m : ℕ} (A B : Fin m→Matrix n n ℂ)
    (Y : Matrix n n ℂ) {c C : ℝ} (hc : 1≤c) (hC : 0≤C)
    (hn : ∀ j, ‖A j‖≤c ∧ ‖B j‖≤c) (E : Fin m→ℝ) (hE : ∀ j,0≤E j)
    (hcut : ∀ j,cutHSNorm (A j*Y-Y*B j)≤C*Real.sqrt (E j)) :
    cutHSNorm ((List.ofFn A).prod*Y-Y*(List.ofFn B).prod)^2≤
      c^(2*m)*(m:ℝ)*C^2*(∑j,E j) := by
  let W := List.ofFn fun j=>(A j,B j)
  let g (j : Fin m) := cutHSNorm (A j*Y-Y*B j)
  have hf : ∀ q∈W, ‖q.1‖≤c ∧ ‖q.2‖≤c := by
    intro q hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    exact hn j
  have hh := exterior_word_gradient_norm W Y hc hf
  simp only [W,List.map_ofFn,Function.comp_def,List.length_ofFn,List.sum_ofFn] at hh
  have h2 := pow_le_pow_left₀ (cutHSNorm_nonneg _) hh 2
  let G : Finset (Fin m) := Finset.univ
  have hz := sq_sum_le_card_mul_sum_sq (s:=G) (f:=g)
  simp only [G,Finset.card_univ,Fintype.card_fin,g] at hz
  have hp1 := mul_le_mul_of_nonneg_left hz (sq_nonneg (c^m))
  have hp2 : ∑j,(g j)^2≤C^2*(∑j,E j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hi := pow_le_pow_left₀ (cutHSNorm_nonneg _) (hcut j) 2
    rw [mul_pow,Real.sq_sqrt (hE j)] at hi
    exact hi
  have hp3 := mul_le_mul_of_nonneg_left hp2 (by positivity : 0≤(c^m)^2*(m:ℝ))
  calc
    _≤(c^m*∑j,g j)^2 := h2
    _≤(c^m)^2*(m:ℝ)*(∑j,(g j)^2) := by rw [mul_pow]; simpa only [mul_assoc] using hp1
    _≤(c^m)^2*(m:ℝ)*(C^2*(∑j,E j)) := hp3
    _=_ := by rw [pow_mul']; ring

end TFIMCKG
