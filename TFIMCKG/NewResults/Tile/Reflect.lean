module

public import TFIMCKG.CriticalSimonExpansion
public import TFIMCKG.DisorderedIsingMonotone
import TFIMCKG.OrderedPinGinibre

/-!
# Spin characters on a symmetric free graph

Appendix J.6.1, pp. 129–130, L5172–5180. A permutation preserving all
active interactions preserves the free spin law. Edges may be reversed,
and a zero coupling places no restriction on the endpoints.
-/

public section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) {J : E → ℝ}

/-- Permuting the vertices preserves the weight of every spin configuration
when the same permutation of the interactions can be made on edge labels. -/
theorem fkSpinWeight_reflect (r : Equiv.Perm V) (σ : Equiv.Perm E)
    (hσ : ∀ e, J (σ e) = J e)
    (hend : ∀ e, J e ≠ 0 →
      (s (σ e) = r (s e) ∧ d (σ e) = r (d e)) ∨
      (s (σ e) = r (d e) ∧ d (σ e) = r (s e)))
    (x : SpinConfig V) : fkSpinWeight s d J (x ∘ r) = fkSpinWeight s d J x := by
  refine Fintype.prod_equiv σ _ _ fun e => ?_
  simp only [Function.comp_apply, hσ]
  by_cases he : J e = 0
  · simp only [he, zero_mul]
  rcases hend e he with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · rw [hs, hd]
  · rw [hs, hd, mul_right_comm]

variable [Fintype V] [inst : DecidableEq V]

/-- Reflection symmetry of the full unnormalized source correlation.
There is no support or parity restriction on the source. -/
theorem sum_disorderedIsingWeight_simonChar_reflect (r : Equiv.Perm V) (σ : Equiv.Perm E)
    (hσ : ∀ e, J (σ e) = J e)
    (hend : ∀ e, J e ≠ 0 →
      (s (σ e) = r (s e) ∧ d (σ e) = r (d e)) ∨
      (s (σ e) = r (d e) ∧ d (σ e) = r (s e)))
    (B : V → SimonBit) :
    (∑ x : SpinConfig V, disorderedIsingWeight s d J 0 x *
      ∏ v, simonChar (x v) ((B ∘ r) v)) =
      ∑ x : SpinConfig V, disorderedIsingWeight s d J 0 x *
        ∏ v, simonChar (x v) (B v) := by
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr r.symm (Equiv.refl Bool)) _ _ fun x => ?_
  change _ = disorderedIsingWeight s d J 0 (x ∘ r) *
    ∏ v, simonChar (x (r v)) (B (r v))
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one, fkSpinWeight_reflect s d r σ hσ hend]
  rw [Equiv.prod_comp r (fun v => simonChar (x v) (B v))]

/-- GKS positivity for a binary source, written with the same character
as in the high-temperature expansion. -/
theorem sum_fkSpinWeight_simonChar_nonneg (hJ : 0 ≤ J) (B : V → SimonBit) :
    0 ≤ ∑ x : SpinConfig V, fkSpinWeight s d J x * ∏ v, simonChar (x v) (B v) := by
  let n := fun v => if B v = 0 then (0 : ℕ) else 1
  have he (b : Bool) (v : V) : simonChar b (B v) = spin b ^ n v := by
    unfold n simonChar
    split
    · rw [pow_zero]
    · rw [pow_one]
  have h := fkFerromagnetic_monomial_nonneg s d J hJ (fun _ _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) n
  simp only [Finset.prod_const_one, mul_one] at h
  simp only [he, mul_comm (fkSpinWeight s d J _)]
  rw [Subsingleton.elim inst (fun a b : V => Classical.propDecidable (a = b))]
  exact h

end TFIMCKG
