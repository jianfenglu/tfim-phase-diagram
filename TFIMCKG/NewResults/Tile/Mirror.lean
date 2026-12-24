module

public import TFIMCKG.NewResults.Tile.Reflect
import TFIMCKG.NewResults.Local.Sources

/-!
# Comparing two ports with one reflected port

Appendix J.6.1, pp. 129–130, L5172–5180, and J.8.1, pp. 134–135,
L5283–5286. For each reflected pair keep the spin on the near side and
record whether the other spin differs from it. For fixed disagreements,
averaging each interaction with its mirror gives ferromagnetic couplings
on the near side. A reflected source changes the character by a sign.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

section Fold

variable {V E : Type} (r : Equiv.Perm V) (R : V → Prop)

private def foldVertex (v : V) : V := if R v then r v else v

private def foldColor (y : SpinConfig V) (v : V) : Bool := if R v then !y v else true

private def foldSpin (y x : SpinConfig V) (v : V) : Bool :=
  if R v then y v ^^ x (r v) else x v

private theorem foldVertex_reflect (hr : Function.Involutive r)
    (hR : ∀ v, R (r v) ↔ ¬ R v ∧ r v ≠ v) (v : V) :
    foldVertex r R (r v) = foldVertex r R v := by
  unfold foldVertex
  by_cases hv : R v
  · rw [ite_eq_left hv, ite_eq_right (fun h => ((hR v).mp h).1 hv)]
  by_cases he : r v = v
  · simp only [he]
  rw [ite_eq_left ((hR v).mpr ⟨hv, he⟩), hr v, ite_eq_right hv]

private theorem spin_foldSpin (y x : SpinConfig V) (v : V) :
    spin (foldSpin r R y x v) = spin (foldColor R y v) * spin (x (foldVertex r R v)) := by
  by_cases hv : R v
  · cases hy : y v <;>
      simp [foldSpin, foldColor, foldVertex, hv, hy, spin_not,
        show spin true = 1 by rfl, show spin false = -1 by rfl]
  · simp only [foldSpin, foldColor, foldVertex, ite_eq_right hv, show spin true = 1 by rfl, one_mul]

/-- A redundant configuration keeps the domain a Cartesian product.
On the far side, exchange the two bits and XOR both with the near spin. -/
private theorem sum_foldSpin [Fintype V] [DecidableEq V]
    (hR : ∀ v, R (r v) ↔ ¬ R v ∧ r v ≠ v) (F : SpinConfig V → ℝ) :
    (∑ y, ∑ x, F (foldSpin r R y x)) =
      (Fintype.card (SpinConfig V) : ℝ) * ∑ x, F x := by
  let T (p : SpinConfig V × SpinConfig V) : SpinConfig V × SpinConfig V :=
    (fun v => if R v then p.2 v ^^ p.2 (r v) else p.1 v, foldSpin r R p.1 p.2)
  have hi : Function.Involutive T := by
    rintro ⟨y, x⟩
    apply Prod.ext <;> funext v
    all_goals
      by_cases hv : R v
      · have hn : ¬ R (r v) := fun h => ((hR v).mp h).1 hv
        simp [T, foldSpin, hv, hn]
      · simp [T, foldSpin, hv]
  calc
    _ = ∑ p : SpinConfig V × SpinConfig V, F (T p).2 := (Fintype.sum_prod_type _).symm
    _ = ∑ p : SpinConfig V × SpinConfig V, F p.2 := Equiv.sum_comp (hi.toPerm T) (fun p => F p.2)
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem prod_foldSpin [Fintype V] (y x : SpinConfig V) (A : V → SimonBit)
    (hA : ∀ v, R v → A v = 0) :
    (∏ v, simonChar (foldSpin r R y x v) (A v)) = ∏ v, simonChar (x v) (A v) := by
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : R v
  · rw [hA v hv, simonChar_zero, simonChar_zero]
  · rw [foldSpin, ite_eq_right hv]

private theorem prod_foldSpin_reflect [Fintype V] (hr : Function.Involutive r)
    (hR : ∀ v, R (r v) ↔ ¬ R v ∧ r v ≠ v)
    (y x : SpinConfig V) (B : V → SimonBit) (hB : ∀ v, R v → B v = 0) :
    (∏ v, simonChar (foldSpin r R y x v) (B (r v))) =
      (∏ v, simonChar (foldColor R y (r v)) (B v)) * ∏ v, simonChar (x v) (B v) := by
  rw [← Equiv.prod_comp r (fun v => simonChar (foldSpin r R y x v) (B (r v))),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hr v]
  by_cases hv : R v
  · simp only [hB v hv, simonChar_zero, one_mul]
  rcases simonBit_eq_zero_or_one (B v) with h | h
  · simp only [h, simonChar_zero, one_mul]
  rw [h, simonChar_one, simonChar_one, simonChar_one, spin_foldSpin,
    foldVertex_reflect r R hr hR, foldVertex, ite_eq_right hv]

private theorem prod_foldSpin_reflect_add [Fintype V] (hr : Function.Involutive r)
    (hR : ∀ v, R (r v) ↔ ¬ R v ∧ r v ≠ v)
    (A B : V → SimonBit) (hA : ∀ v, R v → A v = 0) (hB : ∀ v, R v → B v = 0)
    (y x : SpinConfig V) :
    (∏ v, simonChar (foldSpin r R y x v) ((A + B ∘ r) v)) =
      (∏ v, simonChar (foldColor R y (r v)) (B v)) *
        ∏ v, simonChar (x v) ((A + B) v) := by
  simp only [Pi.add_apply, Function.comp_apply, simonChar_add, Finset.prod_mul_distrib]
  rw [prod_foldSpin r R y x A hA, prod_foldSpin_reflect r R hr hR y x B hB, mul_left_comm]

variable (s d : E → V)

private def foldCoupling (J : E → ℝ) (y : SpinConfig V) (e : E) : ℝ :=
  J e * (spin (foldColor R y (s e)) * spin (foldColor R y (d e)) +
    spin (foldColor R y (r (s e))) * spin (foldColor R y (r (d e)))) / 2

variable {J : E → ℝ}

/-- At least one of an edge and its reflection lies entirely on the closed
near side. That term contributes +1 to the sum of the two signs. -/
private theorem foldCoupling_nonneg (hJ : 0 ≤ J)
    (hside : ∀ e, J e ≠ 0 →
      (¬ R (s e) ∧ ¬ R (d e)) ∨ (¬ R (r (s e)) ∧ ¬ R (r (d e))))
    (y : SpinConfig V) : 0 ≤ foldCoupling r R s d J y := by
  have hs (v : V) (h : ¬ R v) : spin (foldColor R y v) = 1 := by
    rw [foldColor, ite_eq_right h]
    rfl
  have hb (a b : Bool) : 0 ≤ 1 + spin a * spin b := by
    cases a <;> cases b <;> norm_num [spin]
  intro e
  change 0 ≤ foldCoupling r R s d J y e
  by_cases he : J e = 0
  · simp only [foldCoupling, he, zero_mul, zero_div, le_refl]
  refine div_nonneg (mul_nonneg (hJ e) ?_) (by norm_num)
  rcases hside e he with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
  · rw [hs _ ha, hs _ hb', one_mul]
    exact hb _ _
  · rw [hs _ ha, hs _ hb', one_mul, add_comm]
    exact hb _ _

private theorem fkSpinWeight_foldSpin [Fintype E] (hr : Function.Involutive r)
    (σ : Equiv.Perm E) (hσ : ∀ e, J (σ e) = J e)
    (hend : ∀ e, J e ≠ 0 →
      (s (σ e) = r (s e) ∧ d (σ e) = r (d e)) ∨
      (s (σ e) = r (d e) ∧ d (σ e) = r (s e)))
    (hR : ∀ v, R (r v) ↔ ¬ R v ∧ r v ≠ v) (y x : SpinConfig V) :
    fkSpinWeight s d J (foldSpin r R y x) =
      fkSpinWeight (foldVertex r R ∘ s) (foldVertex r R ∘ d) (foldCoupling r R s d J y) x := by
  have he := fkSpinWeight_reflect s d r σ hσ hend (foldSpin r R y x)
  unfold fkSpinWeight at he ⊢
  rw [← Real.exp_sum, ← Real.exp_sum, Real.exp_eq_exp] at he ⊢
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [two_mul]
  conv_lhs => rhs; rw [← he]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply, spin_foldSpin, foldVertex_reflect r R hr hR, foldCoupling]
  ring

end Fold

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (s d : E → V) {J : E → ℝ}

/-- First inequality of (J.28), before division by the common partition.
Both sources vanish on the strict far side `R`. Each active edge lies
in one of the two closed halves, and its mirror has the same coupling. -/
theorem sum_disorderedIsingWeight_simonChar_reflect_le (hJ : 0 ≤ J)
    (r : Equiv.Perm V) (hr : Function.Involutive r)
    (σ : Equiv.Perm E) (hσ : ∀ e, J (σ e) = J e)
    (hend : ∀ e, J e ≠ 0 →
      (s (σ e) = r (s e) ∧ d (σ e) = r (d e)) ∨
      (s (σ e) = r (d e) ∧ d (σ e) = r (s e)))
    (R : V → Prop) (hR : ∀ v, R (r v) ↔ ¬ R v ∧ r v ≠ v)
    (hside : ∀ e, J e ≠ 0 →
      (¬ R (s e) ∧ ¬ R (d e)) ∨ (¬ R (r (s e)) ∧ ¬ R (r (d e))))
    (A B : V → SimonBit) (hA : ∀ v, R v → A v = 0) (hB : ∀ v, R v → B v = 0) :
    (∑ x : SpinConfig V, disorderedIsingWeight s d J 0 x *
      ∏ v, simonChar (x v) ((A + B ∘ r) v)) ≤
      ∑ x : SpinConfig V, disorderedIsingWeight s d J 0 x *
        ∏ v, simonChar (x v) ((A + B) v) := by
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one]
  have hc : 0 < (Fintype.card (SpinConfig V) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← sum_foldSpin r R hR, ← sum_foldSpin r R hR]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : (∏ v, simonChar (foldColor R y (r v)) (B v)) ≤ 1 := by
    refine (le_abs_self _).trans ?_
    simp only [Finset.abs_prod, abs_simonChar, Finset.prod_const_one, le_refl]
  have hn := sum_fkSpinWeight_simonChar_nonneg (foldVertex r R ∘ s) (foldVertex r R ∘ d)
    (foldCoupling_nonneg r R s d hJ hside y) (A + B)
  have hAB (v : V) (hv : R v) : (A + B) v = 0 := by rw [Pi.add_apply, hA v hv, hB v hv, zero_add]
  simp only [fkSpinWeight_foldSpin r R s d hr σ hσ hend hR,
    prod_foldSpin_reflect_add r R hr hR A B hA hB, prod_foldSpin r R y _ (A + B) hAB]
  refine le_trans ?_ (mul_le_of_le_one_left hn hm)
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _)

end TFIMCKG
