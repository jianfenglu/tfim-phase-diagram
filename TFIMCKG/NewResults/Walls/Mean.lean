module

public import TFIMCKG.NewResults.Blocks.Condition
import Mathlib.Logic.Equiv.Fintype

/-!
# Cancelling inactive columns in the neutral wall ratio

The normalized log partition on uniform arrays is invariant under
restriction along an embedding. This allows unused columns, including
the pinned ones, to remain in the index type throughout K.4.2.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Uniform reference measure, including the normalizing cardinality. -/
def logMeanExp (F : X → ℝ) :=
  Real.log (∑ x, Real.exp (F x)) - Real.log (Fintype.card X : ℝ)

theorem logMeanExp_equiv (e : X ≃ Y) (F : X → ℝ) (G : Y → ℝ)
    (he : ∀ x, F x = G (e x)) : logMeanExp F = logMeanExp G := by
  rw [logMeanExp,logMeanExp,Fintype.card_congr e]
  congr 2
  exact Fintype.sum_equiv e _ _ fun x => congrArg Real.exp (he x)

theorem logMeanExp_prod [Nonempty X] [Nonempty Y] (F : X → ℝ) (G : Y → ℝ) :
    logMeanExp (fun p : X × Y => F p.1 + G p.2) =
      logMeanExp F + logMeanExp G := by
  simp only [logMeanExp,Fintype.sum_prod_type,Real.exp_add,← Finset.mul_sum,
    ← Finset.sum_mul,Fintype.card_prod,Nat.cast_mul]
  rw [Real.log_mul (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
        (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne',
      Real.log_mul (by positivity) (by positivity)]
  ring

theorem logMeanExp_restrict [DecidableEq I] [DecidableEq J] [Nonempty Y] (e : I ↪ J) (F : (I → Y) → ℝ) :
    logMeanExp (fun z : J → Y => F (z ∘ e)) = logMeanExp F := by
  classical
  let T := {j : J // j ∉ Set.range e}
  let t : (J → Y) ≃ ((I → Y) × (T → Y)) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ => Y)).trans
      (Equiv.prodCongr (Equiv.arrowCongr e.toEquivRange.symm (Equiv.refl Y)) (Equiv.refl _))
  have h : logMeanExp (fun _ : T → Y => (0 : ℝ)) = 0 := by
    simp [logMeanExp]
  rw [← add_zero (logMeanExp F),← h,← logMeanExp_prod]
  exact logMeanExp_equiv t _ _ (by intro z; rw [add_zero]; rfl)

/-- Independent uniform arrays on disjoint sets of columns. -/
theorem logMeanExp_disjoint {Z : Type} [Fintype Z] [DecidableEq Z]
    [DecidableEq I] [DecidableEq J] [Nonempty Y] (e : I ↪ Z) (d : J ↪ Z)
    (hd : ∀ i j, e i ≠ d j) (F : (I → Y) → ℝ) (G : (J → Y) → ℝ) :
    logMeanExp (fun z : Z → Y => F (z ∘ e) + G (z ∘ d)) = logMeanExp F + logMeanExp G := by
  let u : I ⊕ J ↪ Z := ⟨Sum.elim e d, by
    rintro (i|j) (k|l) h
    · exact congrArg Sum.inl (e.injective h)
    · exact (hd i l h).elim
    · exact (hd k j h.symm).elim
    · exact congrArg Sum.inr (d.injective h)⟩
  let A (z : I ⊕ J → Y) := F (z ∘ Sum.inl) + G (z ∘ Sum.inr)
  rw [← logMeanExp_prod]
  exact (logMeanExp_restrict u A).trans
    (logMeanExp_equiv (Equiv.sumArrowEquivProdArrow I J Y) _ _ (fun _ => rfl))

end TFIMCKG
