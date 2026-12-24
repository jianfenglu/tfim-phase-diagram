module

public import TFIMCKG.NewResults.Currents.Tori

/-!
# Seam pairings on both square grids

Appendix I.2.2, p. 108, L4556 and I.3.2, pp. 110–111, L4606–4617.
The local pairing vanishes away from the common corner of the seams.
In the diagonal cover, sum over both lifts of the corner before testing
the two diagonal entries and the two off-diagonal entries.
-/

public section
namespace TFIMCKG.SpatialGrid

private theorem sum_at_corner {L : ℕ} [NeZero L] (f : CylinderVertex L L → ZMod 2) (a : ZMod 2)
    (h : ∀ i j, f (i,j) = if wrap i && wrap j then a else 0) :
    ∑ r, f r = a := by
  rw [Finset.sum_eq_single_of_mem ((-1,-1) : CylinderVertex L L) (Finset.mem_univ _)]
  · simp only [h, wrap_neg_one, Bool.and_self, ite_true]
  · rintro ⟨i,j⟩ _ hne
    rw [h, ite_eq_right]
    simp only [Bool.and_eq_true, wrap_eq_true_iff]
    exact fun he => hne (Prod.ext he.1 he.2)

/-- The two coordinate wraps are flat and pair once on the ordinary square. -/
theorem square_periods (L : ℕ) [NeZero L] : (square L).Periods squareP squareQ := by
  constructor
  · rintro ⟨i,j⟩
    simp only [Function.comp_apply, square_X, square_Y, squareP]
    cases wrap i <;> decide
  · rintro ⟨i,j⟩
    simp only [Function.comp_apply, square_X, square_Y, squareQ]
    cases wrap j <;> decide
  all_goals
    refine sum_at_corner _ _ fun i j => ?_
    simp only [Function.comp_apply, square_X, square_Y, squareP, squareQ]
    cases wrap i <;> cases wrap j <;> decide

/-- The two diagonal period coordinates are flat and have the same
binary intersection matrix as the ordinary coordinates. -/
theorem diamond_periods (L : ℕ) [NeZero L] : (diamond L).Periods diamondP diamondQ := by
  constructor
  · rintro ⟨⟨i,j⟩,b⟩
    simp only [Function.comp_apply, diamond_X, diamond_Y, diamondP]
    cases wrap i <;> cases wrap j <;> cases b <;> decide
  · rintro ⟨⟨i,j⟩,b⟩
    simp only [Function.comp_apply, diamond_X, diamond_Y, diamondQ]
    cases wrap i <;> cases wrap j <;> cases b <;> decide
  all_goals
    rw [cup, Fintype.sum_prod_type]
    refine sum_at_corner _ _ fun i j => ?_
    simp only [Fintype.sum_bool, Function.comp_apply, diamond_X, diamond_Y, diamondP, diamondQ]
    cases wrap i <;> cases wrap j <;> decide

end TFIMCKG.SpatialGrid
