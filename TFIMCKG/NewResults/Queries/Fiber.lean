module

public import TFIMCKG.NewResults.Queries.Local

/-!
# Unnormalized single-site fibers

Slicing the pinned mass by the returned value makes a four-corner
comparison useful even on a space with inadmissible values of zero mass.
The comparison is summed before the two normalizations are divided out.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {E B I X Y : Type*} [DecidableEq I] [Fintype I] [Fintype Y]
  {P : Finset I} {i : I}
  {μ : QueryState E B I X Y → ℝ} {z z' : QueryState E B I X Y}

def querySlice (μ : QueryState E B I X Y → ℝ) (P : Finset I) (i : I)
    (z : QueryState E B I X Y) (t : Y) :=
  queryMass μ (insert i P) (queryPut {i} z (fun _ => t))

open scoped Classical in
theorem querySlice_eq_sum (μ : QueryState E B I X Y → ℝ) (hi : i ∉ P)
    (z : QueryState E B I X Y) (t : Y) :
    querySlice μ P i z t =
      ∑ y : I → Y with y i = t, if ∀ j ∈ P, y j = z.2.2 j then μ (z.1,z.2.1,y) else 0 := by
  have hd : Disjoint P ({i} : Finset I) := Finset.disjoint_singleton_right.mpr hi
  rw [querySlice, ← Finset.union_singleton, queryMass_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [queryPut_pins_iff hd]
  by_cases h : y i = t <;> simp [h, queryPut]

theorem sum_querySlice (μ : QueryState E B I X Y → ℝ) (hi : i ∉ P)
    (z : QueryState E B I X Y) : ∑ t, querySlice μ P i z t = queryMass μ P z := by
  classical
  simp only [querySlice_eq_sum μ hi, queryMass_eq_sum]
  exact Finset.sum_fiberwise Finset.univ (fun y : I → Y => y i) _

theorem queryMarginal_eq_div (μ : QueryState E B I X Y → ℝ) (hi : i ∉ P)
    (z : QueryState E B I X Y) (t : Y) :
    queryMarginal μ P i z t = querySlice μ P i z t / queryMass μ P z := by
  classical
  rw [queryMarginal, querySlice_eq_sum μ hi, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => queryProb_eq_div _ _ _ _

/-- Sum over the other value for the same physical endpoints. The
factor in a four-corner estimate is unchanged on normalization. -/
theorem queryMarginal_le_of_cross (hi : i ∉ P) (hz : 0 < queryMass μ P z)
    (hz' : 0 < queryMass μ P z') {a : ℝ}
    (h : ∀ t u, querySlice μ P i z t * querySlice μ P i z' u ≤
      a * (querySlice μ P i z' t * querySlice μ P i z u)) (t : Y) :
    queryMarginal μ P i z t ≤ a * queryMarginal μ P i z' t := by
  rw [queryMarginal_eq_div μ hi, queryMarginal_eq_div μ hi, ← mul_div_assoc,
    div_le_div_iff₀ hz hz', mul_assoc]
  have he := Finset.sum_le_sum (s := Finset.univ) fun u _ => h t u
  simpa only [← Finset.mul_sum, sum_querySlice μ hi] using he

end TFIMCKG
