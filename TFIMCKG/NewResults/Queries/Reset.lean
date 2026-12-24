module

public import TFIMCKG.NewResults.Queries.Kernel

/-!
# Discarding internal query results

In the recursion of Appendix L.2.5 (pp. 159–160, L5849), a call returns
only its requested rods. We fill the other unpinned coordinates with a fixed
value, so tests may depend on the whole stored assignment. Empty queries
still act as the identity, including when the pins have zero mass.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {E B I X Y : Type*} [DecidableEq I]

/-- Keep the pins in `P` and fill every other interior coordinate with `y₀`. -/
def queryReset (y₀ : Y) (P : Finset I) (z : QueryState E B I X Y) : QueryState E B I X Y :=
  (z.1, z.2.1, P.piecewise z.2.2 (fun _ => y₀))

/-- Pull a test back along the reset of all unpinned coordinates. -/
def queryResetMap (y₀ : Y) (P : Finset I) :
    (QueryState E B I X Y → ℂ) →ₗ[ℝ] (QueryState E B I X Y → ℂ) :=
  LinearMap.funLeft ℝ ℂ (queryReset y₀ P)

@[simp] theorem queryResetMap_apply (y₀ : Y) (P : Finset I)
    (f : QueryState E B I X Y → ℂ) (z : QueryState E B I X Y) :
    queryResetMap y₀ P f z = f (queryReset y₀ P z) := rfl

theorem queryReset_queryReset_of_subset (y₀ : Y) {P P' : Finset I} (hPP' : P ⊆ P')
    (z : QueryState E B I X Y) :
    queryReset y₀ P (queryReset y₀ P' z) = queryReset y₀ P z := by
  simp only [queryReset, Finset.piecewise_piecewise_of_subset_left hPP']

/-- On a sample matching the pins, the reset result can be read directly
from the sampled assignment, without consulting any stored interior value. -/
theorem queryReset_queryPut (y₀ : Y) {P : Finset I} (A : Finset I)
    (z : QueryState E B I X Y) {y : I → Y} (hy : ∀ i ∈ P, y i = z.2.2 i) :
    queryReset y₀ (P ∪ A) (queryPut A z y) = queryReset y₀ (P ∪ A) (z.1, z.2.1, y) := by
  have h : ∀ i ∈ P ∪ A, A.piecewise y z.2.2 i = y i := by
    intro i hi
    by_cases hiA : i ∈ A
    · exact Finset.piecewise_eq_of_mem _ _ _ hiA
    rw [Finset.piecewise_eq_of_notMem _ _ _ hiA, hy i ((Finset.mem_union.mp hi).resolve_right hiA)]
  simp only [queryReset, queryPut, (P ∪ A).piecewise_congr h
    (fun _ _ => rfl : ∀ _ ∉ P ∪ A, y₀ = y₀)]

variable [Fintype I] [Fintype Y]

theorem queryProb_queryReset_of_subset (μ : QueryState E B I X Y → ℝ) (y₀ : Y)
    {P P' : Finset I} (hPP' : P ⊆ P') (z : QueryState E B I X Y) (y : I → Y) :
    queryProb μ P (queryReset y₀ P' z) y = queryProb μ P z y := by
  have hp : (fun a : I → Y => ∀ i ∈ P, a i = (queryReset y₀ P' z).2.2 i) =
      (fun a : I → Y => ∀ i ∈ P, a i = z.2.2 i) := by
    funext a
    refine propext (forall_congr' fun i => forall_congr' fun hi => ?_)
    simp only [queryReset, Finset.piecewise_eq_of_mem _ _ _ (hPP' hi)]
  rw [queryProb, hp]
  rfl

/-- Query `A` given `P`. A nonempty query returns only the old and new pins. -/
def resetKernel (μ : QueryState E B I X Y → ℝ) (y₀ : Y) (P A : Finset I) :
    (QueryState E B I X Y → ℂ) →ₗ[ℝ] (QueryState E B I X Y → ℂ) :=
  if A = ∅ then LinearMap.id else (queryKernel μ P A).comp (queryResetMap y₀ (P ∪ A))

@[simp] theorem resetKernel_empty (μ : QueryState E B I X Y → ℝ) (y₀ : Y) (P : Finset I) :
    resetKernel μ y₀ P ∅ = LinearMap.id := by
  rw [resetKernel, ite_eq_left rfl]

theorem resetKernel_of_ne_empty (μ : QueryState E B I X Y → ℝ) (y₀ : Y) (P A : Finset I)
    (hA : A ≠ ∅) :
    resetKernel μ y₀ P A = (queryKernel μ P A).comp (queryResetMap y₀ (P ∪ A)) := by
  rw [resetKernel, ite_eq_right hA]

theorem resetKernel_apply (μ : QueryState E B I X Y → ℝ) (y₀ : Y) (P A : Finset I)
    (hA : A ≠ ∅) (f : QueryState E B I X Y → ℂ) (z : QueryState E B I X Y) :
    resetKernel μ y₀ P A f z =
      ∑ y, (queryProb μ P z y : ℂ) * f (queryReset y₀ (P ∪ A) (queryPut A z y)) := by
  rw [resetKernel_of_ne_empty _ _ _ _ hA, LinearMap.comp_apply, queryKernel_apply _ _ _ hA]
  rfl

theorem resetKernel_apply_sample (μ : QueryState E B I X Y → ℝ) (y₀ : Y) (P A : Finset I)
    (hA : A ≠ ∅) (f : QueryState E B I X Y → ℂ) (z : QueryState E B I X Y) :
    resetKernel μ y₀ P A f z =
      ∑ y, (queryProb μ P z y : ℂ) * f (queryReset y₀ (P ∪ A) (z.1, z.2.1, y)) := by
  rw [resetKernel_apply _ _ _ _ hA]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : queryProb μ P z y = 0
  · rw [hy, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [queryReset_queryPut y₀ A z (queryProb_pins hy)]

variable {μ : QueryState E B I X Y → ℝ}

theorem norm_resetKernel_le_one (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y) (P A : Finset I)
    {f : QueryState E B I X Y → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : QueryState E B I X Y) :
    ‖resetKernel μ y₀ P A f z‖ ≤ 1 := by
  by_cases hA : A = ∅
  · rw [hA, resetKernel_empty, LinearMap.id_apply]
    exact hf z
  rw [resetKernel_of_ne_empty _ _ _ _ hA, LinearMap.comp_apply]
  exact norm_queryKernel_le_one hμ P A (fun z => hf (queryReset y₀ (P ∪ A) z)) z

theorem resetKernel_queryReset_of_subset (μ : QueryState E B I X Y → ℝ) (y₀ : Y)
    {P P' : Finset I} (A : Finset I) (hPP' : P ⊆ P') (hA : A ≠ ∅)
    (f : QueryState E B I X Y → ℂ) (z : QueryState E B I X Y) :
    resetKernel μ y₀ P A f (queryReset y₀ P' z) = resetKernel μ y₀ P A f z := by
  simp only [resetKernel_apply_sample _ _ _ _ hA, queryProb_queryReset_of_subset μ y₀ hPP']
  rfl

@[simp] theorem resetKernel_queryReset (μ : QueryState E B I X Y → ℝ) (y₀ : Y)
    (P A : Finset I) (hA : A ≠ ∅) (f : QueryState E B I X Y → ℂ) (z : QueryState E B I X Y) :
    resetKernel μ y₀ P A f (queryReset y₀ P z) = resetKernel μ y₀ P A f z :=
  resetKernel_queryReset_of_subset μ y₀ A (Finset.Subset.refl P) hA f z

theorem queryResetMap_comp_resetKernel (μ : QueryState E B I X Y → ℝ) (y₀ : Y)
    (P A : Finset I) (hA : A ≠ ∅) :
    (queryResetMap y₀ P).comp (resetKernel μ y₀ P A) = resetKernel μ y₀ P A := by
  apply LinearMap.ext
  intro f
  funext z
  exact resetKernel_queryReset μ y₀ P A hA f z

/-- An intermediate reset preserves precisely the pins of the second call. -/
theorem resetKernel_union (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y) (P A D : Finset I)
    (hAD : Disjoint A D) (hPAD : Disjoint P (A ∪ D)) :
    resetKernel μ y₀ P (A ∪ D) =
      (resetKernel μ y₀ P A).comp (resetKernel μ y₀ (P ∪ A) D) := by
  by_cases hA : A = ∅
  · rw [hA, Finset.empty_union, Finset.union_empty, resetKernel_empty, LinearMap.id_comp]
  by_cases hD : D = ∅
  · rw [hD, Finset.union_empty, resetKernel_empty, LinearMap.comp_id]
  have hne : A ∪ D ≠ ∅ := fun h => hA (Finset.union_eq_empty.mp h).1
  rw [resetKernel_of_ne_empty _ _ _ _ hne, queryKernel_union hμ P A D hAD hPAD,
    ← Finset.union_assoc, LinearMap.comp_assoc, ← resetKernel_of_ne_empty _ _ _ _ hD,
    resetKernel_of_ne_empty _ _ _ _ hA, LinearMap.comp_assoc,
    queryResetMap_comp_resetKernel _ _ _ _ hD]

theorem resetKernel_insert (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y) (P : Finset I) (i : I) (A : Finset I)
    (hiP : i ∉ P) (hiA : i ∉ A) (hPA : Disjoint P A) :
    resetKernel μ y₀ P (insert i A) =
      (resetKernel μ y₀ P {i}).comp (resetKernel μ y₀ (insert i P) A) := by
  have h := resetKernel_union hμ y₀ P {i} A (Finset.disjoint_singleton_left.mpr hiA)
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton_right.mpr hiP, hPA⟩)
  rw [Finset.singleton_union, Finset.union_singleton] at h
  exact h

/-- Restricting the returned pins of a nonempty query to a nonempty subset
gives the corresponding marginal, even when the original pins are impossible. -/
theorem resetKernel_marginal_of_subset (μ : QueryState E B I X Y → ℝ) (y₀ : Y)
    (P : Finset I) {A D : Finset I} (hA : A ≠ ∅) (hAD : A ⊆ D)
    (f : QueryState E B I X Y → ℂ) :
    resetKernel μ y₀ P D (queryResetMap y₀ (P ∪ A) f) = resetKernel μ y₀ P A f := by
  have hD := ((Finset.nonempty_iff_ne_empty.mpr hA).mono hAD).ne_empty
  funext z
  simp only [resetKernel_apply_sample _ _ _ _ hD, resetKernel_apply_sample _ _ _ _ hA,
    queryResetMap_apply, queryReset_queryReset_of_subset y₀ (Finset.union_subset_union_right hAD)]

/-- Draw the children `D`, then the center `i`, discarding the internal draws.
The result is the original center law, also for an empty child set. -/
theorem resetKernel_marginal (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y) (P D : Finset I) (i : I)
    (hPD : Disjoint P D) (hiP : i ∉ P) (hiD : i ∉ D) (f : QueryState E B I X Y → ℂ) :
    resetKernel μ y₀ P D
        (resetKernel μ y₀ (P ∪ D) {i} (queryResetMap y₀ (insert i P) f)) =
      resetKernel μ y₀ P {i} f := by
  have h := resetKernel_union hμ y₀ P D {i} (Finset.disjoint_singleton_right.mpr hiD)
    (Finset.disjoint_union_right.mpr ⟨hPD, Finset.disjoint_singleton_right.mpr hiP⟩)
  rw [← LinearMap.comp_apply, ← h, ← Finset.union_singleton]
  exact resetKernel_marginal_of_subset μ y₀ P (Finset.singleton_ne_empty i)
    Finset.subset_union_right f

end TFIMCKG
