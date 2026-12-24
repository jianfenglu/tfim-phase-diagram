module

public import TFIMCKG.OrderedFKFiniteAtomicLaw
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Complex.BigOperators

/-!
# Finite conditional queries for Appendix L.2.5

At fixed endpoints and exterior rods, sample a full interior configuration subject
to the pins, then keep only the requested coordinates. In the sibling recursion
on pp. 159–160, L5849–L5851, these coordinates become pins for later queries.
A nonempty query on impossible pins gives zero. An empty query always acts as
the identity, including on those pins.
-/

@[expose] public noncomputable section
namespace TFIMCKG

/-- Parameters, exterior values, and an interior assignment storing the pins. -/
abbrev QueryState (E B I X Y : Type*) := E × (B → X) × (I → Y)

variable {E B I X Y : Type*} [DecidableEq I]

/-- Retain only the sampled coordinates in `A`, leaving all other data unchanged. -/
def queryPut (A : Finset I) (z : QueryState E B I X Y) (y : I → Y) : QueryState E B I X Y :=
  (z.1, z.2.1, A.piecewise y z.2.2)

@[simp] theorem queryPut_empty (z : QueryState E B I X Y) (y : I → Y) :
    queryPut ∅ z y = z := by
  simp only [queryPut, Finset.piecewise_empty]

theorem queryPut_congr {A : Finset I} (z : QueryState E B I X Y) {y y' : I → Y}
    (h : ∀ i ∈ A, y i = y' i) : queryPut A z y = queryPut A z y' := by
  unfold queryPut
  rw [A.piecewise_congr h (fun _ _ => rfl : ∀ i ∉ A, z.2.2 i = z.2.2 i)]

theorem queryPut_union {A D : Finset I} (hAD : Disjoint A D) (z : QueryState E B I X Y)
    {y y' : I → Y} (h : ∀ i ∈ A, y i = y' i) :
    queryPut D (queryPut A z y) y' = queryPut (A ∪ D) z y' := by
  rw [queryPut_congr z h]
  suffices D.piecewise y' (A.piecewise y' z.2.2) = (A ∪ D).piecewise y' z.2.2 by
    simp only [queryPut, this]
  funext i
  by_cases hi : i ∈ A
  · rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.mp hAD hi),
      Finset.piecewise_eq_of_mem _ _ _ hi,
      Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_union_left _ hi)]
  · simp only [Finset.piecewise, Finset.mem_union, hi, false_or, ite_false]

/-- After a query the old pins are preserved and the new pins record the sample. -/
theorem queryPut_pins_iff {P A : Finset I} (hPA : Disjoint P A) (z : QueryState E B I X Y) (y y' : I → Y) :
    (∀ i ∈ P ∪ A, y' i = (queryPut A z y).2.2 i) ↔
      (∀ i ∈ P, y' i = z.2.2 i) ∧ (∀ i ∈ A, y' i = y i) := by
  rw [Finset.forall_mem_union]
  apply and_congr
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    simp only [queryPut, Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.mp hPA hi)]
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    simp only [queryPut, Finset.piecewise_eq_of_mem _ _ _ hi]

variable [Fintype I] [Fintype Y]

/-- Mass of the configurations matching the pins in `P` at fixed exterior data. -/
def queryMass (μ : QueryState E B I X Y → ℝ) (P : Finset I) (z : QueryState E B I X Y) : ℝ :=
  orderedMeasuredEventMass (fun y => μ (z.1, z.2.1, y)) (fun y => ∀ i ∈ P, y i = z.2.2 i)

/-- Conditional weight of a full interior sample, with value zero at zero pin mass. -/
def queryProb (μ : QueryState E B I X Y → ℝ) (P : Finset I) (z : QueryState E B I X Y)
    (y : I → Y) : ℝ :=
  orderedFKConditionalAtoms (fun y => μ (z.1, z.2.1, y)) (fun y => ∀ i ∈ P, y i = z.2.2 i) y

open scoped Classical in
theorem queryMass_eq_sum (μ : QueryState E B I X Y → ℝ) (P : Finset I)
    (z : QueryState E B I X Y) :
    queryMass μ P z = ∑ y : I → Y, if ∀ i ∈ P, y i = z.2.2 i then μ (z.1, z.2.1, y) else 0 := by
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : ∀ i ∈ P, y i = z.2.2 i <;> simp only [h, ite_false]

open scoped Classical in
theorem queryProb_eq_div (μ : QueryState E B I X Y → ℝ) (P : Finset I)
    (z : QueryState E B I X Y) (y : I → Y) :
    queryProb μ P z y =
      (if ∀ i ∈ P, y i = z.2.2 i then μ (z.1, z.2.1, y) else 0) / queryMass μ P z := by
  by_cases h : ∀ i ∈ P, y i = z.2.2 i <;>
    simp only [queryProb, orderedFKConditionalAtoms, queryMass, h, ite_false]

variable {μ : QueryState E B I X Y → ℝ} {P A : Finset I} {z : QueryState E B I X Y} {y : I → Y}

theorem queryMass_nonneg (hμ : ∀ z, 0 ≤ μ z) (P : Finset I) (z : QueryState E B I X Y) :
    0 ≤ queryMass μ P z :=
  orderedMeasuredEventMass_nonneg _ (fun _ => hμ _) _

theorem queryProb_nonneg (hμ : ∀ z, 0 ≤ μ z) (P : Finset I) (z : QueryState E B I X Y)
    (y : I → Y) : 0 ≤ queryProb μ P z y :=
  orderedFKConditionalAtoms_nonneg _ (fun _ => hμ _) _ _

theorem sum_queryProb_eq_one (h : 0 < queryMass μ P z) : ∑ y, queryProb μ P z y = 1 :=
  orderedFKConditionalAtoms_sum _ _ h

theorem queryProb_eq_zero_of_mass_eq_zero (h : queryMass μ P z = 0) (y : I → Y) :
    queryProb μ P z y = 0 := by
  rw [queryProb_eq_div, h, div_zero]

theorem sum_queryProb_le_one (hμ : ∀ z, 0 ≤ μ z) (P : Finset I) (z : QueryState E B I X Y) :
    ∑ y, queryProb μ P z y ≤ 1 := by
  rcases (queryMass_nonneg hμ P z).eq_or_lt with h | h
  · rw [Finset.sum_eq_zero (fun y _ => queryProb_eq_zero_of_mass_eq_zero h.symm y)]
    exact zero_le_one
  · exact (sum_queryProb_eq_one h).le

theorem queryProb_pins (h : queryProb μ P z y ≠ 0) : ∀ i ∈ P, y i = z.2.2 i := by
  by_contra hp
  exact h (by rw [queryProb_eq_div, ite_eq_right hp, zero_div])

theorem queryProb_weight_pos (hμ : ∀ z, 0 ≤ μ z) (h : queryProb μ P z y ≠ 0) :
    0 < μ (z.1, z.2.1, y) := by
  refine (hμ _).lt_of_ne' fun hw => h ?_
  rw [queryProb_eq_div, ite_eq_left (queryProb_pins h), hw, zero_div]

theorem queryMass_pos_of_pins (hμ : ∀ z, 0 ≤ μ z) (hp : ∀ i ∈ P, y i = z.2.2 i)
    (hw : 0 < μ (z.1, z.2.1, y)) : 0 < queryMass μ P z := by
  rw [queryMass_eq_sum]
  refine Finset.sum_pos' (fun y _ => ?_) ⟨y, Finset.mem_univ _, ?_⟩
  · split
    · exact hμ _
    · exact le_rfl
  · rw [ite_eq_left hp]
    exact hw

/-- Query `A` given the pins in `P`, as a real linear map on complex tests. -/
def queryKernel (μ : QueryState E B I X Y → ℝ) (P A : Finset I) :
    (QueryState E B I X Y → ℂ) →ₗ[ℝ] (QueryState E B I X Y → ℂ) :=
  if A = ∅ then LinearMap.id else
    { toFun := fun f z => ∑ y, (queryProb μ P z y : ℂ) * f (queryPut A z y)
      map_add' := by
        intro f g
        funext z
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r f
        funext z
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, mul_smul_comm] }

@[simp] theorem queryKernel_empty (μ : QueryState E B I X Y → ℝ) (P : Finset I) :
    queryKernel μ P ∅ = LinearMap.id := by
  rw [queryKernel, ite_eq_left rfl]

theorem queryKernel_apply (μ : QueryState E B I X Y → ℝ) (P A : Finset I) (hA : A ≠ ∅)
    (f : QueryState E B I X Y → ℂ) (z : QueryState E B I X Y) :
    queryKernel μ P A f z = ∑ y, (queryProb μ P z y : ℂ) * f (queryPut A z y) := by
  rw [queryKernel, ite_eq_right hA]
  rfl

theorem queryKernel_eq_zero_of_mass_eq_zero (hA : A ≠ ∅) (h : queryMass μ P z = 0)
    (f : QueryState E B I X Y → ℂ) : queryKernel μ P A f z = 0 := by
  rw [queryKernel_apply _ _ _ hA]
  simp only [queryProb_eq_zero_of_mass_eq_zero h, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

theorem norm_queryKernel_le_one (hμ : ∀ z, 0 ≤ μ z) (P A : Finset I)
    {f : QueryState E B I X Y → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : QueryState E B I X Y) :
    ‖queryKernel μ P A f z‖ ≤ 1 := by
  by_cases hA : A = ∅
  · rw [hA, queryKernel_empty, LinearMap.id_apply]
    exact hf z
  rw [queryKernel_apply _ _ _ hA]
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_queryProb_le_one hμ P z))
  refine Finset.sum_le_sum fun y _ => ?_
  have hy := queryProb_nonneg hμ P z y
  rw [Complex.norm_mul, Complex.norm_of_nonneg hy]
  exact mul_le_of_le_one_right hy (hf _)

/-- A sample with nonzero probability witnesses positive mass for the enlarged pins. -/
theorem queryMass_union_pos (hμ : ∀ z, 0 ≤ μ z) (hPA : Disjoint P A)
    (hy : queryProb μ P z y ≠ 0) : 0 < queryMass μ (P ∪ A) (queryPut A z y) :=
  queryMass_pos_of_pins hμ
    ((queryPut_pins_iff hPA z y y).mpr ⟨queryProb_pins hy, fun _ _ => rfl⟩)
    (queryProb_weight_pos (z := z) hμ hy)

/-- Detailed balance of two samples linked by their values on `A`.
When those values agree, both conditional denominators match exactly. -/
theorem queryProb_mul_swap (μ : QueryState E B I X Y → ℝ) (hPA : Disjoint P A)
    (z : QueryState E B I X Y) (y y' : I → Y) :
    queryProb μ P z y * queryProb μ (P ∪ A) (queryPut A z y) y' =
      queryProb μ P z y' * queryProb μ (P ∪ A) (queryPut A z y') y := by
  classical
  by_cases h : ∀ i ∈ A, y i = y' i
  · have h' : ∀ i ∈ A, y' i = y i := fun i hi => (h i hi).symm
    simp only [queryProb_eq_div, queryPut_pins_iff hPA, and_iff_left h, and_iff_left h']
    rw [div_mul_div_comm, div_mul_div_comm, queryPut_congr z h]
    exact congrArg (fun r : ℝ => r / _) (mul_comm _ _)
  · have h' : ¬∀ i ∈ A, y' i = y i := fun ha => h fun i hi => (ha i hi).symm
    simp only [queryProb_eq_div, queryPut_pins_iff hPA, h, h', and_false, ite_false,
      zero_div, mul_zero]

/-- Averaging over newly returned coordinates recovers the original conditional law. -/
theorem sum_queryProb_mul_queryProb (hμ : ∀ z, 0 ≤ μ z) (hPA : Disjoint P A)
    (z : QueryState E B I X Y) (y' : I → Y) :
    ∑ y, queryProb μ P z y * queryProb μ (P ∪ A) (queryPut A z y) y' =
      queryProb μ P z y' := by
  calc
    _ = ∑ y, queryProb μ P z y' * queryProb μ (P ∪ A) (queryPut A z y') y :=
      Finset.sum_congr rfl fun y _ => queryProb_mul_swap μ hPA z y y'
    _ = _ := by
      rw [← Finset.mul_sum]
      by_cases hy : queryProb μ P z y' = 0
      · rw [hy, zero_mul]
      rw [sum_queryProb_eq_one (queryMass_union_pos hμ hPA hy), mul_one]

/-- Sample two disjoint sets in order, keeping the first returned values pinned
during the second query. This equality holds even for impossible original pins. -/
theorem queryKernel_union (hμ : ∀ z, 0 ≤ μ z) (P A D : Finset I)
    (hAD : Disjoint A D) (hPAD : Disjoint P (A ∪ D)) :
    queryKernel μ P (A ∪ D) = (queryKernel μ P A).comp (queryKernel μ (P ∪ A) D) := by
  by_cases hA : A = ∅
  · rw [hA, Finset.empty_union, Finset.union_empty, queryKernel_empty, LinearMap.id_comp]
  by_cases hD : D = ∅
  · rw [hD, Finset.union_empty, queryKernel_empty, LinearMap.comp_id]
  have hne : A ∪ D ≠ ∅ := fun h => hA (Finset.union_eq_empty.mp h).1
  have hPA := (Finset.disjoint_union_right.mp hPAD).1
  apply LinearMap.ext
  intro f
  funext z
  rw [LinearMap.comp_apply, queryKernel_apply _ _ _ hne, queryKernel_apply _ _ _ hA]
  simp only [queryKernel_apply _ _ _ hD, Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  calc
    _ = ∑ y, ((queryProb μ P z y * queryProb μ (P ∪ A) (queryPut A z y) y' : ℝ) : ℂ) *
        f (queryPut (A ∪ D) z y') := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_queryProb_mul_queryProb hμ hPA]
    _ = _ := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : queryProb μ (P ∪ A) (queryPut A z y) y' = 0
      · rw [h, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
      have ha := ((queryPut_pins_iff hPA z y y').mp (queryProb_pins h)).2
      rw [queryPut_union hAD z (fun i hi => (ha i hi).symm)]

/-- A single returned site becomes a pin for the remaining sibling queries. -/
theorem queryKernel_insert (hμ : ∀ z, 0 ≤ μ z) (P : Finset I) (i : I) (A : Finset I)
    (hiP : i ∉ P) (hiA : i ∉ A) (hPA : Disjoint P A) :
    queryKernel μ P (insert i A) = (queryKernel μ P {i}).comp (queryKernel μ (insert i P) A) := by
  have h := queryKernel_union hμ P {i} A (Finset.disjoint_singleton_left.mpr hiA)
    (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton_right.mpr hiP, hPA⟩)
  rw [Finset.singleton_union, Finset.union_singleton] at h
  exact h

end TFIMCKG
