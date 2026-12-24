module

public import TFIMCKG.NewResults.Queries.Kernel
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Local tests of a finite conditional law

In Appendix L.2.5 the same exterior addresses have to work at all endpoint
entries. Only the dependence on the exterior is restricted. The free argument
may also record values already returned by sibling calls.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {E B I X Y : Type*}

/-- A unit test which can read the exterior assignment only on `U`. -/
def queryLocal (U : Finset B) (f : QueryState E B I X Y → ℂ) : Prop :=
  (∀ z, ‖f z‖ ≤ 1) ∧
  ∀ (z z' : QueryState E B I X Y), z.1 = z'.1 → z.2.2 = z'.2.2 →
    (∀ j ∈ U, z.2.1 j = z'.2.1 j) → f z = f z'

theorem queryLocal_univ [Fintype B] {f : QueryState E B I X Y → ℂ}
    (hf : ∀ z, ‖f z‖ ≤ 1) : queryLocal Finset.univ f := by
  refine ⟨hf, fun z z' he hy hb => congrArg f ?_⟩
  exact Prod.ext he (Prod.ext (funext fun j => hb j (Finset.mem_univ _)) hy)

variable [DecidableEq I] [Fintype I] [Fintype Y] {μ : QueryState E B I X Y → ℝ}
  {P : Finset I} {z z' : QueryState E B I X Y}

theorem queryMass_congr (μ : QueryState E B I X Y → ℝ)
    (he : z.1 = z'.1) (hb : z.2.1 = z'.2.1) (hp : ∀ j ∈ P, z.2.2 j = z'.2.2 j) :
    queryMass μ P z = queryMass μ P z' := by
  simp only [queryMass_eq_sum, he, hb]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : (∀ j ∈ P, y j = z.2.2 j) ↔ (∀ j ∈ P, y j = z'.2.2 j) :=
    forall_congr' fun j => forall_congr' fun hj => by rw [hp j hj]
  by_cases a : ∀ j ∈ P, y j = z.2.2 j
  · rw [ite_eq_left a, ite_eq_left (h.mp a)]
  rw [ite_eq_right a, ite_eq_right (mt h.mpr a)]

theorem queryProb_congr (μ : QueryState E B I X Y → ℝ)
    (he : z.1 = z'.1) (hb : z.2.1 = z'.2.1) (hp : ∀ j ∈ P, z.2.2 j = z'.2.2 j)
    (y : I → Y) : queryProb μ P z y = queryProb μ P z' y := by
  have h : (∀ j ∈ P, y j = z.2.2 j) ↔ (∀ j ∈ P, y j = z'.2.2 j) :=
    forall_congr' fun j => forall_congr' fun hj => by rw [hp j hj]
  rw [queryProb_eq_div, queryProb_eq_div, queryMass_congr μ he hb hp, he, hb]
  by_cases a : ∀ j ∈ P, y j = z.2.2 j
  · rw [ite_eq_left a, ite_eq_left (h.mp a)]
  rw [ite_eq_right a, ite_eq_right (mt h.mpr a)]

open scoped Classical in
/-- Single-site marginal, with the zero law on impossible pins. -/
def queryMarginal (μ : QueryState E B I X Y → ℝ) (P : Finset I)
    (i : I) (z : QueryState E B I X Y) (t : Y) : ℝ :=
  ∑ y : I → Y with y i = t, queryProb μ P z y

theorem queryMarginal_congr (μ : QueryState E B I X Y → ℝ)
    (he : z.1 = z'.1) (hb : z.2.1 = z'.2.1) (hp : ∀ j ∈ P, z.2.2 j = z'.2.2 j)
    (i : I) : queryMarginal μ P i z = queryMarginal μ P i z' := by
  funext t
  exact Finset.sum_congr rfl fun y _ => queryProb_congr μ he hb hp y

theorem queryMarginal_nonneg (hμ : ∀ z, 0 ≤ μ z) (P : Finset I)
    (i : I) (z : QueryState E B I X Y) (t : Y) : 0 ≤ queryMarginal μ P i z t :=
  Finset.sum_nonneg fun y _ => queryProb_nonneg hμ P z y

theorem queryMarginal_of_mass_eq_zero (h : queryMass μ P z = 0) (i : I) (t : Y) :
    queryMarginal μ P i z t = 0 :=
  Finset.sum_eq_zero fun y _ => queryProb_eq_zero_of_mass_eq_zero h y

theorem sum_queryMarginal (μ : QueryState E B I X Y → ℝ) (P : Finset I)
    (i : I) (z : QueryState E B I X Y) :
    ∑ t, queryMarginal μ P i z t = ∑ y, queryProb μ P z y := by
  classical
  exact Finset.sum_fiberwise Finset.univ (fun y : I → Y => y i) _

theorem sum_queryMarginal_eq_one (h : 0 < queryMass μ P z) (i : I) :
    ∑ t, queryMarginal μ P i z t = 1 := by
  rw [sum_queryMarginal, sum_queryProb_eq_one h]

theorem sum_queryMarginal_mul (μ : QueryState E B I X Y → ℝ) (P : Finset I)
    (i : I) (z : QueryState E B I X Y) (f : Y → ℂ) :
    (∑ t, (queryMarginal μ P i z t : ℂ) * f t) =
      ∑ y, (queryProb μ P z y : ℂ) * f (y i) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun y : I → Y => y i)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [queryMarginal, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]

end TFIMCKG
