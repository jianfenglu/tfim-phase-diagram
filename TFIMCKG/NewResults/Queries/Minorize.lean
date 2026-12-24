module

public import TFIMCKG.NewResults.Queries.Local
import Mathlib.Basic.Complex.BigOperators

/-!
# Residual test of a dominated finite law

For the failure branch on pp. 159–160, the difference of the two
expectations has norm at most the failure probability. On impossible
pins the normalized difference need not be a unit test, so extend the
residual by zero wherever the norm bound would fail.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {E B I X Y : Type*} {δ : ℝ}

/-- Domination gives a bound on the unnormalized residual against all
complex unit tests, with the full success term subtracted. -/
theorem query_residual_bound [Fintype Y] {p q : Y → ℝ}
    (hp : ∑ t, p t = 1) (hq : ∑ t, q t = 1) (hle : ∀ t, (1-δ) * q t ≤ p t)
    {f : Y → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖(∑ t, (p t : ℂ) * f t) - (1-δ) • (∑ t, (q t : ℂ) * f t)‖ ≤ δ := by
  have he : (∑ t, (p t : ℂ) * f t) - (1-δ) • (∑ t, (q t : ℂ) * f t) =
      ∑ t, ((p t - (1-δ)*q t : ℝ) : ℂ) * f t := by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t, (p t - (1-δ)*q t) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have ht := sub_nonneg.mpr (hle t)
      rw [Complex.norm_mul, Complex.norm_of_nonneg ht]
      exact mul_le_of_le_one_right ht (hf _)
    _ = δ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hq, mul_one, sub_sub_cancel]

/-- A bounded extension determined by two test values alone. -/
def queryRemainder (δ : ℝ) (u v : ℂ) : ℂ :=
  if ‖u - (1-δ) • v‖ ≤ δ then δ⁻¹ • (u - (1-δ) • v) else 0

theorem queryRemainder_norm (hδ : 0 < δ) (u v : ℂ) : ‖queryRemainder δ u v‖ ≤ 1 := by
  unfold queryRemainder
  split
  next h =>
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_le_iff₀ hδ, mul_one]
    exact h
  next => simp

theorem queryRemainder_eq (hδ : 0 < δ) {u v : ℂ} (h : ‖u - (1-δ) • v‖ ≤ δ) :
    (1-δ) • v + δ • queryRemainder δ u v = u := by
  rw [queryRemainder, ite_eq_left h, smul_inv_smul₀ hδ.ne', add_sub_cancel]

theorem queryLocal.remainder {U : Finset B} {G F : QueryState E B I X Y → ℂ}
    (hG : queryLocal U G) (hF : queryLocal U F) (hδ : 0 < δ) :
    queryLocal U (fun z => queryRemainder δ (G z) (F z)) := by
  refine ⟨fun _ => queryRemainder_norm hδ _ _, fun z z' he hy hb => ?_⟩
  simp only [hG.2 z z' he hy hb, hF.2 z z' he hy hb]

variable [DecidableEq I] [Fintype I] [Fintype Y]
  {μ : QueryState E B I X Y → ℝ} {P D : Finset I}

/-- Exact shielding by the newly pinned shell, and pointwise comparison with
one fixed filling of that shell. The filling may depend on the endpoints.
It need only be feasible when the extended pins are feasible. -/
structure QueryMinorization (μ : QueryState E B I X Y → ℝ) (P D : Finset I)
    (H : Finset B) (i : I) (δ : ℝ) (c : E → I → Y) : Prop where
  shield : ∀ (z z' : QueryState E B I X Y), z.1 = z'.1 → z.2.2 = z'.2.2 →
    (∀ j ∈ H, z.2.1 j = z'.2.1 j) →
      queryMarginal μ (P ∪ D) i z = queryMarginal μ (P ∪ D) i z'
  compare : ∀ z, 0 < queryMass μ (P ∪ D) z →
    0 < queryMass μ (P ∪ D) (queryPut D z (c z.1)) ∧
    ∀ t, (1-δ) * queryMarginal μ (P ∪ D) i (queryPut D z (c z.1)) t ≤
      queryMarginal μ (P ∪ D) i z t

theorem queryMass_pos_of_union_pos (hμ : ∀ z, 0 ≤ μ z) (hPD : Disjoint P D)
    {z : QueryState E B I X Y} {y : I → Y}
    (h : 0 < queryMass μ (P ∪ D) (queryPut D z y)) : 0 < queryMass μ P z := by
  obtain ⟨x, hx⟩ : ∃ x, queryProb μ (P ∪ D) (queryPut D z y) x ≠ 0 := by
    by_contra! hh
    have hn := sum_queryProb_eq_one h
    simp only [hh, Finset.sum_const_zero, zero_ne_one] at hn
  exact queryMass_pos_of_pins hμ ((queryPut_pins_iff hPD z y x).mp (queryProb_pins hx)).1
    (queryProb_weight_pos (z := queryPut D z y) hμ hx)

omit [Fintype I] [Fintype Y] in
theorem queryPut_same (D : Finset I) (z : QueryState E B I X Y) (x y : I → Y) :
    queryPut D (queryPut D z x) y = queryPut D z y := by
  simp only [queryPut, Finset.piecewise_piecewise_of_subset_right (Finset.Subset.refl D)]

end TFIMCKG
