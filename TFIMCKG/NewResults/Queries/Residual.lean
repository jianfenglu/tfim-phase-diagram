module

public import TFIMCKG.NewResults.Queries.Minorize
public import TFIMCKG.NewResults.Queries.Reset
import Mathlib.Basic.Complex.BigOperators

/-!
# Returning only the center on a failed local call

For the conditional law in Appendix L.2.5, an auxiliary shell is sampled
without pinning the pending center. Only the center value is ultimately
returned. The two local tests below use the same exterior addresses for
all parameters, previous answers and possible boundary assignments.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {E B I X Y : Type*} [DecidableEq I]
  {P D : Finset I} {i : I} {H U : Finset B} {δ : ℝ}

/-- The state visible to the caller after the requested value is returned. -/
def queryAnswer (y₀ : Y) (P : Finset I) (i : I) (z : QueryState E B I X Y) (t : Y) :
    QueryState E B I X Y :=
  queryReset y₀ (insert i P) (queryPut {i} z (fun _ => t))

theorem queryAnswer_put (y₀ : Y) (hPD : Disjoint P D) (hiD : i ∉ D)
    (z : QueryState E B I X Y) (y : I → Y) (t : Y) :
    queryAnswer y₀ P i (queryPut D z y) t = queryAnswer y₀ P i z t := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  by_cases hj : j ∈ insert i P
  · have h : j ∉ D := by
      rcases Finset.mem_insert.mp hj with rfl | hp
      · exact hiD
      · exact Finset.disjoint_left.mp hPD hp
    simp only [queryAnswer, queryReset, queryPut, Finset.piecewise, h, ite_false]
  simp only [queryAnswer, queryReset, Finset.piecewise_eq_of_notMem _ _ _ hj]

theorem queryReset_put_twice (y₀ : Y) (P D : Finset I)
    (z : QueryState E B I X Y) (x y : I → Y) :
    queryPut D (queryReset y₀ (P ∪ D) (queryPut D z x)) y =
      queryReset y₀ (P ∪ D) (queryPut D z y) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  by_cases hj : j ∈ D
  · simp only [queryReset, queryPut, Finset.piecewise_eq_of_mem _ _ _ hj,
      Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_union_right P hj)]
  simp only [queryReset, queryPut, Finset.piecewise, hj, ite_false]

variable [Fintype I] [Fintype Y]
  {μ : QueryState E B I X Y → ℝ} {c : E → I → Y}
  {f : QueryState E B I X Y → ℂ}

/-- Query after pinning the shell, and forget its values in the return state. -/
def queryCenter (μ : QueryState E B I X Y → ℝ) (y₀ : Y) (P D : Finset I) (i : I)
    (f : QueryState E B I X Y → ℂ) : QueryState E B I X Y → ℂ :=
  resetKernel μ y₀ (P ∪ D) {i} (queryResetMap y₀ (insert i P) f)

theorem queryCenter_eq_sum (μ : QueryState E B I X Y → ℝ) (y₀ : Y) (P D : Finset I)
    (i : I) (f : QueryState E B I X Y → ℂ) (z : QueryState E B I X Y) :
    queryCenter μ y₀ P D i f z =
      ∑ t, (queryMarginal μ (P ∪ D) i z t : ℂ) * f (queryAnswer y₀ P i z t) := by
  have hsub : insert i P ⊆ P ∪ D ∪ {i} := by
    rw [Finset.union_singleton]
    exact Finset.insert_subset_insert i Finset.subset_union_left
  rw [queryCenter, resetKernel_apply _ _ _ _ (Finset.singleton_ne_empty i),
    sum_queryMarginal_mul _ _ _ _ (fun t => f (queryAnswer y₀ P i z t))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [queryResetMap_apply, queryReset_queryReset_of_subset y₀ hsub, queryAnswer]
  have h : ∀ j ∈ ({i} : Finset I), y j = y i := by simp
  rw [queryPut_congr (y' := fun _ => y i) z h]

theorem QueryMinorization.center_local [DecidableEq B] (h : QueryMinorization μ P D H i δ c)
    (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y) (hf : queryLocal U f) :
    queryLocal (U ∪ H) (queryCenter μ y₀ P D i f) := by
  refine ⟨norm_resetKernel_le_one hμ y₀ _ _ (fun _ => hf.1 _) , ?_⟩
  intro z z' he hy hb
  rw [queryCenter_eq_sum, queryCenter_eq_sum,
    h.shield z z' he hy (fun j hj => hb j (Finset.mem_union_right _ hj))]
  refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (hf.2 _ _ he ?_ ?_)
  · simp only [queryAnswer, queryReset, queryPut, hy]
  · exact fun j hj => hb j (Finset.mem_union_left _ hj)

omit [Fintype I] [Fintype Y] in
theorem queryLocal.fill (hf : queryLocal U f) (D : Finset I) (c : E → I → Y) :
    queryLocal U (fun z => f (queryPut D z (c z.1))) := by
  refine ⟨fun z => hf.1 _, ?_⟩
  intro z z' he hy hb
  exact hf.2 _ _ he (by simp only [queryPut, he, hy]) hb

theorem QueryMinorization.center_difference (h : QueryMinorization μ P D H i δ c)
    (y₀ : Y) (hPD : Disjoint P D) (hiD : i ∉ D) (hf : queryLocal U f)
    (z : QueryState E B I X Y) (hz : 0 < queryMass μ (P ∪ D) z) :
    ‖queryCenter μ y₀ P D i f z -
      (1-δ) • queryCenter μ y₀ P D i f (queryPut D z (c z.1))‖ ≤ δ := by
  obtain ⟨hz',hle⟩ := h.compare z hz
  simp only [queryCenter_eq_sum, queryAnswer_put y₀ hPD hiD]
  exact query_residual_bound (sum_queryMarginal_eq_one hz i)
    (sum_queryMarginal_eq_one hz' i) hle (fun _ => hf.1 _)

private theorem resetKernel_split_nonempty (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y)
    (hPD : Disjoint P D) (hD : D ≠ ∅) (hδ : 0 < δ)
    (G F : QueryState E B I X Y → ℂ)
    (hstable : ∀ z y, F (queryReset y₀ (P ∪ D) (queryPut D z y)) = F z)
    (hzero : ∀ z, queryMass μ P z = 0 → F z = 0)
    (hdiff : ∀ z, 0 < queryMass μ (P ∪ D) z → ‖G z - (1-δ) • F z‖ ≤ δ) :
    resetKernel μ y₀ P D G =
      (1-δ) • F + δ • resetKernel μ y₀ P D (fun z => queryRemainder δ (G z) (F z)) := by
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, resetKernel_apply _ _ _ _ hD]
  rcases (queryMass_nonneg hμ P z).eq_or_lt with hz | hz
  · simp only [hzero z hz.symm, queryProb_eq_zero_of_mass_eq_zero hz.symm,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, smul_zero, add_zero]
  have hconst : (1-δ) • F z = ∑ y, (queryProb μ P z y : ℂ) * ((1-δ) • F z) := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_queryProb_eq_one hz, Complex.ofReal_one,
      one_mul]
  rw [hconst, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : queryProb μ P z y = 0
  · simp only [hy, Complex.ofReal_zero, zero_mul, smul_zero, add_zero]
  have hp := queryMass_union_pos hμ hPD hy
  let u := queryReset y₀ (P ∪ D) (queryPut D z y)
  have hu : 0 < queryMass μ (P ∪ D) u := by
    have eq : queryMass μ (P ∪ D) u = queryMass μ (P ∪ D) (queryPut D z y) := by
      refine queryMass_congr μ rfl rfl fun j hj => ?_
      simp only [u, queryReset, Finset.piecewise_eq_of_mem _ _ _ hj]
    exact eq.symm ▸ hp
  rw [← hstable z y, ← mul_smul_comm, ← mul_add, queryRemainder_eq hδ (hdiff u hu)]

/-- One query has an exact success/failure decomposition. Only the geometry
of the shell and its exterior contacts enters the two sets of addresses. -/
theorem QueryMinorization.split [DecidableEq B] (h : QueryMinorization μ P D H i δ c)
    (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y) (hPD : Disjoint P D) (hiP : i ∉ P)
    (hiD : i ∉ D) (hδ : 0 < δ) (hf : queryLocal U f) :
    ∃ f₀ f₁ : QueryState E B I X Y → ℂ, queryLocal (U ∪ H) f₀ ∧ queryLocal (U ∪ H) f₁ ∧
      resetKernel μ y₀ P {i} f = (1-δ) • f₀ + δ • resetKernel μ y₀ P D f₁ := by
  let G := queryCenter μ y₀ P D i f
  let F := fun z => G (queryPut D z (c z.1))
  have hG := h.center_local hμ y₀ hf
  have hF : queryLocal (U ∪ H) F := hG.fill D c
  rw [← resetKernel_marginal hμ y₀ P D i hPD hiP hiD f]
  by_cases hD : D = ∅
  · refine ⟨G,G,hG,hG,?_⟩
    change resetKernel μ y₀ P D G = _
    rw [hD, resetKernel_empty, LinearMap.id_apply,
      ← add_smul, sub_add_cancel, one_smul]
  refine ⟨F,_,hF,hG.remainder hF hδ,resetKernel_split_nonempty hμ y₀ hPD hD hδ G F ?_ ?_
    (h.center_difference y₀ hPD hiD hf)⟩
  · intro z y
    change G (queryPut D (queryReset y₀ (P ∪ D) (queryPut D z y)) (c z.1)) =
      G (queryPut D z (c z.1))
    rw [queryReset_put_twice]
    exact resetKernel_queryReset μ y₀ _ _ (Finset.singleton_ne_empty i) _ _
  · intro z hz
    have hzero : queryMass μ (P ∪ D) (queryPut D z (c z.1)) = 0 :=
      (queryMass_nonneg hμ _ _).eq_or_lt.resolve_right
        (fun hp => (queryMass_pos_of_union_pos hμ hPD hp).ne' hz) |>.symm
    simp only [F, G, queryCenter_eq_sum, queryMarginal_of_mass_eq_zero hzero,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

end TFIMCKG
