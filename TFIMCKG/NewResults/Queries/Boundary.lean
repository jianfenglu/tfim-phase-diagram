module

public import TFIMCKG.NewResults.Queries.Residual
public import TFIMCKG.NewResults.Queries.Geometry
public import TFIMCKG.NewResults.Queries.Dual
public import TFIMCKG.NewResults.Queries.Budget

/-!
# From single-site estimates to a bound for a whole inner ring

The pin set and position determine the child sites and the exterior contacts.
Both are chosen before the endpoint data or observations are known.
This gives the finite norm inequality needed at L5859–5865.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L r t : ℕ} {b : Boundary} {o : Site L} {S B : Finset (Site L)}
  {E X Y : Type*} [Fintype Y] {δ : ℝ}

/-- The estimates to be obtained by shielding and a four-corner comparison
on one ball. Every pin set is allowed, even a partial shell of previous queries. -/
def QueryShellControl (b : Boundary) (S B : Finset (Site L)) (t : ℕ) (δ : ℝ)
    (μ : QueryState E ↥B ↥S X Y → ℝ) : Prop :=
  ∀ P : Finset ↥S, ∀ i : ↥S, i ∉ P → ∃ c : E → ↥S → Y,
    QueryMinorization μ P (queryChildren b t S P i) (queryContacts b t B i.val) i δ c

variable {μ : QueryState E ↥(rodBoxRing b o r) ↥S X Y → ℝ}

/-- Clipping at a free edge or periodic identification can only reduce the
two address budgets. No positive lower bound on the mass of invalid pins is used. -/
theorem QueryShellControl.decomposition (h : QueryShellControl b S (rodBoxRing b o r) t δ μ)
    (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y) (ht : 1 ≤ t) (hδ : 0 < δ)
    (hsmall : δ ≤ 1 / (16 * (queryDegree t : ℝ))) :
    QueryDecomposition queryLocal (resetKernel μ y₀) (queryRate (queryDegree t))
      (fun i => queryWeight (queryDegree t) t (r - rodBoxDistance b o i.val)) := by
  have hd := one_le_queryDegree t
  have hδ' : δ ≤ 1 := by
    have hd' : (1 : ℝ) ≤ queryDegree t := by exact_mod_cast hd
    exact hsmall.trans (div_le_self zero_le_one (by linarith))
  refine ⟨resetKernel_empty μ y₀, resetKernel_insert hμ y₀, ?_, ?_⟩
  · intro P i _ U f hf
    exact queryLocal_univ (norm_resetKernel_le_one hμ y₀ P {i} hf.1)
  intro P i hiP
  obtain ⟨c,hc⟩ := h P i hiP
  let D := queryChildren b t S P i
  let H := queryContacts b t (rodBoxRing b o r) i.val
  have hPD := disjoint_queryChildren b t S P i
  have hiD := self_notMem_queryChildren b ht S P i
  have hbudget := query_budget hd ht hδ.le hsmall D
    (fun j => r - rodBoxDistance b o j.val) (card_queryChildren_le b t S P i)
    (queryChildren_shift b t S P i o r) (card_queryContacts_le b t _ i.val)
    (sub_rodBoxDistance_le_of_queryContacts b t i.val o r)
  refine ⟨D,H.card,δ,hPD,hδ.le,hδ',hbudget.1,hbudget.2,?_⟩
  intro U f hf
  obtain ⟨f₀,f₁,h₀,h₁,he⟩ := hc.split hμ y₀ hPD hiP hiD hδ hf
  exact ⟨U ∪ H,f₀,f₁,Finset.card_union_le _ _,h₀,h₁,he⟩

/-- Passing a unit test of deep sites through the positive conditional law
costs an arbitrarily small exponential per requested site for sufficiently
large separation. The additive error is unchanged. -/
theorem QueryShellControl.transfer {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : QueryShellControl b S (rodBoxRing b o r) t δ μ)
    (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y) (ht : 1 ≤ t) (hδ : 0 < δ)
    (hsmall : δ ≤ 1 / (16 * (queryDegree t : ℝ)))
    {w : ℕ} {ε R D : ℝ} (hw : ∀ k ≥ w, queryWeight (queryDegree t) t k ≤ Real.exp ε)
    (A : Finset ↥S) (hA : ∀ i ∈ A, w ≤ r - rodBoxDistance b o i.val)
    (hR : 0 ≤ R) (hD : 0 ≤ D)
    (T : (QueryState E ↥(rodBoxRing b o r) ↥S X Y → ℂ) →ₗ[ℝ] V)
    (hT : queryControl queryLocal (queryRate (queryDegree t)) R D T)
    (f : QueryState E ↥(rodBoxRing b o r) ↥S X Y → ℂ) (hf : queryLocal ∅ f) :
    ‖T (resetKernel μ y₀ ∅ A f)‖ ≤ R * Real.exp (ε * A.card) + D := by
  have hcomp := (h.decomposition hμ y₀ ht hδ hsmall).queryControl_comp
    (queryRate_pos (one_le_queryDegree t)).le (fun _ => one_le_queryWeight _ _ _)
    ∅ A (by simp) R D hR hD T hT ∅ f hf
  simp only [LinearMap.comp_apply, Finset.card_empty, Nat.cast_zero, mul_zero, Real.exp_zero,
    mul_one] at hcomp
  refine hcomp.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hR) D)
  rw [mul_comm ε, Real.exp_nat_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans (one_le_queryWeight _ _ _))
    (fun i hi => hw _ (hA i hi))

end TFIMCKG
