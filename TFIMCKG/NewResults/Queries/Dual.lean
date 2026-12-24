module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
# Local query bounds for real linear observables

A finite argument for the estimate used on pp. 159–160, L5842–L5865.
A one-site decomposition contracts the excess in a norm bound. Pinning each
returned site lets us compose the estimates without charging that excess again.
Only scalar bounds pass to the limit, so no topology on the test space is needed.
-/

public section
namespace TFIMCKG

variable {I B Ω H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The norm bound for a test using the boundary addresses in `U`. -/
@[expose] def queryControl (Local : Finset B → (Ω → ℂ) → Prop) (a R E : ℝ)
    (T : (Ω → ℂ) →ₗ[ℝ] H) : Prop :=
  ∀ U f, Local U f → ‖T f‖ ≤ R * Real.exp (a * U.card) + E

/-- Local rules for a family of queries with pin set `P`. The child set, address
budget and mixture coefficient can depend on the pin set and the requested site,
but must be chosen uniformly over the tests. -/
structure QueryDecomposition [DecidableEq I] [Fintype B] (Local : Finset B → (Ω → ℂ) → Prop)
    (K : Finset I → Finset I → (Ω → ℂ) →ₗ[ℝ] (Ω → ℂ)) (a : ℝ) (w : I → ℝ) : Prop where
  empty : ∀ P, K P ∅ = LinearMap.id
  insert : ∀ (P : Finset I) (i : I) (A : Finset I), i ∉ P → i ∉ A → Disjoint P A →
    K P (insert i A) = (K P {i}).comp (K (insert i P) A)
  crude : ∀ (P : Finset I) (i : I), i ∉ P → ∀ U f, Local U f → Local Finset.univ (K P {i} f)
  split : ∀ (P : Finset I) (i : I), i ∉ P →
    ∃ (D : Finset I) (ℓ : ℕ) (δ : ℝ), Disjoint P D ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
      Real.exp (a * ℓ) * (1 - δ + δ * ∏ j ∈ D, w j) ≤ w i ∧
      Real.exp (a * ℓ) * δ * (∏ j ∈ D, w j) ≤ w i / 2 ∧
      ∀ U f, Local U f → ∃ (U' : Finset B) (f₀ f₁ : Ω → ℂ),
        U'.card ≤ U.card + ℓ ∧ Local U' f₀ ∧ Local U' f₁ ∧
        K P {i} f = (1 - δ) • f₀ + δ • K P D f₁

/- The base cost and the excess obey separate bounds. The two copies of
the additive error have coefficients adding up to one. -/
private theorem query_split_norm_le {u v : H} {R E x y z p w c δ : ℝ}
    (hR : 0 ≤ R) (hx : 0 ≤ x) (hp : 0 ≤ p) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hy : y ≤ x * z) (hcost : z * (1 - δ + δ * p) ≤ w) (hhalf : z * δ * p ≤ w / 2)
    (hu : ‖u‖ ≤ R * y + E) (hv : ‖v‖ ≤ R * p * (1 + c) * y + E) :
    ‖(1 - δ) • u + δ • v‖ ≤ R * w * (1 + c / 2) * x + E := by
  have hd := sub_nonneg.mpr hδ'
  have hRc := mul_nonneg (mul_nonneg hR hp) (add_nonneg zero_le_one hc)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hd, Real.norm_of_nonneg hδ]
  calc
    _ ≤ (1 - δ) * (R * (x * z) + E) + δ * (R * p * (1 + c) * (x * z) + E) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (hu.trans (add_le_add_left
          (mul_le_mul_of_nonneg_left hy hR) E)) hd)
        (mul_le_mul_of_nonneg_left (hv.trans (add_le_add_left
          (mul_le_mul_of_nonneg_left hy hRc) E)) hδ)
    _ = R * x * (z * (1 - δ + δ * p) + z * δ * p * c) + E := by ring
    _ ≤ R * x * (w + w / 2 * c) + E := add_le_add_left
      (mul_le_mul_of_nonneg_left (add_le_add hcost (mul_le_mul_of_nonneg_right hhalf hc))
        (mul_nonneg hR hx)) E
    _ = _ := by ring

variable {Local : Finset B → (Ω → ℂ) → Prop} {a R E : ℝ}

private theorem queryControl.of_geometric {T : (Ω → ℂ) →ₗ[ℝ] H} {C : ℝ}
    (h : ∀ n : ℕ, queryControl Local a (R * (1 + C * (1 / 2) ^ n)) E T) :
    queryControl Local a R E T := by
  intro U f hf
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) zero_le_two) one_half_lt_one
  have hlim := ((((hpow.const_mul C).const_add 1).const_mul R).mul_const
    (Real.exp (a * U.card))).add_const E
  simpa only [mul_zero, add_zero, mul_one] using
    ge_of_tendsto' hlim (fun n => h n U f hf)

variable [DecidableEq I] [Fintype B]
  {K : Finset I → Finset I → (Ω → ℂ) →ₗ[ℝ] (Ω → ℂ)} {w : I → ℝ}

private theorem QueryDecomposition.crude_control (h : QueryDecomposition Local K a w)
    (ha : 0 ≤ a) (hw : ∀ i, 1 ≤ w i) (P : Finset I) (i : I) (hi : i ∉ P)
    (hR : 0 ≤ R) (T : (Ω → ℂ) →ₗ[ℝ] H) (hT : queryControl Local a R E T) :
    queryControl Local a (R * w i * (1 + Real.exp (a * Fintype.card B))) E
      (T.comp (K P {i})) := by
  intro U f hf
  have ht := hT _ _ (h.crude P i hi U f hf)
  rw [Finset.card_univ] at ht
  have hRw := le_mul_of_one_le_right hR (hw i)
  have hexp := (Real.exp_pos (a * Fintype.card B)).le
  refine ht.trans (add_le_add_left ?_ E)
  refine (mul_le_mul hRw (le_add_of_nonneg_left zero_le_one) hexp (hR.trans hRw)).trans ?_
  exact le_mul_of_one_le_right (mul_nonneg (hR.trans hRw) (add_nonneg zero_le_one hexp))
    (Real.one_le_exp (mul_nonneg ha (Nat.cast_nonneg _)))

private theorem QueryDecomposition.split_control (h : QueryDecomposition Local K a w)
    (ha : 0 ≤ a) (hw : ∀ i, 1 ≤ w i) (P : Finset I) (i : I) (hi : i ∉ P)
    (hR : 0 ≤ R) (T : (Ω → ℂ) →ₗ[ℝ] H) (hT : queryControl Local a R E T)
    {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ D, Disjoint P D →
      queryControl Local a (R * (∏ j ∈ D, w j) * (1 + c)) E (T.comp (K P D))) :
    queryControl Local a (R * w i * (1 + c / 2)) E (T.comp (K P {i})) := by
  obtain ⟨D, ℓ, δ, hPD, hδ, hδ', hcost, hhalf, hs⟩ := h.split P i hi
  intro U f hf
  obtain ⟨U', f₀, f₁, hcard, hf₀, hf₁, heq⟩ := hs U f hf
  have hy : Real.exp (a * U'.card) ≤ Real.exp (a * U.card) * Real.exp (a * ℓ) := by
    rw [← Real.exp_add, ← mul_add, ← Nat.cast_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) ha)
  have hp : 0 ≤ ∏ j ∈ D, w j :=
    Finset.prod_nonneg fun j _ => zero_le_one.trans (hw j)
  rw [LinearMap.comp_apply, heq, map_add, map_smul, map_smul]
  exact query_split_norm_le hR (Real.exp_pos _).le hp hc hδ hδ' hy hcost hhalf
    (hT U' f₀ hf₀) (hD D hPD U' f₁ hf₁)

/-- Querying a set of unpinned sites multiplies the leading coefficient by
the product of the site weights and leaves the additive error unchanged.
The observable need only be real linear. -/
theorem QueryDecomposition.queryControl_comp [Fintype I] (h : QueryDecomposition Local K a w)
    (ha : 0 ≤ a) (hw : ∀ i, 1 ≤ w i) (P A : Finset I) (hPA : Disjoint P A)
    (R E : ℝ) (hR : 0 ≤ R) (hE : 0 ≤ E) (T : (Ω → ℂ) →ₗ[ℝ] H)
    (hT : queryControl Local a R E T) :
    queryControl Local a (R * ∏ i ∈ A, w i) E (T.comp (K P A)) := by
  revert A hPA R E hR hE T hT
  refine P.strongDownwardInductionOn ?_ (Finset.card_le_univ P)
  intro P pinned _
  let Good (c : ℝ) (A : Finset I) : Prop :=
    ∀ (R E : ℝ), 0 ≤ R → 0 ≤ E → ∀ (T : (Ω → ℂ) →ₗ[ℝ] H), queryControl Local a R E T →
      queryControl Local a (R * (∏ j ∈ A, w j) * (1 + c)) E (T.comp (K P A))
  -- Charge the excess only at the first site. The other sites have a larger pin set.
  have extend (c : ℝ) (hc : 0 ≤ c) (first : ∀ i, i ∉ P → Good c {i}) :
      ∀ A, Disjoint P A → Good c A := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _ R E hR _ T hT
      rw [Finset.prod_empty, mul_one, h.empty, LinearMap.comp_id]
      intro U f hf
      exact (hT U f hf).trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hR (le_add_of_nonneg_right hc)) (Real.exp_pos _).le) E)
    | @insert i A hi _ =>
      intro hPA R E hR hE T hT
      obtain ⟨hiP, hPA⟩ := Finset.disjoint_insert_right.mp hPA
      have hs := first i hiP R E hR hE T hT
      rw [Finset.prod_singleton] at hs
      have hR' := mul_nonneg (mul_nonneg hR (zero_le_one.trans (hw i)))
        (add_nonneg zero_le_one hc)
      rw [h.insert P i A hiP hi hPA, Finset.prod_insert hi, ← LinearMap.comp_assoc,
        ← mul_assoc R (w i), mul_right_comm (R * w i)]
      exact pinned (Finset.card_le_univ _) (Finset.ssubset_insert hiP)
        A (Finset.disjoint_insert_left.mpr ⟨hi, hPA⟩) _ E hR' hE _ hs
  -- Iterating the local rule halves the excess at the original pin set.
  let C := Real.exp (a * Fintype.card B)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hall : ∀ n : ℕ, ∀ A, Disjoint P A → Good (C * (1 / 2) ^ n) A := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, mul_one]
      apply extend _ hC
      intro i hi R E hR _ T hT
      rw [Finset.prod_singleton]
      exact h.crude_control ha hw P i hi hR T hT
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_one_div]
      have hc := mul_nonneg hC (pow_nonneg (div_nonneg zero_le_one zero_le_two) n)
      apply extend _ (div_nonneg hc zero_le_two)
      intro i hi R E hR hE T hT
      rw [Finset.prod_singleton]
      exact h.split_control ha hw P i hi hR T hT hc
        (fun D hPD => ih D hPD R E hR hE T hT)
  intro A hPA R E hR hE T hT
  exact queryControl.of_geometric (C := C) fun n => hall n A hPA R E hR hE T hT

end TFIMCKG
