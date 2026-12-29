module
public import TFIMCKG.OrderedFKPinSetMonotone
public import TFIMCKG.OrderedFKMeshCorridorRates

/-! The plus constraint on complete rods costs at most `log 2 + 2g` per
rod in log partition function, uniformly over all Trotter meshes.
Opening all temporal edges of those rods leaves at most one cluster to
color per rod. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

theorem orderedFKPinSetRaw_eq_free_mul (s d : E → V) (J : E → ℝ) (P : Set V)
    (a : E → Bool) :
    orderedFKPinSetRaw s d J P a =
      fkFreeBondMarginal s d J a * orderedFKAllTrueColorProbability s d a P := by
  rw [orderedFKPinSetRaw_eq_pinned, orderedFKAllTrue_weight]
  simp

theorem orderedFKPinSetRaw_empty (s d : E → V) (J : E → ℝ) (a : E → Bool) :
    orderedFKPinSetRaw s d J ∅ a = fkFreeBondMarginal s d J a := by
  rw [orderedFKPinSetRaw_eq_free_mul]
  have : IsEmpty (OrderedFKHitCluster s d a ∅) := by
    constructor
    rintro ⟨_, x, hx, _⟩
    exact hx
  simp [orderedFKAllTrueColorProbability]

theorem orderedFKPinSetMean_empty (s d : E → V) (J : E → ℝ) (f : (E → Bool) → ℝ) :
    orderedFKPinSetMean s d J ∅ f = fkFreeAverage s d J f := by
  simp [orderedFKPinSetMean, orderedFKPinSetRaw_empty, fkFreeAverage, fkFreePartition]

omit [Fintype V] in
theorem orderedFKPinSetRaw_nonneg (s d : E → V) (J : E → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (P : Set V) (a : E → Bool) : 0 ≤ orderedFKPinSetRaw s d J P a :=
  mul_nonneg (by positivity) (fkBondWeight_nonneg J hJ a)

def orderedFKPinSetPartition (s d : E → V) (J : E → ℝ) (P : Set V) : ℝ :=
  ∑ a, orderedFKPinSetRaw s d J P a

theorem orderedFKPinSetPartition_empty (s d : E → V) (J : E → ℝ) :
    orderedFKPinSetPartition s d J ∅ = fkFreePartition s d J := by
  simp [orderedFKPinSetPartition, orderedFKPinSetRaw_empty, fkFreePartition]

omit [Fintype V] in
theorem orderedFKPinSetRaw_sum_pos (s d : E → V) (J : E → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (P : Set V) : 0 < orderedFKPinSetPartition s d J P := by
  let a : E → Bool := fun _ => false
  have ha : 0 < orderedFKPinSetRaw s d J P a := by
    unfold orderedFKPinSetRaw
    exact mul_pos (by positivity) (Finset.prod_pos fun i _ => Real.exp_pos _)
  exact ha.trans_le (Finset.single_le_sum (fun b _ => orderedFKPinSetRaw_nonneg s d J hJ P b)
    (Finset.mem_univ a))

theorem orderedFKPinSetRaw_sum_le_free (s d : E → V) (J : E → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (P : Set V) : orderedFKPinSetPartition s d J P ≤ fkFreePartition s d J := by
  unfold orderedFKPinSetPartition
  apply Finset.sum_le_sum
  intro a _
  rw [orderedFKPinSetRaw_eq_free_mul]
  exact mul_le_of_le_one_right (fkFreeBondMarginal_nonneg s d J hJ a)
    (pow_le_one₀ (by norm_num) (by norm_num))

theorem fkFreeAverage_le_orderedFKPinSetMean (s d : E → V) (J : E → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (P : Set V) (f : (E → Bool) → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hm : Monotone f) : fkFreeAverage s d J f ≤ orderedFKPinSetMean s d J P f := by
  apply (div_le_div_iff₀ (fkFreePartition_pos s d J hJ)
    (orderedFKPinSetRaw_sum_pos s d J hJ P)).mpr
  unfold orderedFKPinSetPartition
  simp_rw [orderedFKPinSetRaw_eq_free_mul, mul_assoc,
    mul_comm (orderedFKAllTrueColorProbability s d _ P) (f _)]
  rw [mul_comm _ (fkFreePartition s d J)]
  exact fkFreeBondMarginal_fkg s d J hJ f _ hf
    (fun a => by unfold orderedFKAllTrueColorProbability; positivity)
    hm (orderedFKAllTrueColorProbability_monotone s d P)

omit [Fintype V] [Fintype E] in
private theorem hitColumns_card {M : ℕ} (s d : E → V) (P : Finset V)
    (a : GraphFKEdge V E M → Bool) (ha : ∀ x ∈ P, orderedMeshClearColumn a x) :
    Nat.card (OrderedFKHitCluster (graphFKSrc s) (graphFKDst d) a
      (Prod.fst ⁻¹' (P : Set V))) ≤ P.card := by
  let π : P → OrderedFKHitCluster (graphFKSrc s) (graphFKDst d) a
      (Prod.fst ⁻¹' (P : Set V)) := fun x =>
    ⟨Quotient.mk _ (x.val, 0), (x.val, 0), x.property, rfl⟩
  have hp : Function.Surjective π := by
    rintro ⟨_, ⟨x,t⟩, hx, rfl⟩
    exact ⟨⟨x,hx⟩, Subtype.ext (Quotient.sound
      (orderedMeshClearColumn_times s d a x (ha x hx) 0 t))⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_surjective π hp

private theorem pinColumns_cost (M : ℕ) (s d : E → V) (J : E → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (g : ℝ) (hg : 0 < g) (P : Finset V) :
    Real.exp (-((Real.log 2 + 2*g) * P.card)) *
      fkFreePartition (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) ≤
    orderedFKPinSetPartition (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (Prod.fst ⁻¹' (P : Set V)) := by
  let T : Finset (GraphFKEdge V E M) := (graphPinColumns M P).map Function.Embedding.inr
  let K : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  have hK := graphFKCoupling_nonneg (V := V) M J g hg hJ
  have hT : ∏ i ∈ T, orderedFKOpenLower (K i) = Real.exp (-2*g * P.card) := by
    unfold T K
    rw [Finset.prod_map]
    simp only [Function.Embedding.inr_apply, orderedFKOpenLower_temporal_rate M J g hg]
    rw [Finset.prod_const, graphPinColumns, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul]
    push_cast
    congr 1
    field_simp
  have h := orderedFKEventMass_allOpen_ge (graphFKSrc s) (graphFKDst d) K hK
    (fun _ => True) T (fun _ _ _ _ => Iff.rfl)
  rw [hT] at h
  have hc : Real.exp (-((Real.log 2 + 2*g) * P.card)) =
      ((2:ℝ)⁻¹)^P.card * Real.exp (-2*g * P.card) := by
    rw [inv_pow, ← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg,
      ← Real.exp_add, Real.log_exp]
    congr 1
    ring
  rw [hc, mul_assoc]
  simp only [orderedFKEventMass, ite_true, true_and] at h
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2:ℝ)⁻¹)^P.card)) ?_
  rw [Finset.mul_sum]
  unfold orderedFKPinSetPartition
  apply Finset.sum_le_sum
  intro a _
  rw [orderedFKPinSetRaw_eq_free_mul]
  split
  next ha =>
    have hclear (x : V) (hx : x ∈ P) : orderedMeshClearColumn a x := by
      intro t
      exact ha _ (Finset.mem_map.mpr ⟨(x,t), by simp [graphPinColumns, hx], rfl⟩)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hitColumns_card s d P a hclear))
      (fkFreeBondMarginal_nonneg _ _ _ hK a)
  next =>
    rw [mul_zero]
    exact mul_nonneg (fkFreeBondMarginal_nonneg _ _ _ hK a)
      (by unfold orderedFKAllTrueColorProbability; positivity)

theorem orderedFKPinSetRaw_log_cost (M : ℕ) (s d : E → V) (J : E → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (g : ℝ) (hg : 0 < g) (P : Finset V) :
    Real.log (fkFreePartition (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)) -
      Real.log (orderedFKPinSetPartition (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (Prod.fst ⁻¹' (P : Set V))) ≤
    (Real.log 2 + 2*g) * P.card := by
  have hp := fkFreePartition_pos (graphFKSrc s) (graphFKDst d)
    (graphFKCoupling M J g) (graphFKCoupling_nonneg M J g hg hJ)
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) hp) (pinColumns_cost M s d J hJ g hg P)
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at h
  linarith

end TFIMCKG
