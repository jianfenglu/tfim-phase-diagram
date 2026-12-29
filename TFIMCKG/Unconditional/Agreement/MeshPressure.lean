module
public import TFIMCKG.Unconditional.Agreement.PinCost

/-! Compare bridge densities at two different positive spatial couplings on
the *same* finite graph. The common Bernoulli factors cancel in the comparison.
The pressure loss from pins only enters at the smaller coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

namespace Agreement

private theorem tilt_bound {A : Type} [Fintype A] (p q X : A → ℝ) (c d : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : 0 < ∑ i, p i) (hq' : 0 < ∑ i, q i)
    (h : ∀ i, q i = p i * Real.exp (c + d * X i)) :
    c + d * ((∑ i, p i * X i) / ∑ i, p i) ≤
      Real.log (∑ i, q i) - Real.log (∑ i, p i) := by
  let H := Real.log (∑ i, q i) - Real.log (∑ i, p i)
  have hi (i : A) :
      p i * (c - H + 1) + d * (p i * X i) ≤ q i * Real.exp (-H) := by
    rw [h i, mul_assoc, ← Real.exp_add]
    calc
      _ = p i * (c + d * X i + -H + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hp i)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  have hh : (∑ i, q i) * Real.exp (-H) = ∑ i, p i := by
    rw [show -H = Real.log (∑ i, p i) - Real.log (∑ i, q i) by unfold H; ring,
      Real.exp_sub, Real.exp_log hp', Real.exp_log hq']
    field_simp
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hh] at hs
  change _ ≤ H
  rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hp']
  linarith only [hs]

private def logOdds (M : ℕ) (K : ℝ) : ℝ :=
  Real.log (Real.exp (2 * (K / ((M+1:ℕ) : ℝ))) - 1)

private theorem logOdds_diff_ge (M : ℕ) {K L : ℝ} (hK : 0 < K) (h : K < L) :
    Real.log L - Real.log K ≤ logOdds M L - logOdds M K := by
  let x := 2 * (K / ((M+1:ℕ) : ℝ))
  let y := 2 * (L / ((M+1:ℕ) : ℝ))
  have hx : 0 < x := by unfold x; positivity
  have hxy : x < y := by
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h (by positivity)) (by norm_num)
  have hL := hK.trans h
  have hs := convexOn_exp.secant_mono (Set.mem_univ (0:ℝ)) (Set.mem_univ x)
    (Set.mem_univ y) hx.ne' (hx.trans hxy).ne' hxy.le
  rw [Real.exp_zero, sub_zero, sub_zero] at hs
  have ht := (div_le_div_iff₀ hx (hx.trans hxy)).mp hs
  have hz : L / K ≤ (Real.exp y - 1) / (Real.exp x - 1) := by
    apply (div_le_div_iff₀ hK (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))).mpr
    change (Real.exp x - 1) * (2 * (L / ((M+1:ℕ) : ℝ))) ≤
      (Real.exp y - 1) * (2 * (K / ((M+1:ℕ) : ℝ))) at ht
    field_simp at ht
    linarith only [ht]
  have hl := Real.log_le_log (div_pos hL hK) hz
  rw [Real.log_div hL.ne' hK.ne', Real.log_div (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (hx.trans hxy))).ne'
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'] at hl
  exact hl

private theorem spatial_weight (M : ℕ) (K : ℝ) (hK : 0 < K) (b : Bool) :
    (if b then 1 - Real.exp (-2 * (K / ((M+1:ℕ) : ℝ)))
      else Real.exp (-2 * (K / ((M+1:ℕ) : ℝ)))) =
    Real.exp (-2 * (K / ((M+1:ℕ) : ℝ)) + logOdds M K * (if b then 1 else 0)) := by
  cases b
  · simp
  simp only [ite_true, mul_one, Real.exp_add, logOdds]
  rw [Real.exp_log (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))),
    neg_mul, Real.exp_neg]
  field_simp

/-- Total number of open spatial bonds on the mesh, with all time labels. -/
def meshBridges (M : ℕ) (a : GraphFKEdge V E M → Bool) : ℝ :=
  ∑ e, ∑ t, if a (.inl (e,t)) then 1 else 0

omit [Fintype V] in
private theorem spatial_prod (M : ℕ) (K : ℝ) (hK : 0 < K)
    (a : GraphFKEdge V E M → Bool) :
    (∏ i : E × Fin (M+1), if a (.inl i) then 1 - Real.exp (-2 * (K / ((M+1:ℕ) : ℝ)))
      else Real.exp (-2 * (K / ((M+1:ℕ) : ℝ)))) =
    Real.exp (-2 * K * Fintype.card E + logOdds M K * meshBridges M a) := by
  simp_rw [spatial_weight M K hK, ← Real.exp_sum]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Fintype.sum_prod_type]
  congr 2
  field_simp
  simp only [meshBridges, Finset.mul_sum]

private theorem raw_ratio (M : ℕ) (s d : E → V) (P : Set (GraphFKVertex V M))
    {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (g : ℝ) (a : GraphFKEdge V E M → Bool) :
    orderedFKPinSetRaw (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => L) g) P a =
    orderedFKPinSetRaw (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => K) g) P a *
      Real.exp (-2 * (L - K) * Fintype.card E + (logOdds M L - logOdds M K) * meshBridges M a) := by
  unfold orderedFKPinSetRaw fkBondWeight
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [graphFKCoupling]
  rw [spatial_prod M L hL a, spatial_prod M K hK a]
  rw [show -2 * L * (Fintype.card E:ℝ) + logOdds M L * meshBridges M a =
    (-2 * K * (Fintype.card E:ℝ) + logOdds M K * meshBridges M a) +
    (-2 * (L - K) * (Fintype.card E:ℝ) + (logOdds M L - logOdds M K) * meshBridges M a)
    by ring, Real.exp_add]
  ring

/-- Mean total number of open spatial bonds, with arbitrary pin set. -/
def meshBridgeMean (M : ℕ) (s d : E → V) (P : Set (GraphFKVertex V M)) (K g : ℝ) : ℝ :=
  orderedFKPinSetMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => K) g)
    P (meshBridges M)

omit [Fintype V] in
private theorem pinSet_tilt (s d : E → V) (P : Set V) (J H : E → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (hH : ∀ i, 0 ≤ H i) (X : (E → Bool) → ℝ) (c d' : ℝ)
    (h : ∀ a, orderedFKPinSetRaw s d H P a =
      orderedFKPinSetRaw s d J P a * Real.exp (c + d' * X a)) :
    c + d' * orderedFKPinSetMean s d J P X ≤
      Real.log (orderedFKPinSetPartition s d H P) - Real.log (orderedFKPinSetPartition s d J P) :=
  tilt_bound _ _ X c d' (orderedFKPinSetRaw_nonneg _ _ _ hJ _)
    (orderedFKPinSetRaw_sum_pos s d J hJ P) (orderedFKPinSetRaw_sum_pos s d H hH P) h

private theorem mesh_pressure (M : ℕ) (s d : E → V) (P : Set (GraphFKVertex V M))
    {K L : ℝ} (hK : 0 < K) (hL : 0 < L) {g : ℝ} (hg : 0 < g) :
    -2 * (L - K) * Fintype.card E + (logOdds M L - logOdds M K) * meshBridgeMean M s d P K g ≤
      Real.log (orderedFKPinSetPartition (graphFKSrc s) (graphFKDst d)
        (graphFKCoupling M (fun _ => L) g) P) -
      Real.log (orderedFKPinSetPartition (graphFKSrc s) (graphFKDst d)
        (graphFKCoupling M (fun _ => K) g) P) := by
  exact pinSet_tilt _ _ P _ _ (graphFKCoupling_nonneg M _ g hg fun _ => hK.le)
    (graphFKCoupling_nonneg M _ g hg fun _ => hL.le) (meshBridges M) _ _
    (raw_ratio M s d P hK hL g)

/-- Uniform in mesh size, the error in comparing the two bridge counts
is proportional to the number of pinned rods. -/
theorem meshBridgeMean_sub_le (M : ℕ) (s d : E → V) (P : Finset V)
    {K L : ℝ} (hK : 0 < K) (h : K < L) {g : ℝ} (hg : 0 < g) :
    meshBridgeMean M s d (Prod.fst ⁻¹' (P : Set V)) K g - meshBridgeMean M s d ∅ L g ≤
      ((Real.log 2 + 2*g) * P.card) / (Real.log L - Real.log K) := by
  have hL := hK.trans h
  have hd := sub_pos.mpr (Real.log_lt_log hK h)
  have hw := mesh_pressure M s d (Prod.fst ⁻¹' (P : Set V)) hK hL hg
  have hf := mesh_pressure M s d ∅ hL hK hg
  rw [orderedFKPinSetPartition_empty, orderedFKPinSetPartition_empty] at hf
  have hz := orderedFKPinSetRaw_log_cost M s d (fun _ => K) (fun _ => hK.le) g hg P
  have hJ := graphFKCoupling_nonneg (V := V) (E := E) M (fun _ => L) g hg (fun _ => hL.le)
  have hp := Real.log_le_log
    (orderedFKPinSetRaw_sum_pos (graphFKSrc s) (graphFKDst d) _ hJ (Prod.fst ⁻¹' (P : Set V)))
    (orderedFKPinSetRaw_sum_le_free _ _ _ hJ _)
  have hlo := logOdds_diff_ge M hK h
  have h₀ : 0 ≤ (Real.log 2 + 2*g) * P.card := by positivity
  by_cases hc : meshBridgeMean M s d (Prod.fst ⁻¹' (P : Set V)) K g ≤ meshBridgeMean M s d ∅ L g
  · exact (sub_nonpos.mpr hc).trans (div_nonneg h₀ hd.le)
  apply (le_div_iff₀ hd).mpr
  refine (mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr (le_of_not_ge hc))).trans ?_
  linarith only [hw, hf, hz, hp]

end Agreement
end TFIMCKG
