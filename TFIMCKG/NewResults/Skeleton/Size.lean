module

public import TFIMCKG.NewResults.Skeleton.Tails

/-!
# Counting components that survive a deletion

Appendix J.2.3, L4901–4904. Sum the component tail on the cut
graph, then undo the factor of two from fair thinning.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem fairSubsets_card {X : Type} (F : Finset X) :
    fairSubsets (fun T => (T.card : ℝ)) F = (F.card : ℝ)/2 := by
  unfold fairSubsets
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have ht : (∑ x ∈ F.powerset, ((insert a x : Finset X).card : ℝ)) =
        ∑ x ∈ F.powerset, ((x.card : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hx h)),
        Nat.cast_add,Nat.cast_one]
    rw [Finset.sum_powerset_insert ha,ht,Finset.sum_add_distrib,Finset.sum_const,
      nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,
      Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,pow_succ]
    rw [div_eq_iff (by positivity)] at ih ⊢
    linarith only [ih]

theorem mean_le_of_geometric_tail {X : Type} [Fintype X] (μ : X → ℝ) (m : X → ℕ)
    {D : ℝ} (hD : 0 < D) (hD' : D ≤ 1)
    (h : ∀ j, orderedMeasuredEventMass μ (fun x => j ≤ m x) ≤ (1-D)^j) :
    ∑ x, μ x * m x ≤ (1-D)/D := by
  let N := Finset.univ.sup m
  have he (x) : (μ x * m x : ℝ) =
      ∑ j ∈ Finset.range N, if j+1 ≤ m x then μ x else 0 := by
    have hx : m x ≤ N := Finset.le_sup (f := m) (Finset.mem_univ x)
    have he : (Finset.range N).filter (fun j => j+1 ≤ m x) = Finset.range (m x) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,Finset.card_range,mul_comm]
  simp_rw [he]
  rw [Finset.sum_comm]
  have ht := Finset.sum_le_sum (s := Finset.range N) (fun j _ => h (j+1))
  unfold orderedMeasuredEventMass at ht
  refine le_trans (le_of_eq ?_) (ht.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hj : j+1 ≤ m x <;> simp [hj]
  simp_rw [pow_succ']
  rw [← Finset.mul_sum,le_div_iff₀ hD,mul_assoc]
  have hs := geom_sum_mul_neg (1-D) N
  rw [sub_sub_cancel] at hs
  rw [hs]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hD') (sub_le_self _
    (pow_nonneg (sub_nonneg.mpr hD') _))

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] (s d : E → V)
    {J : E → ℝ} (p : E → Bool)

theorem skeletonMass_mean_le (hJ : 0 ≤ J) :
    ∑ F, skeletonMass s d J p F * F.card ≤
      2 * (1-signedRatio s d J p) / signedRatio s d J p := by
  let μ (Q) := cycleMass s d J Q / ∑ P, cycleMass s d J P
  have he := skeletonMass_thinning s d J p (fun F => (F.card : ℝ))
  simp only [fairSubsets_card,card_chargedShapes,← mul_div_assoc,← Finset.sum_div] at he
  have h := mean_le_of_geometric_tail μ (fun Q => chargedCount s d Q p)
    (D := signedRatio s d J p) (Real.exp_pos _)
    (signedRatio_le_one s d hJ p) (by
      intro j
      refine le_trans (le_of_eq ?_) (chargedCount_probability_tail s d hJ p j)
      rw [orderedMeasuredEventMass,orderedMeasuredEventMass,Finset.sum_div]
      refine Finset.sum_congr rfl fun Q _ => ?_
      by_cases hq : j ≤ chargedCount s d Q p <;> simp [hq,μ])
  simp only [μ,div_mul_eq_mul_div,← Finset.sum_div] at h
  rw [mul_div_assoc]
  linarith only [h,he]

end TFIMCKG
