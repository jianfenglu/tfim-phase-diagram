module

public import TFIMCKG.NewResults.Skeleton.Probability
public import TFIMCKG.NewResults.Charge.Tails

/-!
# Size of a thinned family

Appendix J.2.2 (J.5)–(J.6), L4887–4892. Pair a subset with its
complement. Whenever the original family has size at least 2j,
one member of the pair has size at least j.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem fairSubsets_empty {X : Type} (F : Finset X) :
    fairSubsets (fun T => if T.card = 0 then 1 else 0) F = (1/2 : ℝ)^F.card := by
  simp [fairSubsets]

theorem fairSubsets_tail {X : Type} (F : Finset X) (j : ℕ) :
    (if 2*j ≤ F.card then 1 else 0 : ℝ) ≤
      2 * fairSubsets (fun T => if j ≤ T.card then 1 else 0) F := by
  let f (T : Finset X) := if j ≤ T.card then (1 : ℝ) else 0
  have hm (T) (_ : T ∈ F.powerset) : F \ T ∈ F.powerset :=
    Finset.mem_powerset.mpr Finset.sdiff_subset
  have hi (T) (ht : T ∈ F.powerset) : F \ (F \ T) = T :=
    Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)
  have he : ∑ T ∈ F.powerset, f (F \ T) = ∑ T ∈ F.powerset, f T :=
    Finset.sum_nbij' (F \ ·) (F \ ·) hm hm hi hi fun _ _ => rfl
  change _ ≤ 2 * ((∑ T ∈ F.powerset, f T) / 2 ^ F.card)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),two_mul (_ : ℝ)]
  have h : ∑ T ∈ F.powerset, (if 2*j ≤ F.card then 1 else 0 : ℝ) =
      (if 2*j ≤ F.card then 1 else 0 : ℝ) * 2^F.card := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  rw [← h]
  refine le_trans ?_ (le_of_eq (congrArg ((∑ T ∈ F.powerset, f T) + ·) he))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T ht => ?_
  have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)
  unfold f
  split_ifs <;> norm_num
  omega

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V) {J : E → ℝ}

theorem skeletonMass_half (J : E → ℝ) (p : E → Bool) :
    ∑ F, skeletonMass s d J p F * (1/2 : ℝ)^F.card =
      orderedMeasuredEventMass (cycleMass s d J) (fun Q => chargedCount s d Q p = 0) /
        ∑ Q, cycleMass s d J Q := by
  have he := skeletonMass_thinning s d J p (fun T => if T.card = 0 then 1 else 0)
  simp only [fairSubsets_empty,card_chargedShapes] at he
  rw [he]
  congr 1
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hQ : chargedCount s d Q p = 0 <;> simp [hQ]

variable [DecidableEq V]

theorem chargedCount_probability_tail (hJ : 0 ≤ J) (p : E → Bool) (j : ℕ) :
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => j ≤ chargedCount s d Q p) /
      (∑ Q, cycleMass s d J Q) ≤ (1-signedRatio s d J p)^j :=
  (div_le_iff₀ (sum_cycleMass_pos _ _ _)).mpr (chargedCount_tail s d hJ p j)

theorem skeletonMass_tail (hJ : 0 ≤ J) (p : E → Bool) (j : ℕ) :
    orderedMeasuredEventMass (skeletonMass s d J p) (fun F => 2*j ≤ F.card) ≤
      2 * (1-signedRatio s d J p)^j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (chargedCount_probability_tail s d hJ p j) (by norm_num))
  have he := skeletonMass_thinning s d J p (fun T => if j ≤ T.card then 1 else 0)
  have he' : orderedMeasuredEventMass (cycleMass s d J) (fun Q => j ≤ chargedCount s d Q p) =
      ∑ Q, cycleMass s d J Q * (if j ≤ (chargedShapes s d Q p).card then 1 else 0) := by
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases hQ : j ≤ chargedCount s d Q p <;> simp [card_chargedShapes,hQ]
  rw [he',← he,Finset.mul_sum]
  refine Finset.sum_le_sum fun F _ => ?_
  rw [mul_left_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (fairSubsets_tail F j)
    (skeletonMass_nonneg _ _ _ _ hJ F))
  by_cases ht : 2*j ≤ F.card <;> simp [ht]

end TFIMCKG
