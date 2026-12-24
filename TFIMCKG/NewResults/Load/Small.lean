module

public import TFIMCKG.NewResults.Load.Fresh
import Mathlib.Data.Nat.Choose.Bounds
import TFIMCKG.OrderedFiniteContourPeierls

/-!
# Summing inclusion probabilities for small tuples

Appendix J.2.4, L4914. Count subfamilies inside the realization before
averaging it. Separate fourth moments in the two independent copies
suffice, without a count of all rods or of all shifts.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

def smallFamilies (X : Type) [Fintype X] [DecidableEq X] : Finset (Finset X) :=
  Finset.univ.filter fun F => F.card ≤ 4

theorem mem_smallFamilies (F : Finset X) : F ∈ smallFamilies X ↔ F.card ≤ 4 := by
  simp [smallFamilies]

theorem card_smallFamilies_subset (T : Finset X) :
    ((smallFamilies X).filter (fun F => F ⊆ T)).card ≤ 5 * (1 + T.card ^ 4) := by
  have hs : (smallFamilies X).filter (fun F => F ⊆ T) ⊆
      (Finset.range 5).biUnion (fun r => T.powersetCard r) := by
    intro F hF
    obtain ⟨hf,ht⟩ := Finset.mem_filter.mp hF
    exact Finset.mem_biUnion.mpr ⟨F.card,Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_smallFamilies _).mp hf)),
      Finset.mem_powersetCard.mpr ⟨ht,rfl⟩⟩
  refine ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans ?_
  have hb (r) (hr : r ∈ Finset.range 5) : (T.powersetCard r).card ≤ 1 + T.card ^ 4 := by
    rw [Finset.card_powersetCard]
    by_cases h : T.card = 0
    · cases r <;> simp [h]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_right (by omega)
      (show r ≤ 4 from Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans (Nat.le_add_left _ _))
  exact (Finset.sum_le_sum hb).trans_eq (by simp)

theorem sum_small_inclusions {μ : Finset X → ℝ} (hμ : ∀ T, 0 ≤ μ T)
    (hs : (∑ T, μ T) = 1) :
    ∑ F ∈ smallFamilies X, orderedMeasuredEventMass μ (fun T => F ⊆ T) ≤
      5 * (1 + ∑ T, μ T * T.card^4) := by
  rw [show (5:ℝ) * (1 + ∑ T, μ T * T.card^4) =
      ∑ T, 5 * ((1 + (T.card:ℝ)^4) * μ T) from by
        simp_rw [add_mul,one_mul,mul_comm ((_:ℝ)^4),← Finset.mul_sum,Finset.sum_add_distrib,hs]]
  unfold orderedMeasuredEventMass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun T _ => ?_
  refine le_trans (b := ∑ F ∈ smallFamilies X, if F ⊆ T then μ T else 0) ?_ ?_
  · exact Finset.sum_le_sum fun F _ => by by_cases h : F ⊆ T <;> simp [h]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_smallFamilies_subset T) (hμ T)

def smallTuples (X : Type) [Fintype X] [DecidableEq X] : Finset (Finset X × Finset X) :=
  ((smallFamilies X) ×ˢ (smallFamilies X)).filter (fun t => t.1.card + t.2.card ≤ 4)

theorem mem_smallTuples (t : Finset X × Finset X) :
    t ∈ smallTuples X ↔ t.1.card + t.2.card ≤ 4 := by
  simp only [smallTuples,Finset.mem_filter,Finset.mem_product,mem_smallFamilies]
  omega

theorem sum_small_inclusion_pairs {μ : Finset X → ℝ} (hμ : ∀ T, 0 ≤ μ T)
    (hs : (∑ T, μ T) = 1) :
    ∑ t ∈ smallTuples X, orderedMeasuredEventMass (iidMass μ) (containsTuple t.1 t.2) ≤
      (5 * (1 + ∑ T, μ T * T.card^4))^2 := by
  let p := fun F => orderedMeasuredEventMass μ (fun T => F ⊆ T)
  have he (t : Finset X × Finset X) :
      orderedMeasuredEventMass (iidMass μ) (containsTuple t.1 t.2) = p t.1 * p t.2 :=
    orderedMeasuredEventMass_pair μ _ _
  simp_rw [he]
  have hp (F) : 0 ≤ p F := orderedMeasuredEventMass_nonneg _ hμ _
  refine le_trans ?_ (pow_le_pow_left₀ (Finset.sum_nonneg fun F _ => hp F)
    (sum_small_inclusions hμ hs) 2)
  rw [sq,Finset.sum_mul_sum,← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun t _ _ => mul_nonneg (hp t.1) (hp t.2))

/-- The set of selected tests may depend on the named shapes and is
independent of the rest of each realization. -/
def tupleException {X Y : Type} (choose : Finset X × Finset X → Finset Y)
    (bad : Y → Finset X × Finset X → Prop) (t : Finset X × Finset X) : Prop :=
  ∃ u : Finset X × Finset X, u.1.card + u.2.card ≤ 4 ∧ containsTuple u.1 u.2 t ∧
    ∃ y ∈ choose u, bad y t

theorem tupleException_le {Y : Type} {μ : Finset X → ℝ} (hμ : ∀ T, 0 ≤ μ T)
    (hs : (∑ T, μ T) = 1) (choose : Finset X × Finset X → Finset Y)
    (bad : Y → Finset X × Finset X → Prop) {N : ℕ} (hc : ∀ u, (choose u).card ≤ N)
    {D : ℝ} (hD : 0 ≤ D)
    (ht : ∀ F G : Finset X, F.card + G.card ≤ 4 → ∀ y,
      orderedMeasuredEventMass (iidMass μ) (fun t => containsTuple F G t ∧ bad y t) ≤
        orderedMeasuredEventMass (iidMass μ) (containsTuple F G) * D) :
    orderedMeasuredEventMass (iidMass μ) (tupleException choose bad) ≤
      ((5 * (1 + ∑ T, μ T * T.card^4))^2 * N) * D := by
  have hi (t : Finset X × Finset X) : 0 ≤ iidMass μ t := mul_nonneg (hμ _) (hμ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_small_inclusion_pairs hμ hs) (Nat.cast_nonneg N)) hD)
  let P (u : Finset X × Finset X) (y : Y) (t) := containsTuple u.1 u.2 t ∧ bad y t
  have hm := orderedMeasuredEventMass_finset_union_le _ hi (smallTuples X)
    (fun u t => ∃ y ∈ choose u, P u y t)
  refine le_trans (orderedMeasuredEventMass_mono _ hi ?_) (hm.trans ?_)
  · rintro t ⟨u,hu,ht,y,hy,hb⟩
    exact ⟨u,(mem_smallTuples u).mpr hu,y,hy,ht,hb⟩
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun u hu => ?_
  refine (orderedMeasuredEventMass_finset_union_le _ hi (choose u) (P u)).trans ?_
  refine (Finset.sum_le_sum (fun y _ => ht _ _ ((mem_smallTuples u).mp hu) y)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ (orderedMeasuredEventMass _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hc u)) (orderedMeasuredEventMass_nonneg _ hi _)) hD

end TFIMCKG
