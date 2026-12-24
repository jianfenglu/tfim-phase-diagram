module
public import TFIMCKG.OrderedFKDyadicCode
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

/-! First and mixed second mark bounds imply summable nearby-bin
events and avoid both sides of every deterministic dyadic endpoint.
Bridge occupancy and death vacancy are decoded with opposite signs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical BigOperators NNReal ENNReal Topology

variable {Γ : Type}

def orderedFKCodeOccupied (isDeath : Γ→Bool) (a : Γ) (n i : ℕ) :
    Set (OrderedFKDyadicIndex Γ→Bool) :=
  {C | C (a,n,i) = !isDeath a}

theorem orderedFKCodeOccupied_measurable (isDeath : Γ→Bool) (a : Γ) (n i : ℕ) :
    MeasurableSet (orderedFKCodeOccupied isDeath a n i) :=
  (measurable_pi_apply (a,n,i)) (measurableSet_singleton _)

def orderedFKDyadicMassWidth (n : ℕ) : ℝ≥0∞ := (2⁻¹:ℝ≥0∞)^n

structure OrderedFKDyadicFirstTwoMoments (isDeath : Γ→Bool)
    (μ : Measure (OrderedFKDyadicIndex Γ→Bool)) (r : Γ→ℝ≥0) : Prop where
  one : ∀ a n i,μ (orderedFKCodeOccupied isDeath a n i)≤r a*orderedFKDyadicMassWidth n
  two : ∀ a b n i j,(a,i)≠(b,j) →
    μ (orderedFKCodeOccupied isDeath a n i ∩ orderedFKCodeOccupied isDeath b n j)≤
      r a*r b*orderedFKDyadicMassWidth n*orderedFKDyadicMassWidth n

/-- Covers a same-bin pair of distinct tags (s=0), or adjacent bins
(s=1); all ordered tag pairs are allowed, including equal tags when
the two bins are different. -/
def orderedFKDyadicPairEvent (isDeath : Γ→Bool) (a b : Γ) (s n : ℕ) :
    Set (OrderedFKDyadicIndex Γ→Bool) :=
  ⋃ i : Fin (2^n),if (a,i.val)=(b,i.val+s) then ∅ else
    orderedFKCodeOccupied isDeath a n i.val ∩ orderedFKCodeOccupied isDeath b n (i.val+s)

private theorem orderedFKDyadicMassWidth_cancel (n : ℕ) :
    (((2^n:ℕ):ℝ≥0∞))*orderedFKDyadicMassWidth n=1 := by
  simp only [orderedFKDyadicMassWidth,Nat.cast_pow,Nat.cast_ofNat,←mul_pow,
    ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞)≠0) ENNReal.ofNat_ne_top,one_pow]

theorem orderedFKDyadicPairEvent_measure_le
    (isDeath : Γ→Bool) (μ : Measure (OrderedFKDyadicIndex Γ→Bool))
    (r : Γ→ℝ≥0) (H : OrderedFKDyadicFirstTwoMoments isDeath μ r)
    (a b : Γ) (s n : ℕ) :
    μ (orderedFKDyadicPairEvent isDeath a b s n)≤r a*r b*orderedFKDyadicMassWidth n := by
  unfold orderedFKDyadicPairEvent
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : Fin (2^n), (r a:ℝ≥0∞)*r b*orderedFKDyadicMassWidth n*orderedFKDyadicMassWidth n := by
      apply Finset.sum_le_sum
      intro i _
      split
      · simp
      · exact H.two a b n i.val (i.val+s) (by assumption)
    _ = (r a:ℝ≥0∞)*r b*orderedFKDyadicMassWidth n := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      calc
        _ = (((2^n:ℕ):ℝ≥0∞)*orderedFKDyadicMassWidth n)*
          ((r a:ℝ≥0∞)*r b*orderedFKDyadicMassWidth n) := by ac_rfl
        _ = _ := by rw [orderedFKDyadicMassWidth_cancel,one_mul]

theorem orderedFKDyadicPairEvent_ae_eventually_absent
    (isDeath : Γ→Bool) (μ : Measure (OrderedFKDyadicIndex Γ→Bool))
    (r : Γ→ℝ≥0) (H : OrderedFKDyadicFirstTwoMoments isDeath μ r) (a b : Γ) (s : ℕ) :
    ∀ᵐ C ∂μ,∀ᶠ n in atTop,C∉orderedFKDyadicPairEvent isDeath a b s n := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n=>
    orderedFKDyadicPairEvent_measure_le isDeath μ r H a b s n)
  rw [ENNReal.tsum_mul_left]
  simp [orderedFKDyadicMassWidth,ENNReal.mul_ne_top]

/-- At mesh n+m these are the bins on *both* sides of t=k/2^n.
Including the left bin eliminates phantom branches with limits at the
excluded right endpoint of a half-open cell. -/
def orderedFKDyadicEndpointEvent (isDeath : Γ→Bool) (a : Γ) (n k m : ℕ) :
    Set (OrderedFKDyadicIndex Γ→Bool) :=
  orderedFKCodeOccupied isDeath a (n+m) (k*2^m) ∪
    orderedFKCodeOccupied isDeath a (n+m) (k*2^m-1)

theorem orderedFKDyadicEndpointEvent_measure_le
    (isDeath : Γ→Bool) (μ : Measure (OrderedFKDyadicIndex Γ→Bool))
    (r : Γ→ℝ≥0) (H : OrderedFKDyadicFirstTwoMoments isDeath μ r) (a : Γ) (n k m : ℕ) :
    μ (orderedFKDyadicEndpointEvent isDeath a n k m)≤
      ((r a:ℝ≥0∞)*orderedFKDyadicMassWidth n+(r a:ℝ≥0∞)*orderedFKDyadicMassWidth n)*
        orderedFKDyadicMassWidth m := by
  unfold orderedFKDyadicEndpointEvent
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (H.one a (n+m) _) (H.one a (n+m) _)).trans_eq ?_
  simp only [orderedFKDyadicMassWidth,pow_add,add_mul,mul_assoc]

theorem orderedFKDyadicEndpointEvent_ae_eventually_absent
    (isDeath : Γ→Bool) (μ : Measure (OrderedFKDyadicIndex Γ→Bool))
    (r : Γ→ℝ≥0) (H : OrderedFKDyadicFirstTwoMoments isDeath μ r) (a : Γ) (n k : ℕ) :
    ∀ᵐ C ∂μ,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath a n k m := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun m=>
    orderedFKDyadicEndpointEvent_measure_le isDeath μ r H a n k m)
  rw [ENNReal.tsum_mul_left]
  simp [orderedFKDyadicMassWidth,ENNReal.mul_ne_top]

theorem orderedFKDyadicEvents_ae_simultaneous [Countable Γ]
    (isDeath : Γ→Bool) (μ : Measure (OrderedFKDyadicIndex Γ→Bool))
    (r : Γ→ℝ≥0) (H : OrderedFKDyadicFirstTwoMoments isDeath μ r) :
    ∀ᵐ C ∂μ,
      (∀ a b s,∀ᶠ n in atTop,C∉orderedFKDyadicPairEvent isDeath a b s n) ∧
      (∀ a n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath a n k m) := by
  apply Filter.Eventually.and
  · simp_rw [ae_all_iff]
    exact orderedFKDyadicPairEvent_ae_eventually_absent isDeath μ r H
  · simp_rw [ae_all_iff]
    exact orderedFKDyadicEndpointEvent_ae_eventually_absent isDeath μ r H

end TFIMCKG
