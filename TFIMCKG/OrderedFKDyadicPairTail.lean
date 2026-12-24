module
public import TFIMCKG.OrderedFKDyadicDecodedFiniteness

/-! Uniform quantitative code error: a same-tag coarse collision is
witnessed by some later sibling split, and is paid by a geometric
tail rather than by an unjustified same-bin independence assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical NNReal ENNReal

variable {Γ : Type}

def orderedFKDyadicPairTail (d : Γ→Bool) (a b : Γ) (shift N : ℕ) :
    Set (OrderedFKDyadicIndex Γ→Bool) :=
  ⋃ k : ℕ,orderedFKDyadicPairEvent d a b shift (N+k)

theorem orderedFKDyadicPairTail_measure_le (d : Γ→Bool)
    (μ : Measure (OrderedFKDyadicIndex Γ→Bool)) (r : Γ→ℝ≥0)
    (H : OrderedFKDyadicFirstTwoMoments d μ r) (a b : Γ) (shift N : ℕ) :
    μ (orderedFKDyadicPairTail d a b shift N)≤
      ((r a:ℝ≥0∞)*r b)*orderedFKDyadicMassWidth N*2 := by
  unfold orderedFKDyadicPairTail
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' k : ℕ,((r a:ℝ≥0∞)*r b)*orderedFKDyadicMassWidth (N+k) :=
      ENNReal.tsum_le_tsum (fun k=>orderedFKDyadicPairEvent_measure_le d μ r H a b shift (N+k))
    _ = _ := by
      simp only [orderedFKDyadicMassWidth,pow_add,←mul_assoc,ENNReal.tsum_mul_left,
        ENNReal.tsum_geometric_two]

theorem orderedFKDecodedTimes_coarseClash_mem_pairTail
    (d : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) (a : Γ) (N i : ℕ)
    (hi : i<2^N) {t u : ℝ} (ht : t∈orderedFKDecodedTimes d C a)
    (hu : u∈orderedFKDecodedTimes d C a) (hneq : t≠u)
    (htCell : t∈orderedFKDyadicCell N i) (huCell : u∈orderedFKDyadicCell N i) :
    C∈orderedFKDyadicPairTail d a a 1 N := by
  by_contra hNo
  apply hneq
  apply orderedFKDecodedTime_same_stableCell_eq ht hu N i hi htCell huCell
  intro n hn h
  have hEq : N+(n-N)=n := Nat.add_sub_of_le hn
  exact hNo (Set.mem_iUnion.mpr ⟨n-N,hEq.symm ▸ h⟩)

theorem orderedFKDecodedTimes_crossTag_sameBin_mem_pairEvent
    (d : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) {a b : Γ} (hab : a≠b)
    (n i : ℕ) (hi : i<2^n) {t u : ℝ}
    (ht : t∈orderedFKDecodedTimes d C a) (hu : u∈orderedFKDecodedTimes d C b)
    (htCell : t∈orderedFKDyadicCell n i) (huCell : u∈orderedFKDyadicCell n i) :
    C∈orderedFKDyadicPairEvent d a b 0 n := by
  let j : Fin (2^n) := ⟨i,hi⟩
  unfold orderedFKDyadicPairEvent
  refine Set.mem_iUnion.mpr ⟨j,?_⟩
  have hne : (a,i)≠(b,i) := fun h=>hab (congrArg Prod.fst h)
  simp only [j,Nat.add_zero,ite_eq_right hne]
  exact ⟨orderedFKDecodedTime_cell_occupied ht n i htCell,orderedFKDecodedTime_cell_occupied hu n i huCell⟩

end TFIMCKG
