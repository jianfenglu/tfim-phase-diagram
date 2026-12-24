module

public import TFIMCKG.OrderedCommonMarkCounts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A genuine common homogeneous Poisson point sample on [0,1).
All grid counts are projections of this one bounded-time process. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

def halfOpenCircleVolume : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance halfOpenCircleVolume_isProbability : IsProbabilityMeasure halfOpenCircleVolume := by
  refine ⟨?_⟩
  simp [halfOpenCircleVolume,Real.volume_Ico]

/-- The rate calculations use the literal floor bin on the half-open
unit time interval. The default zero outside the interval has no mass. -/
def halfOpenCircleCell (M : ℕ) (t : ℝ) : Fin (M+1) :=
  if h : t ∈ Set.Ico (0:ℝ) 1 then
    ⟨(fkTimeBin (M+1) t).toNat,by
      have hB := (fkTimeBin_bounds (show 0 < M+1 from Nat.succ_pos M) h.1 h.2)
      omega⟩
  else 0

private theorem halfOpenCircleCell_iff (M : ℕ) (t : ℝ) (h : t ∈ Set.Ico (0:ℝ) 1)
    (j : Fin (M+1)) :
    halfOpenCircleCell M t = j ↔
      t ∈ Set.Ico ((j.val:ℝ)/((M:ℝ)+1)) (((j.val:ℝ)+1)/((M:ℝ)+1)) := by
  have hn : 0 < (M:ℝ)+1 := by positivity
  have hB := (fkTimeBin_bounds (show 0 < M+1 from Nat.succ_pos M) h.1 h.2)
  unfold halfOpenCircleCell
  rw [dite_eq_left h]
  have he : (⟨(fkTimeBin (M+1) t).toNat,by omega⟩ : Fin (M+1)) = j ↔
      fkTimeBin (M+1) t = (j.val:ℤ) := by
    rw [Fin.ext_iff]
    change (fkTimeBin (M+1) t).toNat = j.val ↔ fkTimeBin (M+1) t = (j.val:ℤ)
    omega
  rw [he]
  unfold fkTimeBin
  push_cast
  rw [show (⌊((M:ℝ)+1)*t⌋ : ℤ) = j.val ↔ (j.val:ℤ) ≤ ⌊((M:ℝ)+1)*t⌋ ∧
      ⌊((M:ℝ)+1)*t⌋ < (j.val:ℤ)+1 by omega,
      Int.le_floor,Int.floor_lt,Set.mem_Ico,div_le_iff₀ hn,lt_div_iff₀ hn]
  push_cast
  rw [mul_comm t]

theorem halfOpenCircleCell_measurable (M : ℕ) : Measurable (halfOpenCircleCell M) := by
  apply measurable_to_countable'
  intro j
  have he : halfOpenCircleCell M ⁻¹' ({j} : Set (Fin (M+1))) =
      (Set.Ico ((j.val:ℝ)/((M:ℝ)+1)) (((j.val:ℝ)+1)/((M:ℝ)+1)) ∩ Set.Ico 0 1) ∪
        (if (0 : Fin (M+1)) = j then (Set.Ico (0:ℝ) 1)ᶜ else ∅) := by
    ext x
    by_cases h : x ∈ Set.Ico (0:ℝ) 1
    · by_cases hj : (0 : Fin (M+1)) = j <;> simp [h,hj,halfOpenCircleCell_iff M x h j]
    · by_cases hj : (0 : Fin (M+1)) = j <;> simp [h,hj,halfOpenCircleCell]
  rw [he]
  apply (measurableSet_Ico.inter measurableSet_Ico).union
  split_ifs
  · exact measurableSet_Ico.compl
  · exact MeasurableSet.empty

theorem halfOpenCircleCell_mass (M : ℕ) (j : Fin (M+1)) :
    (halfOpenCircleVolume.map (halfOpenCircleCell M)).real {j} = (1:ℝ)/((M:ℝ)+1) := by
  let lower := (j.val:ℝ)/((M:ℝ)+1)
  let upper := ((j.val:ℝ)+1)/((M:ℝ)+1)
  have hn : 0 < (M:ℝ)+1 := by positivity
  have hl : 0 ≤ lower := by dsimp [lower]; positivity
  have hu : upper ≤ 1 := by
    dsimp [upper]
    apply (div_le_one hn).2
    have h := Nat.le_of_lt_succ j.isLt
    exact_mod_cast Nat.add_le_add_right h 1
  have he : (halfOpenCircleCell M ⁻¹' ({j} : Set (Fin (M+1)))) ∩ Set.Ico (0:ℝ) 1 =
      Set.Ico lower upper := by
    ext x
    constructor
    · rintro ⟨hx,hunit⟩
      exact (halfOpenCircleCell_iff M x hunit j).mp (by simpa using hx)
    · intro hx
      have hunit : x ∈ Set.Ico (0:ℝ) 1 := ⟨hl.trans hx.1,hx.2.trans_le hu⟩
      exact ⟨by simp [(halfOpenCircleCell_iff M x hunit j).mpr hx],hunit⟩
  rw [measureReal_def,Measure.map_apply (halfOpenCircleCell_measurable M) (measurableSet_singleton j),
    halfOpenCircleVolume, Measure.restrict_apply ((halfOpenCircleCell_measurable M) (measurableSet_singleton j)),
    he,Real.volume_Ico]
  have hd : upper - lower = (1:ℝ)/((M:ℝ)+1) := by dsimp [lower,upper]; ring
  rw [hd,ENNReal.toReal_ofReal (by positivity)]

/-- Common Poisson time-circle count laws, for every mesh simultaneously
on one sample space. Each open-time bin has length 1/(M+1). -/
theorem halfOpenCircle_poissonCounts_hasLaw (rate : ℝ≥0) (M : ℕ) :
    HasLaw (fun z : PoissonIIDMarks ℝ => markAllocationCounts z.1 (halfOpenCircleCell M ∘ z.2))
      (Measure.pi (fun _ : Fin (M+1) => poissonMeasure (rate / ((M:ℝ≥0)+1))))
      (poissonIIDMarkLaw rate halfOpenCircleVolume) := by
  let p := fun _ : Fin (M+1) => (1:ℝ≥0)/((M:ℝ≥0)+1)
  have hpsum : ∑ i, p i = 1 := by
    have hn : (M:ℝ≥0)+1 ≠ 0 := by positivity
    simp [p, nsmul_eq_mul]
  have hp (i : Fin (M+1)) : (halfOpenCircleVolume.map (halfOpenCircleCell M)).real {i} = (p i:ℝ) := by
    simpa [p] using halfOpenCircleCell_mass M i
  simpa [p,div_eq_mul_inv,mul_assoc] using
    poissonIIDMarkCounts_hasLaw rate halfOpenCircleVolume (halfOpenCircleCell M)
      (halfOpenCircleCell_measurable M) p hpsum hp

end TFIMCKG
