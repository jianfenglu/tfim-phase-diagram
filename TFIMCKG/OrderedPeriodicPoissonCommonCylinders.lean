module
public import TFIMCKG.OrderedPeriodicPoissonConditioning

/-! Cylinder equality for the actual common marked Poisson reference.
The two endpoint conventions agree under the chosen half-open cells.
Cutting and conditioning are on the continuum sample, not separate
re-samplings at each mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators NNReal ENNReal

variable {V E : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V]
variable [MeasurableSingletonClass V] [Nonempty V] [Fintype E]

private theorem orderedCycleCell_eq_interval (M : ℕ) (t : ℝ) (h : t ∈ Set.Ico (0:ℝ) 1)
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

def orderedCycleRawCounts (M : ℕ) (z : PoissonIIDMarks (V×ℝ)) : GraphFKVertex V M→ℕ :=
  markAllocationCounts z.1 (markedPoissonCircleCell M ∘ z.2)

def orderedCycleExtendedTime (M : ℕ) (j : Fin (M+2)) : ℝ :=
  j.val/((M:ℝ)+1)

private theorem orderedCycleExtendedTime_last (M : ℕ) :
    orderedCycleExtendedTime M (Fin.last (M+1))=1 := by
  unfold orderedCycleExtendedTime
  simp only [Fin.val_last,Nat.cast_add,Nat.cast_one]
  exact div_self (by positivity)

private theorem orderedCycle_prefix_add_cell (M : ℕ) (z : PoissonIIDMarks (V×ℝ))
    (hz : ∀ i : Fin z.1, (z.2 i).2 ∈ Set.Ico (0:ℝ) 1)
    (x : V) (j : Fin (M+1)) :
    orderedWorldlinePrefixCount z x (orderedCycleExtendedTime M j.succ) =
      orderedWorldlinePrefixCount z x (orderedCycleExtendedTime M j.castSucc) +
        orderedCycleRawCounts M z (x,j) := by
  unfold orderedWorldlinePrefixCount orderedCycleRawCounts markAllocationCounts
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hj : (orderedCycleExtendedTime M j.castSucc) < (orderedCycleExtendedTime M j.succ) := by
    unfold orderedCycleExtendedTime
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hcell : halfOpenCircleCell M (z.2 i).2 = j ↔
      (z.2 i).2 ∈ Set.Ico (orderedCycleExtendedTime M j.castSucc)
        (orderedCycleExtendedTime M j.succ) := by
    simpa only [orderedCycleExtendedTime,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      using orderedCycleCell_eq_interval M (z.2 i).2 (hz i) j
  have hfiber : (markedPoissonCircleCell M (z.2 i)) = (x,j) ↔
      (z.2 i).1=x ∧ (z.2 i).2 ∈ Set.Ico (orderedCycleExtendedTime M j.castSucc)
        (orderedCycleExtendedTime M j.succ) := by
    simpa only [markedPoissonCircleCell,Prod.mk.injEq,hcell]
  simp only [Function.comp_apply]
  by_cases hx : (z.2 i).1=x
  · by_cases h₀ : (z.2 i).2<orderedCycleExtendedTime M j.castSucc
    · have hf : ¬ markedPoissonCircleCell M (z.2 i) = (x,j) := fun he =>
        (not_le.mpr h₀) ((hfiber.mp he).2.1)
      simp [hx,h₀,h₀.trans hj,hf]
    · by_cases h₁ : (z.2 i).2<orderedCycleExtendedTime M j.succ
      · have hf := hfiber.mpr ⟨hx,not_lt.mp h₀,h₁⟩
        simp [hx,h₀,h₁,hf]
      · have hf : ¬ markedPoissonCircleCell M (z.2 i) = (x,j) := fun he => h₁ (hfiber.mp he).2.2
        simp [hx,h₀,h₁,hf]
  · have hf : ¬ markedPoissonCircleCell M (z.2 i) = (x,j) := fun he => hx (hfiber.mp he).1
    simp [hx,hf]

/-- The paired signed-prefix rule advances a single count parity. -/
theorem orderedCyclePath_adjacent (M : ℕ) (w : OrderedPoissonWorldlineSample V)
    (hz : ∀ i : Fin w.2.1, (w.2.2 i).2 ∈ Set.Ico (0:ℝ) 1)
    (x : V) (j : Fin (M+1)) :
    orderedCycleRawCounts M w.2 (x,j) % 2 =
      (if orderedPoissonWorldlinePath w x (orderedCycleExtendedTime M j.castSucc) =
          orderedPoissonWorldlinePath w x (orderedCycleExtendedTime M j.succ) then 0 else 1) := by
  have h := orderedCycle_prefix_add_cell M w.2 hz x j
  unfold orderedPoissonWorldlinePath
  rw [h,Nat.add_mod]
  have ha0 := Nat.mod_lt (orderedWorldlinePrefixCount w.2 x (orderedCycleExtendedTime M j.castSucc)) (by decide : 0<2)
  have hb0 := Nat.mod_lt (orderedCycleRawCounts M w.2 (x,j)) (by decide : 0<2)
  generalize orderedWorldlinePrefixCount w.2 x (orderedCycleExtendedTime M j.castSucc)%2 = a at ha0 ⊢
  generalize orderedCycleRawCounts M w.2 (x,j)%2 = b at hb0 ⊢
  have ha : a=0 ∨ a=1 := by omega
  have hb : b=0 ∨ b=1 := by omega
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> cases w.1 x <;> decide

private theorem orderedCyclePath_zero (w : OrderedPoissonWorldlineSample V)
    (hz : ∀ i : Fin w.2.1, (w.2.2 i).2 ∈ Set.Ico (0:ℝ) 1) (x : V) :
    orderedPoissonWorldlinePath w x 0 = w.1 x := by
  have h : orderedWorldlinePrefixCount w.2 x 0=0 := by
    unfold orderedWorldlinePrefixCount
    apply Finset.sum_eq_zero
    intro i _
    simp [not_lt.mpr (hz i).1]
  simp [orderedPoissonWorldlinePath,h]

private theorem orderedCyclePath_one (w : OrderedPoissonWorldlineSample V) (x : V) :
    orderedPoissonWorldlinePath w x 1 = w.1 x ↔
      orderedWorldlinePrefixCount w.2 x 1%2=0 := by
  unfold orderedPoissonWorldlinePath
  split_ifs with h
  · simpa using h
  · cases w.1 x <;> simp [h]

def orderedCycleParitySet (M : ℕ) (a : SpinConfig (GraphFKVertex V M)) :
    Set (GraphFKVertex V M→ℕ) :=
  {n | ∀ z, n z%2=(if a z=a (z.1,z.2+1) then 0 else 1)}

/-- Pathwise singleton cylinder factorization, including all-site parity
conditioning. Its only path premise is that all given marks are in the
actual half-open circle, an a.e. property of the common raw law. -/
theorem orderedCycleRead_close_iff (M : ℕ) (w : OrderedPoissonWorldlineSample V)
    (hz : ∀ i : Fin w.2.1, (w.2.2 i).2 ∈ Set.Ico (0:ℝ) 1)
    (a : SpinConfig (GraphFKVertex V M)) :
    (orderedWorldlineRead orderedPoissonWorldlinePath M w = a ∧ w ∈ orderedPoissonWorldlineCloses) ↔
      w.1=(fun x=>a (x,0)) ∧ orderedCycleRawCounts M w.2 ∈ orderedCycleParitySet M a := by
  have h (x : V) := orderedPeriodicPoisson_readout_iff M (fun j=>a (x,j))
    (fun i=>orderedPoissonWorldlinePath w x (orderedCycleExtendedTime M i))
    (fun j=>orderedCycleRawCounts M w.2 (x,j)) (orderedCyclePath_adjacent M w hz x)
  have hzero : orderedCycleExtendedTime M 0=0 := by simp [orderedCycleExtendedTime]
  constructor
  · rintro ⟨hRead,hClose⟩
    have hWord (x : V) :
        (fun i=>orderedPoissonWorldlinePath w x (orderedCycleExtendedTime M i)) =
          Fin.snoc (α:=fun _=>Bool) (fun j=>a (x,j)) (a (x,0)) := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last,orderedCycleExtendedTime_last,
          (orderedCyclePath_one w x).mpr (hClose x)]
        have h₀ := congrFun hRead (x,0)
        simpa only [orderedWorldlineRead,orderedWorldlineStepTime,Fin.val_zero,Nat.cast_zero,
          zero_div,orderedCyclePath_zero w hz] using h₀
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact congrFun hRead (x,i)
    have hOut (x : V) := (h x).mp (hWord x)
    refine ⟨funext (fun x=>?_ ),fun z=>?_⟩
    · simpa only [hzero,orderedCyclePath_zero w hz] using (hOut x).1
    · exact (hOut z.1).2 z.2
  · rintro ⟨hSign,hPar⟩
    have hWord (x : V) := (h x).mpr
      ⟨by simpa only [hzero,orderedCyclePath_zero w hz] using congrFun hSign x,
        fun j=>hPar (x,j)⟩
    constructor
    · funext z
      exact (congrFun (hWord z.1) z.2.castSucc).trans (Fin.snoc_castSucc _ _ _)
    · intro x
      apply (orderedCyclePath_one w x).mp
      rw [← orderedCycleExtendedTime_last M]
      exact ((congrFun (hWord x) (Fin.last (M+1))).trans (Fin.snoc_last _ _)).trans (congrFun hSign x).symm

end TFIMCKG
