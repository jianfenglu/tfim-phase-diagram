module

public import TFIMCKG.OrderedMarkedPoissonCircle
public import TFIMCKG.OrderedMeshMarkedLaw
public import Mathlib.Data.Finset.Sort

/-! The actual grid occupancy of one bounded-time mark sample eventually
has exactly the same marked phase graph as the continuous sample. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators NNReal Topology

variable {I : Type*} [Fintype I] [MeasurableSpace I]

/-- Occupancy of a typed time cell, not an independent re-draw. -/
def circleSampleGridBits {n : ℕ} (z : Fin n → I × ℝ) (M : ℕ)
    (c : I × Fin (M+1)) : Bool :=
  decide (0 < markAllocationCounts n (markedPoissonCircleCell M ∘ z) c)

/-- Occupancy at the exact real times; queried endpoint times carry no
physical marks unless a mark really occurs there. -/
def circleSampleMarkedBits {n L : ℕ} (z : Fin n → I × ℝ) (t : Fin (L+1) → ℝ)
    (c : I × Fin (L+1)) : Bool :=
  decide (∃ j : Fin n, (z j).1 = c.1 ∧ (z j).2 = t c.2)

omit [Fintype I] [MeasurableSpace I] in
private theorem circleGridBit_iff {n M : ℕ} (z : Fin n → I × ℝ) (c : I × Fin (M+1)) :
    circleSampleGridBits z M c = true ↔
      ∃ j : Fin n, (z j).1 = c.1 ∧ halfOpenCircleCell M (z j).2 = c.2 := by
  unfold circleSampleGridBits markAllocationCounts
  rw [decide_eq_true_eq,Finset.card_pos]
  simp [Finset.Nonempty,markedPoissonCircleCell,Prod.ext_iff]

private theorem circleCell_val (M : ℕ) (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
    (halfOpenCircleCell M t).val = (fkTimeBin (M+1) t).toNat := by
  unfold halfOpenCircleCell
  rw [dite_eq_left ht]

omit [Fintype I] [MeasurableSpace I] in
/-- For a finite strictly ordered mark/observation list, the actual
grid bits agree with the deterministic marked-phase bits on all
sufficiently fine meshes. The dummy terminal phase is placed at time 1
and has no marks. -/
theorem eventually_circleSampleGridBits_eq_marked {n L : ℕ} (z : Fin n → I × ℝ)
    (t : Fin L → ℝ) (ht : StrictMono t) (hl : ∀ i, t i ∈ Set.Ico (0:ℝ) 1)
    (hmark : ∀ j : Fin n, ∃ i : Fin L, t i = (z j).2) :
    let t' : Fin (L+1) → ℝ := Fin.snoc (α := fun _ => ℝ) t 1
    ∀ᶠ M : ℕ in atTop, ∃ m : Fin (L+1) → Fin (M+1), StrictMono m ∧
      m (Fin.last L) = Fin.last M ∧
      (∀ i : Fin L, m i.castSucc = halfOpenCircleCell M (t i)) ∧
      circleSampleGridBits z M =
        meshMarkedBits m (circleSampleMarkedBits z t') := by
  dsimp only
  filter_upwards [eventually_exists_uniformMarkedBins t ht hl] with M ⟨m,hm,hmx,hMb⟩
  have hval (i : Fin L) : m i.castSucc = halfOpenCircleCell M (t i) :=
    Fin.ext ((hMb i).trans (circleCell_val M (t i) (hl i)).symm)
  refine ⟨m,hm,hmx,hval,?_⟩
  funext c
  have he : circleSampleGridBits z M c = true ↔
      meshMarkedBits m (circleSampleMarkedBits z (Fin.snoc (α := fun _ => ℝ) t 1)) c = true := by
    rw [circleGridBit_iff]
    unfold meshMarkedBits
    simp only [decide_eq_true_eq,circleSampleMarkedBits]
    constructor
    · rintro ⟨j,hj,hcell⟩
      obtain ⟨i,hi⟩ := hmark j
      refine ⟨i.castSucc,?_,?_⟩
      · rw [hval i,hi,hcell]
      · exact ⟨j,hj,by simpa using hi.symm⟩
    · rintro ⟨i,hi,j,hj,hji⟩
      refine ⟨j,hj,?_⟩
      induction i using Fin.lastCases with
      | last =>
        obtain ⟨l,hl'⟩ := hmark j
        have hzz : (z j).2 < 1 := by rw [← hl']; exact (hl l).2
        have h1 : (z j).2 = 1 := by simpa using hji
        linarith
      | cast i =>
        have hzz : (z j).2 = t i := by simpa using hji
        rw [hzz,← hval i,hi]
  exact Bool.eq_iff_iff.mpr he

/-- Almost every common typed Poisson sample admits an ordered finite
time description including any requested finite set of temporal endpoints.
On this common sample all sufficiently fine meshes use the same ordering. -/
theorem markedPoissonCircle_ae_gridRep (r : ℝ≥0) (p : I → ℝ≥0)
    (hp : ∑ i, p i = 1) (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p,
      ∃ L : ℕ, ∃ t : Fin L → ℝ, StrictMono t ∧
        (∀ i, t i ∈ Set.Ico (0:ℝ) 1) ∧
        (∀ q ∈ Q, q ∈ Set.range t) ∧
        (∀ j : Fin w.1, (w.2 j).2 ∈ Set.range t) ∧
        ∀ᶠ M : ℕ in atTop, ∃ m : Fin (L+1) → Fin (M+1),
          StrictMono m ∧ m (Fin.last L) = Fin.last M ∧
          (∀ i : Fin L, m i.castSucc = halfOpenCircleCell M (t i)) ∧
          circleSampleGridBits w.2 M =
            meshMarkedBits m (circleSampleMarkedBits w.2 (Fin.snoc (α := fun _ => ℝ) t 1)) := by
  filter_upwards [markedPoissonCircle_ae_timeSupport r p hp Q] with w hw
  let S := Q ∪ Finset.univ.image (fun j : Fin w.1 => (w.2 j).2)
  let t := S.orderEmbOfFin (k := S.card) rfl
  have hsur : Set.range t = S := S.range_orderEmbOfFin rfl
  have ht (i : Fin S.card) : t i ∈ Set.Ico (0:ℝ) 1 := by
    have hi : t i ∈ S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ (hw j).1
  have hmark (j : Fin w.1) : (w.2 j).2 ∈ Set.range t := by
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  refine ⟨S.card,t,t.strictMono,ht,?_,hmark,eventually_circleSampleGridBits_eq_marked w.2 t t.strictMono ht hmark⟩
  intro q hq
  rw [hsur]
  exact Finset.mem_union_left _ hq

end TFIMCKG
