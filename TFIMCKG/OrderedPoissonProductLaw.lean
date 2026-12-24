module

public import TFIMCKG.OrderedBernoulliCoupling
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The exact independent counting law behind a finite Poisson grid.
Bridges and ghosts open on occupancy; temporal links close on occupancy. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal

variable {I : Type*} [Fintype I]

def markedCellOpen (isDeath : Bool) (k : ℕ) : Bool :=
  if isDeath then decide (k = 0) else decide (k ≠ 0)

def markedCellOpenProbability (isDeath : Bool) (r : ℝ≥0) : ℝ :=
  if isDeath then 1 - poissonOccupied r else poissonOccupied r

/-- A genuine Poisson cell supplies the exact open/closed law, with distinct
treatment for an occupied death and an occupied bridge. -/
theorem poissonMeasure_markedCellOpen (isDeath b : Bool) (r : ℝ≥0) :
    (poissonMeasure r).real {n : ℕ | markedCellOpen isDeath n = b} =
      bernoulliBitMass (markedCellOpenProbability isDeath r) b := by
  cases isDeath
  · simpa [markedCellOpen,markedCellOpenProbability,bernoulliBitMass] using poissonMeasure_bit_real r b
  · cases b
    · have he : {n : ℕ | markedCellOpen true n = false} = {n : ℕ | n ≠ 0} := by
        ext n
        simp [markedCellOpen]
      rw [he,poissonMeasure_occupied_real]
      simp [bernoulliBitMass,markedCellOpenProbability]
    · have he : {n : ℕ | markedCellOpen true n = true} = ({0} : Set ℕ) := by
        ext n
        simp [markedCellOpen]
      rw [he, ProbabilityTheory.poissonMeasure_real_singleton]
      simp [bernoulliBitMass,markedCellOpenProbability,poissonOccupied]

/-- For the actual product of independent Poisson cell counts, full
thresholded configuration probabilities equal the Bernoulli product
mass exactly. This applies to all fixed-volume temporal, spatial and
ghost cells at once. -/
theorem poissonProduct_markedConfiguration (isDeath : I → Bool) (r : I → ℝ≥0) (a : I → Bool) :
    (Measure.pi (fun i => poissonMeasure (r i))).real
      {n : I → ℕ | ∀ i, markedCellOpen (isDeath i) (n i) = a i} =
    bernoulliProductMass (fun i => markedCellOpenProbability (isDeath i) (r i)) a := by
  let S := fun i => {n : ℕ | markedCellOpen (isDeath i) n = a i}
  have he : {n : I → ℕ | ∀ i, markedCellOpen (isDeath i) (n i) = a i} = Set.pi Set.univ S := by
    ext n
    simp [S]
  rw [he,measureReal_def,Measure.pi_pi, ENNReal.toReal_prod]
  unfold bernoulliProductMass
  apply Finset.prod_congr rfl
  intro i _
  exact poissonMeasure_markedCellOpen (isDeath i) (a i) (r i)

end TFIMCKG
