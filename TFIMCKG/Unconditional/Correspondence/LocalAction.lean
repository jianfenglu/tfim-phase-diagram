module

public import TFIMCKG.Unconditional.Correspondence.Resampling
public import TFIMCKG.NewResults.Walls.Incidence
import TFIMCKG.CriticalSimonTorusEmbedding

/-!
# Locality of the trajectory update

At a fixed exterior, the full action after resampling a trajectory equals
its interaction with the neighboring trajectories plus a constant.
Each geometric bond occurs once, with no orientation factor.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory

variable {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L)

/-- The exponent in the single-trajectory conditional density. -/
def rodNeighborAction (P : Site L → ℝ → Bool) (η : ℝ → Bool) : ℝ :=
  K * ∫ t in (0:ℝ)..1, spin (η t) * ∑ y, if adjacent b x y then spin (P y t) else 0

private theorem rodNeighborAction_sum (P : Site L → ℝ → Bool) (η : ℝ → Bool)
    (hP : ∀ y, OrderedFiniteJump (fun t => spin (P y t)))
    (hη : OrderedFiniteJump (fun t => spin (η t))) :
    rodNeighborAction b K x P η =
      K * ∑ y, if adjacent b x y then (∫ t in (0:ℝ)..1, spin (η t) * spin (P y t)) else 0 := by
  unfold rodNeighborAction
  simp_rw [show ∀ t : ℝ, spin (η t) * (∑ y, if adjacent b x y then spin (P y t) else 0) =
    ∑ y, spin (η t) * (if adjacent b x y then spin (P y t) else 0) from fun t => Finset.mul_sum _ _ _]
  congr 1
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : adjacent b x y <;> simp [hy]
  · intro y _
    by_cases hy : adjacent b x y
    · simp only [hy, ↓reduceIte]
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)]
      change Integrable _ halfOpenCircleVolume
      have h1 := (measurable_of_countable spin).comp (orderedFiniteJump_bool_measurable η hη)
      have h2 := (measurable_of_countable spin).comp (orderedFiniteJump_bool_measurable (P y) (hP y))
      refine (integrable_const (1:ℝ)).mono' (h1.mul h2).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      have h (a : Bool) : |spin a| = 1 := by cases a <;> norm_num [spin]
      simp [Real.norm_eq_abs, h]
    · simp [hy]

private theorem rodNeighborAction_edges (P : Site L → ℝ → Bool) (η : ℝ → Bool)
    (hP : ∀ y, OrderedFiniteJump (fun t => spin (P y t)))
    (hη : OrderedFiniteJump (fun t => spin (η t))) :
    rodNeighborAction b K x P η =
      K * ∑ e : SpinSpatialBond L b,
        ((if spinSpatialSrc e = x then
          (∫ t in (0:ℝ)..1, spin (η t) * spin (P (spinSpatialDst e) t)) else 0) +
         (if spinSpatialDst e = x then
          (∫ t in (0:ℝ)..1, spin (η t) * spin (P (spinSpatialSrc e) t)) else 0)) := by
  rw [rodNeighborAction_sum b K x P η hP hη]
  rw [← sum_adjacent_eq_sum_bonds b (fun i j => if i = x then
      (∫ t in (0:ℝ)..1, spin (η t) * spin (P j t)) else 0)]
  congr 1
  symm
  rw [Finset.sum_eq_single x]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Exact change in the action. Only bonds incident to the updated site remain. -/
theorem rod_action_update (P : Site L → ℝ → Bool) (η : ℝ → Bool)
    (hP : ∀ y, OrderedFiniteJump (fun t => spin (P y t)))
    (hη : OrderedFiniteJump (fun t => spin (η t))) :
    orderedWorldlineSignedEnergy (spinSpatialSrc (b := b)) spinSpatialDst
      (Empty.elim : Empty → Site L) K (Function.update P x η) Empty.elim -
    orderedWorldlineSignedEnergy (spinSpatialSrc (b := b)) spinSpatialDst
      (Empty.elim : Empty → Site L) K P Empty.elim =
    rodNeighborAction b K x P η - rodNeighborAction b K x P (P x) := by
  rw [rodNeighborAction_edges b K x P η hP hη,
    rodNeighborAction_edges b K x P (P x) hP (hP x)]
  simp only [orderedWorldlineSignedEnergy, Fintype.sum_empty, add_zero, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne : spinSpatialSrc e ≠ spinSpatialDst e :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (simonSpatial_adjacent_of_bond e)).1
  by_cases ha : spinSpatialSrc e = x
  · have hb : spinSpatialDst e ≠ x := fun he => hne (ha.trans he.symm)
    simp [ha, hb, Function.update_of_ne]
  by_cases hb : spinSpatialDst e = x
  · simp [ha, hb, Function.update_of_ne, mul_comm]
  · simp [ha, hb, Function.update_of_ne]

/-- Reading a replaced path is the same as replacing the whole readout. -/
theorem rodReplace_read (P : Site L → ℝ → Bool) (η : ℝ → Bool) :
    rodReplace x (orderedWorldlineRealRead P) (fun t => η t.val) =
      orderedWorldlineRealRead (Function.update P x η) := by
  funext z
  by_cases h : z.1 = x <;> simp [orderedWorldlineRealRead, rodReplace, h, Function.update_of_ne]

/-- On a finite-jump sample the measurable action of the updated array
splits into a constant and the physical local action. -/
theorem rod_read_action_update (P : Site L → ℝ → Bool) (η : ℝ → Bool)
    (hP : ∀ y, OrderedFiniteJump (fun t => spin (P y t)))
    (hη : OrderedFiniteJump (fun t => spin (η t))) :
    let A := orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
      (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal
    A (rodReplace x (orderedWorldlineRealRead P) (fun t => η t.val)) =
      (A (orderedWorldlineRealRead P) - rodNeighborAction b K x P (P x)) +
        rodNeighborAction b K x P η := by
  intro A
  have hU (y : Site L) : OrderedFiniteJump (fun t => spin (Function.update P x η y t)) := by
    by_cases hy : y = x
    · simpa [hy] using hη
    · simpa [hy, Function.update_of_ne] using hP y
  have hA (Q : Site L → ℝ → Bool) (hQ : ∀ y, OrderedFiniteJump (fun t => spin (Q y t))) :
      A (orderedWorldlineRealRead Q) =
        orderedWorldlineSignedEnergy (spinSpatialSrc (b := b)) spinSpatialDst
          (Empty.elim : Empty → Site L) K Q Empty.elim :=
    orderedRationalWorldlineEnergy_read _ _ _ _ _ Q hQ (fun j => j.elim)
  rw [rodReplace_read, hA _ hU, hA P hP]
  linarith only [rod_action_update b K x P η hP hη]

end TFIMCKG
