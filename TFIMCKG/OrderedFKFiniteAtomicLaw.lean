module
public import TFIMCKG.OrderedFiniteContourCost
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Convert the normalized real FK sums to the corresponding
finite discrete measure needed by the dyadic and Hölder estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators ENNReal

variable {Ω : Type*} [Fintype Ω]

section Measure
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def orderedFKAtomicMeasure (w : Ω→ℝ) : Measure Ω :=
  ∑ x,ENNReal.ofReal (w x) • Measure.dirac x

theorem orderedFKAtomic_lintegral (w : Ω→ℝ) (hw : ∀ x,0≤w x) (f : Ω→ℝ)
    (hf : ∀ x,0≤f x) :
    (∫⁻ x,ENNReal.ofReal (f x) ∂orderedFKAtomicMeasure w)=
      ENNReal.ofReal (∑ x,w x*f x) := by
  unfold orderedFKAtomicMeasure
  rw [lintegral_finsetSum_measure,ENNReal.ofReal_sum_of_nonneg (fun x _=>mul_nonneg (hw x) (hf x))]
  apply Finset.sum_congr rfl
  intro x _
  simp [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (hw x)]

theorem orderedFKAtomic_apply (w : Ω→ℝ) (hw : ∀ x,0≤w x) (P : Ω→Prop) :
    orderedFKAtomicMeasure w {x | P x}=ENNReal.ofReal (orderedMeasuredEventMass w P) := by
  let f (x : Ω) : ℝ := if P x then 1 else 0
  have h := orderedFKAtomic_lintegral w hw f (by intro x; unfold f; split <;> norm_num)
  have hf : (fun x=>ENNReal.ofReal (f x)) =
      (Set.indicator {x | P x} (fun _=>1) : Ω→ℝ≥0∞) := by
    funext x
    by_cases hx : P x <;> simp [f,hx]
  rw [hf,lintegral_indicator (Set.Countable.measurableSet (Set.to_countable _)),lintegral_const,
    one_mul] at h
  rw [Measure.restrict_apply_univ] at h
  refine h.trans ?_
  apply congrArg ENNReal.ofReal
  unfold orderedMeasuredEventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [f,hx]

theorem orderedFKAtomic_real (w : Ω→ℝ) (hw : ∀ x,0≤w x) (P : Ω→Prop) :
    (orderedFKAtomicMeasure w).real {x | P x}=orderedMeasuredEventMass w P := by
  unfold Measure.real
  rw [orderedFKAtomic_apply w hw P,ENNReal.toReal_ofReal (orderedMeasuredEventMass_nonneg w hw P)]

end Measure

def orderedFKConditionalAtoms (w : Ω→ℝ) (A : Ω→Prop) (x : Ω) : ℝ :=
  (if A x then w x else 0) / orderedMeasuredEventMass w A

theorem orderedFKConditionalAtoms_nonneg (w : Ω→ℝ) (hw : ∀ x,0≤w x) (A : Ω→Prop) :
    ∀ x,0≤orderedFKConditionalAtoms w A x := by
  intro x
  apply div_nonneg _ (orderedMeasuredEventMass_nonneg w hw A)
  by_cases h : A x <;> simp [h,hw x]

theorem orderedFKConditionalAtoms_sum (w : Ω→ℝ) (A : Ω→Prop)
    (hA : 0<orderedMeasuredEventMass w A) :
    (∑ x,orderedFKConditionalAtoms w A x)=1 := by
  unfold orderedFKConditionalAtoms
  rw [←Finset.sum_div]
  exact div_self hA.ne'

theorem orderedFKConditionalAtoms_event (w : Ω→ℝ) (A P : Ω→Prop) :
    orderedMeasuredEventMass (orderedFKConditionalAtoms w A) P=orderedMeasuredCondMass w A P := by
  unfold orderedMeasuredCondMass
  unfold orderedMeasuredEventMass orderedFKConditionalAtoms
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hP : P x <;> by_cases hA : A x <;> simp [hP,hA,orderedMeasuredEventMass]

end TFIMCKG
