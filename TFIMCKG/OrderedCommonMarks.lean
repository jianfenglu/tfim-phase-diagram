module

public import TFIMCKG.OrderedPoissonSplitting
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Canonical common finite marked-point sample space: first draw a
Poisson total count, then iid samples from one common location law.
The process is defined on a single space independently of mesh size. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

abbrev PoissonIIDMarks (A : Type*) := Σ n : ℕ, Fin n → A

variable {A : Type*} [MeasurableSpace A]

theorem measurable_markList_insert (n : ℕ) :
    Measurable (fun v : Fin n → A => (⟨n,v⟩ : PoissonIIDMarks A)) := by
  apply Measurable.of_le_map
  change (⨅ k : ℕ, (inferInstance : MeasurableSpace (Fin k → A)).map (Sigma.mk k)) ≤
    (inferInstance : MeasurableSpace (Fin n → A)).map (Sigma.mk n)
  exact iInf_le _ n

theorem measurable_markList_iff {B : Type*} [MeasurableSpace B]
    (f : PoissonIIDMarks A → B) :
    Measurable f ↔ ∀ n, Measurable (f ∘ Sigma.mk n) := by
  constructor
  · exact fun h n => h.comp (measurable_markList_insert n)
  · intro h s hs
    change @MeasurableSet (PoissonIIDMarks A)
      (⨅ k : ℕ, (inferInstance : MeasurableSpace (Fin k → A)).map (Sigma.mk k)) (f⁻¹' s)
    rw [MeasurableSpace.measurableSet_iInf]
    intro n
    change MeasurableSet ((f ∘ Sigma.mk n) ⁻¹' s)
    exact h n hs

def poissonIIDMarkLaw (rate : ℝ≥0) (μ : Measure A) : Measure (PoissonIIDMarks A) :=
  Measure.sum (fun n : ℕ => poissonMeasure rate {n} •
    (Measure.pi (fun _ : Fin n => μ)).map (Sigma.mk n))

theorem measurable_poissonIIDTotal : Measurable (fun z : PoissonIIDMarks A => z.1) := by
  apply (measurable_markList_iff _).mpr
  intro n
  exact measurable_const

/-- The common marked process has precisely its expected Poisson total
count, not merely the right first moment. -/
theorem poissonIID_total_hasLaw (rate : ℝ≥0) (μ : Measure A) [IsProbabilityMeasure μ] :
    HasLaw (fun z : PoissonIIDMarks A => z.1) (poissonMeasure rate) (poissonIIDMarkLaw rate μ) := by
  refine ⟨measurable_poissonIIDTotal.aemeasurable,?_⟩
  unfold poissonIIDMarkLaw
  rw [Measure.map_sum measurable_poissonIIDTotal.aemeasurable]
  have h (n : ℕ) :
      Measure.map (fun z : PoissonIIDMarks A => z.1)
        (poissonMeasure rate {n} • Measure.map (Sigma.mk n) (Measure.pi fun _ : Fin n => μ)) =
      poissonMeasure rate {n} • Measure.dirac n := by
    rw [Measure.map_smul _ measurable_poissonIIDTotal.aemeasurable,
      Measure.map_map measurable_poissonIIDTotal (measurable_markList_insert n)]
    change poissonMeasure rate {n} •
        (Measure.pi fun _ : Fin n => μ).map (fun _ => n) = _
    rw [Measure.map_const,measure_univ,one_smul]
  simp_rw [h,Measure.sum_smul_dirac]

instance poissonIIDMarkLaw_isProbabilityMeasure (rate : ℝ≥0) (μ : Measure A) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (poissonIIDMarkLaw rate μ) := by
  have h := (poissonIID_total_hasLaw rate μ).map_eq
  exact ⟨by
    have hh := congrArg (fun m : Measure ℕ => m Set.univ) h
    simpa [Measure.map_apply measurable_poissonIIDTotal (by simp : MeasurableSet (Set.univ : Set ℕ))]
      using hh⟩

/-- An almost-sure property of an individual location holds for all marks
of the same finite random sample, independently of the Poisson rate. -/
theorem poissonIID_ae_allMarks (rate : ℝ≥0) (μ : Measure A) [IsProbabilityMeasure μ]
    (P : A → Prop) (hm : MeasurableSet {x | P x}) (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂poissonIIDMarkLaw rate μ, ∀ i : Fin z.1, P (z.2 i) := by
  let F : PoissonIIDMarks A → Prop := fun z => ∀ i : Fin z.1, P (z.2 i)
  have hfm : Measurable F := by
    apply (measurable_markList_iff F).mpr
    intro n
    apply measurableSet_setOfPred.mp
    have he : {x : Fin n → A | F ⟨n,x⟩} =
        ⋂ i : Fin n, (fun x : Fin n → A => x i) ⁻¹' {y | P y} := by
      ext x
      simp [F]
    change MeasurableSet {x : Fin n → A | F ⟨n,x⟩}
    rw [he]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) hm)
  change ∀ᵐ z ∂poissonIIDMarkLaw rate μ, F z
  unfold poissonIIDMarkLaw
  apply Measure.ae_sum_iff.mpr
  intro n
  apply Measure.ae_smul_measure ?_ _
  apply (ae_map_iff (measurable_markList_insert n).aemeasurable hfm.setOf).mpr
  change ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ i : Fin n, P (x i)
  apply ae_all_iff.mpr
  intro i
  have h := (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
  apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
  rw [h]
  exact hP

end TFIMCKG
