module
public import TFIMCKG.OrderedBoundedFiniteCylinder

/-! Integrate a pointwise comparison of correctly normalized
interior kernels in their actual joint law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal

theorem orderedFiniteWorldlineBoundedInterior_le
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [Nonempty A] [Nonempty B]
    (ν : Measure A) (η : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (W : A×B→ℝ) (O : B→ℝ) (F : A→ℝ)
    (hW : Measurable W) (hO : Measurable O) (hF : Measurable F)
    (bW BW bO BO C : ℝ) (hbW : 0<bW) (hbO : 0<bO)
    (hWB : ∀ q,bW≤W q ∧ W q≤BW) (hOB : ∀ q,bO≤O q ∧ O q≤BO)
    (hFb : ∀ x,|F x|≤1) (hf0 : ∀ x,0≤F x)
    [IsProbabilityMeasure (orderedFiniteWorldlineJointLaw ν η W O)]
    (hC : ∀ y,orderedFiniteWorldlineInteriorMean ν W F y≤C) :
    (∫p,F p.1 ∂orderedFiniteWorldlineJointLaw ν η W O)≤C := by
  let J := orderedFiniteWorldlineJointLaw ν η W O
  have hDLR : (∫p,F p.1 ∂J)=(∫p,orderedFiniteWorldlineInteriorMean ν W F p.2 ∂J) := by
    simpa only [Set.preimage_univ,Measure.restrict_univ] using
      orderedFiniteWorldlineJointLaw_cylinder_of_bounded ν η W O F Set.univ MeasurableSet.univ hW hO hF
      bW BW bO BO 1 hbW hbO (by norm_num) hWB hOB hFb
  have hQb (w : B) : 0≤orderedFiniteWorldlineInteriorMean ν W F w ∧
      orderedFiniteWorldlineInteriorMean ν W F w≤1 := by
    let Aμ := fun a : A=>W (a,w)
    have hAm : Measurable Aμ := hW.comp (measurable_id.prodMk measurable_const)
    have hAi : Integrable Aμ ν := (integrable_const (BW)).mono' hAm.aestronglyMeasurable
      (ae_of_all _ (fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg
        (hbW.le.trans (hWB (a,w)).1)]; exact (hWB (a,w)).2))
    have hp : 0<∫a,Aμ a ∂ν := hbW.trans_le (by
      simpa using integral_mono (integrable_const (bW)) hAi (fun a=>(hWB (a,w)).1))
    have hf1 (a : A) : F a≤1 := (le_abs_self _).trans (hFb a)
    have hi : Integrable (fun a=>Aμ a*F a) ν := (integrable_const (BW)).mono'
      (hAm.mul hF).aestronglyMeasurable (ae_of_all _ (fun a=>by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hbW.le.trans (hWB (a,w)).1)]
        exact (mul_le_of_le_one_right (hbW.le.trans (hWB (a,w)).1) (hFb a)).trans (hWB (a,w)).2))
    constructor
    · exact div_nonneg (integral_nonneg (fun a=>mul_nonneg (hbW.le.trans (hWB (a,w)).1) (hf0 a))) hp.le
    · apply (div_le_iff₀ hp).mpr
      rw [one_mul]
      exact integral_mono hi hAi (fun a=>mul_le_of_le_one_right (hbW.le.trans (hWB (a,w)).1) (hf1 a))
  have hQm : Measurable (fun w=>orderedFiniteWorldlineInteriorMean ν W F w) := by
    unfold orderedFiniteWorldlineInteriorMean
    exact ((hW.mul (hF.comp measurable_fst)).stronglyMeasurable.integral_prod_left' (μ:=ν)).measurable.div
      ((hW.stronglyMeasurable.integral_prod_left' (μ:=ν)).measurable)
  have hQi : Integrable (fun p : A×B=>orderedFiniteWorldlineInteriorMean ν W F p.2) J :=
    (integrable_const (1:ℝ)).mono' (hQm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ (fun p=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hQb p.2).1]
      exact (hQb p.2).2))
  change (∫p,F p.1 ∂J)≤C
  rw [hDLR]
  simpa using integral_mono hQi (integrable_const C) (fun p=>hC p.2)

end TFIMCKG
