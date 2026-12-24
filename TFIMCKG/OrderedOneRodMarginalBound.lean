module
public import TFIMCKG.OrderedNormalizedFiniteDLR
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Uniform local marginal comparison. The arbitrarily large exterior
factor cancels from the bound; only the local energy oscillation is
charged. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical ENNReal

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

theorem orderedJointGibbs_firstMarginal_le
    (ν : Measure A) (η : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (W : A×B→ℝ) (O : B→ℝ) (hW : Measurable W) (hO : Measurable O)
    (bW BW bO BO : ℝ) (hbW : 0<bW) (hBW : 0≤BW) (hbO : 0<bO)
    (hWB : ∀ q,bW≤W q ∧ W q≤BW) (hOB : ∀ y,bO≤O y ∧ O y≤BO) :
    (orderedFiniteWorldlineJointLaw ν η W O).map Prod.fst ≤
      ENNReal.ofReal (BW/bW) • ν := by
  let D := orderedFiniteWorldlineJointDensity W O
  let Z := ∫q,D q ∂ν.prod η
  let U := ∫y,O y ∂η
  let f : B→ℝ≥0∞ := fun y=>ENNReal.ofReal (O y/U)
  let θ := η.withDensity f
  have hOp (y) : 0≤O y := hbO.le.trans (hOB y).1
  have hI : Integrable O η := (integrable_const BO).mono' hO.aestronglyMeasurable
    (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (hOp y)]; exact (hOB y).2))
  have hU : 0<U := hbO.trans_le (by
    unfold U
    simpa using integral_mono (integrable_const bO) hI (fun y=>(hOB y).1))
  have hDi : Integrable D (ν.prod η) :=
    (integrable_const (BW*BO)).mono' (hW.mul (hO.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ (fun q=>by
        change ‖W q*O q.2‖≤BW*BO
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hbW.le.trans (hWB q).1) (hOp q.2))]
        exact mul_le_mul (hWB q).2 (hOB q.2).2 (hOp q.2) hBW))
  have hZ : bW*U≤Z := by
    have hL : Integrable (fun q : A×B=>bW*O q.2) (ν.prod η) := (hI.comp_snd ν).const_mul bW
    calc
      _ = ∫q : A×B,bW*O q.2 ∂ν.prod η := by
        rw [integral_const_mul,integral_fun_snd]
        simp [U,measureReal_def]
      _ ≤ _ := integral_mono hL hDi (fun q=>mul_le_mul_of_nonneg_right (hWB q).1 (hOp q.2))
  have hZp : 0<Z := (mul_pos hbW hU).trans_le hZ
  have hf : Measurable f := (hO.div_const U).ennreal_ofReal
  let _ : IsProbabilityMeasure θ := by
    constructor
    rw [show θ = η.withDensity f from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hN : Integrable (fun y=>O y/U) η := hI.div_const U
    change (∫⁻ y,ENNReal.ofReal (O y/U) ∂η)=1
    rw [←ofReal_integral_eq_lintegral_ofReal hN (ae_of_all _ fun y=>div_nonneg (hOp y) hU.le),
      integral_div,show (∫ y,O y ∂η)=U from rfl,div_self hU.ne',ENNReal.ofReal_one]
  have hD : orderedFiniteWorldlineJointLaw ν η W O ≤
      (ENNReal.ofReal (BW/bW)) • (ν.prod θ) := by
    unfold orderedFiniteWorldlineJointLaw θ
    rw [prod_withDensity_right hf]
    change _ ≤ ENNReal.ofReal (BW/bW) • (ν.prod η).withDensity (f∘Prod.snd)
    rw [←withDensity_smul _ (hf.comp measurable_snd)]
    apply withDensity_mono
    refine ae_of_all _ (fun q=>?_ )
    change ENNReal.ofReal ((W q*O q.2)/Z)≤
      ENNReal.ofReal (BW/bW)*ENNReal.ofReal (O q.2/U)
    rw [←ENNReal.ofReal_mul (div_nonneg hBW hbW.le)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (BW*O q.2)/Z :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hWB q).2 (hOp q.2)) hZp.le
      _ ≤ (BW*O q.2)/(bW*U) := div_le_div_of_nonneg_left (mul_nonneg hBW (hOp q.2))
        (mul_pos hbW hU) hZ
      _ = _ := by rw [div_mul_div_comm]
  have hp := Measure.map_mono hD measurable_fst
  rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,measure_univ,one_smul] at hp
  exact hp

end TFIMCKG
