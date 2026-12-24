module
public import TFIMCKG.OrderedNormalizedFiniteDLR

/-! Elementary bounded Gibbs hypotheses imply the positivity and
integrability premises of the finite conditional-cylinder theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

theorem orderedFiniteWorldlineJointLaw_cylinder_of_bounded
    (ν : Measure A) (η : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure η] [Nonempty A] [Nonempty B]
    (W : A×B→ℝ) (O : B→ℝ) (F : A→ℝ) (S : Set B) (hS : MeasurableSet S)
    (hW : Measurable W) (hO : Measurable O) (hF : Measurable F)
    (bW BW bO BO BF : ℝ) (hbW : 0<bW) (hbO : 0<bO) (hBF : 0≤BF)
    (hWbounds : ∀ w,bW≤W w ∧ W w≤BW) (hObounds : ∀ w,bO≤O w ∧ O w≤BO)
    (hFbound : ∀ w,|F w|≤BF) :
    (∫ q in Prod.snd ⁻¹' S,F q.1 ∂orderedFiniteWorldlineJointLaw ν η W O) =
    (∫ q in Prod.snd ⁻¹' S,orderedFiniteWorldlineInteriorMean ν W F q.2
      ∂orderedFiniteWorldlineJointLaw ν η W O) := by
  have hWp (w) : 0≤W w := hbW.le.trans (hWbounds w).1
  have hOp (w) : 0≤O w := hbO.le.trans (hObounds w).1
  have hBW : 0≤BW := (hWp (Classical.ofNonempty : A×B)).trans (hWbounds _).2
  have hBO : 0≤BO := (hOp (Classical.ofNonempty : B)).trans (hObounds _).2
  have hb {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (f : X→ℝ) (hm : Measurable f) (C : ℝ) (hM : ∀ w,|f w|≤C) :
      Integrable f μ := (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hM w))
  have hD (y : B) : 0<∫ a,W (a,y) ∂ν := by
    have hm := hW.comp (measurable_id.prodMk (measurable_const (a:=y)))
    have hi := hb ν (fun a=>W (a,y)) hm BW (fun a=>by simpa [abs_of_nonneg (hWp (a,y))] using (hWbounds (a,y)).2)
    have hl : bW ≤ ∫ a,W (a,y) ∂ν := by
      simpa using integral_mono (integrable_const bW) hi (fun a=>(hWbounds (a,y)).1)
    exact hbW.trans_le hl
  have hZ :
      0<∫ q,orderedFiniteWorldlineJointDensity W O q ∂ν.prod η := by
    have hm := hW.mul (hO.comp measurable_snd)
    have hi := hb (ν.prod η) (orderedFiniteWorldlineJointDensity W O) hm (BW*BO) (fun q=>by
      simp only [orderedFiniteWorldlineJointDensity,abs_mul,abs_of_nonneg (hWp q),abs_of_nonneg (hOp q.2)]
      exact mul_le_mul (hWbounds q).2 (hObounds q.2).2 (hOp q.2) hBW)
    have hl : bW*bO≤∫ q,orderedFiniteWorldlineJointDensity W O q ∂ν.prod η := by
      simpa using integral_mono (integrable_const (bW*bO)) hi
        (fun q=>mul_le_mul (hWbounds q).1 (hObounds q.2).1 hbO.le (hWp q))
    exact (mul_pos hbW hbO).trans_le hl
  let Q := orderedFiniteWorldlineInteriorMean ν W F
  have hQm : Measurable Q :=
    ((hW.mul (hF.comp measurable_fst)).stronglyMeasurable.integral_prod_left' (μ:=ν)).measurable.div
      ((hW.stronglyMeasurable.integral_prod_left' (μ:=ν)).measurable)
  have hQ (y : B) : |Q y|≤BF := by
    unfold Q orderedFiniteWorldlineInteriorMean
    rw [abs_div,abs_of_pos (hD y)]
    apply (div_le_iff₀ (hD y)).mpr
    have hm := hW.comp (measurable_id.prodMk (measurable_const (a:=y)))
    have hi := hb ν (fun a=>W (a,y)*F a) (hm.mul hF) (BW*BF) (fun a=>by
      rw [abs_mul,abs_of_nonneg (hWp (a,y))]
      exact mul_le_mul (hWbounds (a,y)).2 (hFbound a) (abs_nonneg _) hBW)
    have hj := hb ν (fun a=>BF*W (a,y)) (hm.const_mul BF) (BF*BW) (fun a=>by
      simp only [abs_mul,abs_of_nonneg hBF,abs_of_nonneg (hWp (a,y))]
      exact mul_le_mul_of_nonneg_left (hWbounds (a,y)).2 hBF)
    calc
      _ ≤ ∫ a,|W (a,y)*F a| ∂ν := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=ν) (fun a : A=>W (a,y)*F a)
      _ ≤ ∫ a,BF*W (a,y) ∂ν :=
        integral_mono hi.abs hj (fun a=>by
          rw [abs_mul,abs_of_nonneg (hWp (a,y)),mul_comm BF]
          exact mul_le_mul_of_nonneg_left (hFbound a) (hWp (a,y)))
      _ = _ := integral_const_mul _ _
  let P : B→ℝ := S.indicator 1
  have hPm : Measurable P := measurable_const.indicator hS
  have hP (y : B) : |P y|≤1 := by by_cases he : y∈S <;> simp [P,he]
  have hi {G : A×B→ℝ} (hm : Measurable G) (hG : ∀ q,|G q|≤BF) :
      Integrable (fun q=>(O q.2*P q.2)*(W q*G q)) (ν.prod η) := by
    apply hb _ _ (((hO.comp measurable_snd).mul (hPm.comp measurable_snd)).mul (hW.mul hm)) (BO*(BW*BF))
    intro q
    change |(O q.2 * P q.2) * (W q * G q)| ≤ BO * (BW * BF)
    simp only [abs_mul,abs_of_nonneg (hOp q.2),abs_of_nonneg (hWp q)]
    apply mul_le_mul
    · simpa only [mul_one] using mul_le_mul (hObounds q.2).2 (hP q.2) (abs_nonneg _) hBO
    · exact mul_le_mul (hWbounds q).2 (hG q) (abs_nonneg _) hBW
    · exact mul_nonneg (hWp q) (abs_nonneg _)
    · exact hBO
  exact orderedFiniteWorldlineJointLaw_cylinder ν η W O F S hS hW hO hWp hOp hZ hD
    (hi (hF.comp measurable_fst) (fun _=>hFbound _)) (hi (hQm.comp measurable_snd) (fun _=>hQ _))

end TFIMCKG
