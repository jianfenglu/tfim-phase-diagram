module
public import TFIMCKG.OrderedAmbientPaddedPhysicalSupport

/-! The normalized original signed kernel is bounded by the observed
test bound, even though its unnormalized weights may be large. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators

theorem orderedTiltMean_abs_le_of_bounded {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (E F : Ω→ℝ)
    (hE : Measurable E) (hF : Measurable F) (B C : ℝ) (hB : 0≤B)
    (hEb : ∀ a,|E a|≤C) (hFb : ∀ a,|F a|≤B) :
    |orderedWorldlineTiltMean ν E F|≤B := by
  let W := Real.exp∘E
  have hW : Measurable W := Real.measurable_exp.comp hE
  have hWb (a) : W a≤Real.exp C := Real.exp_le_exp.mpr (abs_le.mp (hEb a)).2
  have hW0 (a) : 0≤W a := (Real.exp_pos _).le
  have hWi : Integrable W ν :=
    (integrable_const (Real.exp C)).mono' hW.aestronglyMeasurable (ae_of_all _ (fun a=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hW0 a)]; exact hWb a))
  have hProd : Integrable (fun a=>W a*F a) ν :=
    (integrable_const (Real.exp C*B)).mono' (hW.mul hF).aestronglyMeasurable (ae_of_all _ (fun a=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hW0 a)]
      exact mul_le_mul (hWb a) (hFb a) (abs_nonneg _) (Real.exp_pos _).le))
  have hz : 0<∫a,W a ∂ν := (Real.exp_pos (-C)).trans_le (by
    simpa using integral_mono (integrable_const (Real.exp (-C))) hWi
      (fun a=>Real.exp_le_exp.mpr (abs_le.mp (hEb a)).1))
  change |(∫a,W a*F a ∂ν)/(∫a,W a ∂ν)|≤B
  rw [abs_div,abs_of_pos hz]
  apply (div_le_iff₀ hz).mpr
  calc
    _ ≤ ∫a,|W a*F a| ∂ν := by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ:=ν) (fun a=>W a*F a)
    _ ≤ ∫a,B*W a ∂ν := integral_mono hProd.abs (hWi.const_mul B) (fun a=>by
      rw [abs_mul,abs_of_nonneg (hW0 a),mul_comm B]
      exact mul_le_mul_of_nonneg_left (hFb a) (hW0 a))
    _ = _ := integral_const_mul _ _

variable {V E H : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]

theorem orderedActualRationalInteriorKernel_bound_read
    (g : ℝ≥0) (s d : E→V) (c : H→V) (K : ℝ)
    (T : OrderedRationalRodArray V→ℝ) (hT : Measurable T)
    (B : ℝ) (hB : 0≤B) (hTB : ∀ X,|T X|≤B)
    (q : H→ℝ→Bool) (hq : ∀ j,OrderedFiniteJump (fun t=>spin (q j t))) :
    |orderedActualRationalInteriorKernel g s d c K T (orderedWorldlineRationalRead q)|≤B := by
  rw [orderedActualRationalInteriorKernel_read g s d c K T q hq]
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  let U := OrderedPoissonWorldlineSample V
  let E' (w : U) := orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) q
  let F (w : U) := T (orderedWorldlineRationalRead (orderedPoissonWorldlinePath w))
  have hE' : Measurable E' := (Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K q hq)).measEnergy
  have hF : Measurable F :=
    hT.comp (Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 (z.2.val:ℝ)))
  exact orderedTiltMean_abs_le_of_bounded ν E' F hE' hF B _ hB
    (fun w=>orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) q) (fun _=>hTB _)

end TFIMCKG
