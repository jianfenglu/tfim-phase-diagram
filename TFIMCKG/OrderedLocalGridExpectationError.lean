module
public import TFIMCKG.OrderedLocalPhysicalGridApproximants

/-! A first moment of the physical jump count pays both weighted
mesh errors. The cut count lives on the true sample space and need
not be identified as a rational-path counting function. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators Topology

variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]

theorem orderedLocalGrid_setIntegral_error_of_mapped
    (μ : Measure Ω) (R : Ω→A) (hR : Measurable R)
    (F G : A→ℝ) (hF : Integrable F (μ.map R)) (hG : Integrable G (μ.map R))
    (D : Set A) (hD : MeasurableSet D)
    (N : Ω→ℝ) (hN : Integrable N μ) (hN0 : ∀ᵐ ω ∂μ,0≤N ω)
    (L J : ℝ) (hL : 0≤L) (hJ : ∫ω,N ω ∂μ≤J)
    (hErr : ∀ᵐ ω ∂μ,|F (R ω)-G (R ω)|≤L*N ω) :
    |(∫ x in D,F x ∂μ.map R)-(∫ x in D,G x ∂μ.map R)|≤L*J := by
  rw [setIntegral_map hD hF.aestronglyMeasurable hR.aemeasurable,
    setIntegral_map hD hG.aestronglyMeasurable hR.aemeasurable]
  let E := R ⁻¹' D
  have hFc := hF.comp_measurable hR
  have hGc := hG.comp_measurable hR
  have he : (∫ω in E,F (R ω)-G (R ω) ∂μ) =
      (∫ω in E,F (R ω) ∂μ)-(∫ω in E,G (R ω) ∂μ) :=
    integral_sub hFc.integrableOn hGc.integrableOn
  rw [←he]
  calc
    _ ≤ ∫ ω in E,|F (R ω)-G (R ω)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ:=μ.restrict E) (fun ω=>F (R ω)-G (R ω))
    _ ≤ ∫ω in E,L*N ω ∂μ :=
      integral_mono_ae (hFc.sub hGc).abs.integrableOn (hN.const_mul L).integrableOn
        (ae_restrict_of_ae hErr)
    _ ≤ ∫ω,L*N ω ∂μ :=
      setIntegral_le_integral (hN.const_mul L) (hN0.mono (fun _ h=>mul_nonneg hL h))
    _ = L*(∫ω,N ω ∂μ) := integral_const_mul _ _
    _ ≤ L*J := mul_le_mul_of_nonneg_left hJ hL

end TFIMCKG
