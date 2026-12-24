module
public import TFIMCKG.OrderedWorldlineExteriorSigma
public import TFIMCKG.OrderedThermodynamicCylinderDLR

/-! Transfer a conditional identity to an actual source law, even when
the source conditioning sigma agrees with the coordinate pullback only
modulo source-null sets. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]

structure OrderedConditionalSigmaPair (Ω A : Type*) where
  target : MeasurableSpace A
  source : MeasurableSpace Ω

theorem orderedCondExp_map_of_eventualSigma
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Ω→A) (hR : Measurable R)
    (S : OrderedConditionalSigmaPair Ω A) (hm : S.target≤mA) (hm' : S.source≤mΩ)
    (hr : S.target.comap R≤S.source)
    (hs : S.source≤eventuallyMeasurableSpace (S.target.comap R) (ae μ))
    (F Q : A→ℝ) (hF : Integrable F (μ.map R)) (hQ : Integrable Q (μ.map R))
    (hQm : @Measurable A ℝ S.target _ Q)
    (hEq : MeasureTheory.condExp (m₀:=mA) S.target (μ.map R) F =ᵐ[μ.map R] Q) :
    MeasureTheory.condExp (m₀:=mΩ) S.source μ (F∘R) =ᵐ[μ] Q∘R := by
  have hFm := hF.comp_measurable hR
  have hQm' := hQ.comp_measurable hR
  have hPull : @Measurable Ω A (S.target.comap R) S.target R := fun D hD=>⟨D,hD,rfl⟩
  have hQ' : @Measurable Ω ℝ S.source _ (Q∘R) := (hQm.comp hPull).le hr
  have hset (D : Set A) (hD : MeasurableSet[S.target] D) :
      ∫ w in D,Q w ∂μ.map R = ∫ w in D,F w ∂μ.map R := by
    let _ : IsFiniteMeasure ((μ.map R).trim hm) := isFiniteMeasure_trim hm
    calc
      _ = ∫ w in D,MeasureTheory.condExp (m₀:=mA) S.target (μ.map R) F w ∂μ.map R :=
        integral_congr_ae (ae_restrict_of_ae hEq.symm)
      _ = _ := setIntegral_condExp hm hF hD
  let _ : IsFiniteMeasure (μ.trim hm') := isFiniteMeasure_trim hm'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hFm
    (fun _ _ _=>hQm'.integrableOn) ?_ hQ'.stronglyMeasurable.aestronglyMeasurable).symm
  intro E hE _
  have hh : EventuallyMeasurableSet (S.target.comap R) (ae μ) E := hs E hE
  obtain ⟨U,⟨D,hD,rfl⟩,hSU⟩ := hh
  calc
    (∫ w in E,(Q∘R) w ∂μ) = ∫ w in R ⁻¹' D,(Q∘R) w ∂μ := setIntegral_congr_set hSU
    _ = ∫ w in D,Q w ∂μ.map R := (setIntegral_map (hm _ hD) hQ.aestronglyMeasurable hR.aemeasurable).symm
    _ = ∫ w in D,F w ∂μ.map R := hset D hD
    _ = ∫ w in R ⁻¹' D,(F∘R) w ∂μ := setIntegral_map (hm _ hD) hF.aestronglyMeasurable hR.aemeasurable
    _ = ∫ w in E,(F∘R) w ∂μ := setIntegral_congr_set hSU.symm

theorem orderedCondExp_map_of_eventualSigma_congr
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Ω→A) (hR : Measurable R)
    (S : OrderedConditionalSigmaPair Ω A) (hm : S.target≤mA) (hm' : S.source≤mΩ)
    (hr : S.target.comap R≤S.source)
    (hs : S.source≤eventuallyMeasurableSpace (S.target.comap R) (ae μ))
    (F Q : A→ℝ) (F' Q' : Ω→ℝ) (hF : Integrable F (μ.map R)) (hQ : Integrable Q (μ.map R))
    (hQm : @Measurable A ℝ S.target _ Q)
    (hEq : MeasureTheory.condExp (m₀:=mA) S.target (μ.map R) F =ᵐ[μ.map R] Q)
    (hF' : F'=ᵐ[μ] F∘R) (hQ' : Q∘R=ᵐ[μ] Q') :
    MeasureTheory.condExp (m₀:=mΩ) S.source μ F' =ᵐ[μ] Q' :=
  (condExp_congr_ae hF').trans ((orderedCondExp_map_of_eventualSigma
    μ R hR S hm hm' hr hs F Q hF hQ hQm hEq).trans hQ')

end TFIMCKG
