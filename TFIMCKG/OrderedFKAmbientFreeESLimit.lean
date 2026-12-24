module
public import TFIMCKG.OrderedFKAmbientFreeESRegistration

/-! Actual centered free spin thermodynamic law, identified on every
rational observation cylinder by the same free FK geometry. The
unconditional statement does not mark or single out any infinite
class. The optional established color-tape interface needs a
unique infinite class and real-time color addresses. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology NNReal

theorem orderedFKAmbientFreeESLimit_allTrue
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence
      (fun R=>orderedFKAmbientFreeDyadicLaw R K hK (g:ℝ) hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (ν : ProbabilityMeasure OrderedGlobalRationalPath)
    (hν : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R .free g K false) ν)
    (S : Finset OrderedRationalFKPoint) :
    (ν:Measure OrderedGlobalRationalPath).real (orderedPositiveRationalCylinder S) =
      ∫ C,orderedFKColorTrace_allTrue orderedFKFairBitLaw (orderedFKAmbientInfiniteFreeTrace S C)
        ∂(μ:Measure OrderedFKAmbientDyadicCode) := by
  let τ (R : ℕ) := orderedFKAmbientFiniteFreeTraceLaw K (g:ℝ) hK hg S R
  let U := orderedFKAmbientInfiniteFreeTrace S
  have hU : Measurable U := orderedFKAmbientInfiniteFreeTrace_measurable S
  letI (R : ℕ) : IsProbabilityMeasure (τ R) :=
    orderedFKAmbientFiniteFreeTraceLaw_probability K (g:ℝ) hK hg S R
  letI : IsProbabilityMeasure ((μ:Measure OrderedFKAmbientDyadicCode).map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hAtom (c : OrderedFKColorTrace S) :=
    orderedFKAmbientFreeTraceLaw_atom_tendsto K (g:ℝ) hK hg μ hμ hSupp S c
  have hT := orderedFKColorTrace_allTrue_tendsto orderedFKFairBitLaw τ
    ((μ:Measure OrderedFKAmbientDyadicCode).map U) hAtom
  rw [integral_map hU.aemeasurable
    (measurable_of_countable (orderedFKColorTrace_allTrue orderedFKFairBitLaw)).aestronglyMeasurable] at hT
  have hReg := (orderedFKAmbientFreeTraceLaw_registered g hg K hK).allTrue_eq S
  exact tendsto_nhds_unique
    (orderedPositiveRationalCylinder_tendsto _ _ hν S)
    (hT.congr' (hReg.mono (fun _ h=>h.symm)))

theorem orderedFKAmbientFreeESLimit_exists
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K) :
    ∃ (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
      (ν : ProbabilityMeasure OrderedGlobalRationalPath),
      OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK (g:ℝ) hg) μ ∧
      (∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C) ∧
      OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R .free g K false) ν ∧
      ∀ S : Finset OrderedRationalFKPoint,
        (ν:Measure OrderedGlobalRationalPath).real (orderedPositiveRationalCylinder S) =
          ∫ C,orderedFKColorTrace_allTrue orderedFKFairBitLaw (orderedFKAmbientInfiniteFreeTrace S C)
            ∂(μ:Measure OrderedFKAmbientDyadicCode) := by
  obtain ⟨μ,hμ,hSupp⟩ := orderedFKAmbientFreeDyadic_simpleDecoded_exists K (g:ℝ) hK hg
  obtain ⟨ν,hν⟩ := orderedAmbientFree_rationalPhase_exists g hg K hK
  exact ⟨μ,ν,hμ,hSupp,hν,orderedFKAmbientFreeESLimit_allTrue g hg K hK μ hμ hSupp ν hν⟩

theorem orderedFKAmbientFreeESLimit_eq_paint
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence
      (fun R=>orderedFKAmbientFreeDyadicLaw R K hK (g:ℝ) hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (ν : ProbabilityMeasure OrderedGlobalRationalPath)
    (hν : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R .free g K false) ν)
    (A : OrderedInfiniteFKColorAddresses (μ:Measure OrderedFKAmbientDyadicCode)
      orderedFKAmbientInsideConnection) :
    (ν:Measure OrderedGlobalRationalPath)=orderedInfiniteFKRationalPaintLaw A orderedFKFairBitLaw := by
  apply orderedOrdinaryFreePhase_eq_infiniteFKRationalPaintLaw A
    (fun R=>orderedAmbientRationalGibbs R .free g K false) ν hν
    (orderedFKAmbientFiniteFreeTraceLaw K (g:ℝ) hK hg)
    (orderedFKAmbientFreeTraceLaw_registered g hg K hK)
  · intro p q
    exact MeasurableSet.iUnion (fun R=>orderedFKAmbientInsideConnection_measurable R _ _)
  · exact ae_of_all _ orderedFKAmbientReached_equivalence
  · intro S c
    exact orderedFKAmbientFreeTraceLaw_atom_tendsto K (g:ℝ) hK hg μ hμ hSupp S c

end TFIMCKG
