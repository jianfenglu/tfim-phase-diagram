module
public import TFIMCKG.OrderedBGNonexceptionalCoupling
public import TFIMCKG.OrderedNativeFromBGWiredPlus

/-! The strict ordered endpoint chooses its auxiliary coupling from
the complement of the external countable exceptional set, while still
demanding actual registered FK laws and absolute colour identifications. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal ENNReal Topology Interval Pointwise

variable {Ξ : Type} [MeasurableSpace Ξ]

/-- Remark 6.1 at one fixed positive physical inverse temperature. The
measures must be BG's actual free and wired laws on the common sample
space; this contract does not construct or identify those laws. -/
structure OrderedBGCountableAgreement (free wired : ℝ→Measure Ξ)
    (exceptional : Set ℝ) : Prop where
  countable : exceptional.Countable
  agreement : ∀ ρ,0≤ρ → ρ∉exceptional → free ρ=wired ρ

/-- Registration at the selected physical coupling, separate from
the countability theorem. Free and wired measures are the same indexed
laws supplied to the agreement contract, not arbitrary new measures. -/
structure OrderedBGPhysicalFKPhaseRegistration
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (v : ℝ) (hv : 0≤v) (free wired : Measure Ξ) where
  A : ℝ
  Apos : 0<A
  freeProbability : IsProbabilityMeasure free
  freeAxial : OrderedInfiniteFreeAxialFK v (g:ℝ) hv hg free A
  addresses : OrderedInfiniteFKColorAddresses free freeAxial.inside
  read : (OrderedContinuumFKPoint→Bool)→OrderedGlobalRationalPath
  readMeasurable : Measurable read
  μf : Measure OrderedGlobalRationalPath
  μp : Measure OrderedGlobalRationalPath
  μm : Measure OrderedGlobalRationalPath
  plusProbability : IsProbabilityMeasure μp
  minusProbability : IsProbabilityMeasure μm
  freeColour : μf=Measure.map (read∘orderedInfiniteFKPaint freeAxial.inside addresses.address)
    ((free.prod orderedFKFairColorTape).prod orderedFKFairBitLaw)
  plusColour : μp=Measure.map
    (fun y=>read (orderedInfiniteFKPaint freeAxial.inside addresses.address (y,true)))
    (wired.prod orderedFKFairColorTape)
  minusColour : μm=Measure.map
    (fun y=>read (orderedInfiniteFKPaint freeAxial.inside addresses.address (y,false)))
    (wired.prod orderedFKFairColorTape)
  plusLimit : OrderedMultitimeCylinderConvergence
    (fun R=>orderedAmbientRationalGibbs R (.pin true) g v true) μp
  minusLimit : OrderedMultitimeCylinderConvergence
    (fun R=>orderedAmbientRationalGibbs R (.pin false) g v false) μm
  freeLimit : OrderedMultitimeCylinderConvergence
    (fun R=>orderedAmbientRationalGibbs R .free g v false) μf

theorem tfim_CKG_both_exponential_from_BG_nonexceptional_registration
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (K : ℝ) (g : ℝ≥0) (hg : 0<(g:ℝ)) (hOrdered : tfimThermalCriticalCoupling (g:ℝ)<K)
    (B : ℝ→ℕ→ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hFields : OrderedBGFieldRegistration (g:ℝ) M m)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (hOrder : (orderedBGPositiveSet m).Nonempty)
    (exceptional : Set ℝ) (free wired : ℝ→Measure Ξ)
    (hAgree : OrderedBGCountableAgreement free wired exceptional)
    (hRegister : ∀ v : ℝ,tfimThermalCriticalCoupling (g:ℝ)<v → v<K →
      ∀ hv : 0≤v,orderedBGRawRatio (g:ℝ) v∉exceptional →
        Nonempty (OrderedBGPhysicalFKPhaseRegistration g hg v hv
          (free (orderedBGRawRatio (g:ℝ) v)) (wired (orderedBGRawRatio (g:ℝ) v))))
    (hGHS : OrderedFiniteFerromagneticIsingGHS) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  obtain ⟨u,v,hcu,huv,hvK,hvE⟩ := ordered_BG_exists_two_strict_couplings
    (g:ℝ) K hg hOrdered exceptional hAgree.countable
  have hOrd : (thermalOrderedSet (g:ℝ)).Nonempty := by
    rw [ordered_BG_thermalOrderedSet_eq (g:ℝ) hg M m hFields]
    obtain ⟨ρ,hρ⟩ := hOrder
    exact ⟨_,ρ,hρ,rfl⟩
  have hc0 : 0≤tfimThermalCriticalCoupling (g:ℝ) := le_csInf hOrd (fun _ h=>h.1)
  have hu : 0≤u := hc0.trans hcu.le
  have hv : 0≤v := hu.trans huv.le
  let ρ := orderedBGRawRatio (g:ℝ) v
  have hρ : 0≤ρ := div_nonneg (mul_nonneg (by norm_num) hv) hg.le
  let F := free ρ
  let W := wired ρ
  have he : F=W := hAgree.agreement ρ hρ hvE
  obtain ⟨P⟩ := hRegister v (hcu.trans huv) hvK hv hvE
  have hReg : OrderedBGPhysicalFKPhaseRegistration g hg v hv F W := P
  let _ : IsProbabilityMeasure F := hReg.freeProbability
  let _ : IsProbabilityMeasure hReg.μp := hReg.plusProbability
  let _ : IsProbabilityMeasure hReg.μm := hReg.minusProbability
  obtain ⟨μu,hConvU⟩ := orderedAmbientPinned_plus_rationalPhase_exists g hg u hu
  exact tfim_CKG_both_exponential_from_BG_wired_onePoint_and_rationalPhaseZeroLaws
    K u v hReg.A g hu huv hvK.le hg hcu hReg.Apos B M m hFields hWired hOrder
    (μu : Measure OrderedGlobalRationalPath) hConvU F hReg.freeAxial W he
    hReg.addresses hReg.read hReg.readMeasurable hReg.μf hReg.μp hReg.μm
    hReg.freeColour hReg.plusColour hReg.minusColour hGHS hReg.plusLimit hReg.minusLimit hReg.freeLimit

end TFIMCKG
