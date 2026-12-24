module
public import TFIMCKG.OrderedConditionalLawMap
public import TFIMCKG.OrderedHardRectPhysicalDLRLimit

/-! The actual finite-jump signed kernel on an arbitrary hard-pin
rectangle is the rational conditional kernel pulled back to canonical
real path cylinders. No limiting law is asserted to exist. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal

variable {Ω : Type} [m₀ : MeasurableSpace Ω]

theorem orderedHardPinRectOuter_not_in_domain (n h : ℕ) (j : OrderedHardPinRectCollar n h) :
    orderedHardPinRectOuter n h j∉orderedRectPlusDomain n (h+1) := by
  rcases j with ⟨b,i⟩|⟨b,i⟩ <;> cases b <;>
    simp [orderedHardPinRectOuter,orderedRectPlusDomain] <;> omega

def orderedHardRectCollarExteriorIndex (n h : ℕ) (j : OrderedHardPinRectCollar n h) :
    OrderedHardRectOutsideGlobal n h :=
  ⟨orderedHardPinRectOuter n h j,by
    rw [orderedHardRectInnerPhysical_range]
    exact orderedHardPinRectOuter_not_in_domain n h j⟩

theorem orderedHardRectKernelOnGlobal_outside_measurable (n h : ℕ) (g : ℝ≥0) (K : ℝ)
    (T : OrderedRationalRodArray (OrderedRectSite n h)→ℝ) (hT : Measurable T) :
    @Measurable OrderedGlobalRationalPath ℝ (orderedHardRectOutsideSigma n h) _
      (orderedHardRectKernelOnGlobal n h g K T) := by
  let J := OrderedRationalRodArray (OrderedHardRectOutsideGlobal n h)
  let L := OrderedRationalRodArray (OrderedHardPinRectCollar n h)
  let project : J→L := fun X z=>X (orderedHardRectCollarExteriorIndex n h z.1,z.2)
  let ker : L→ℝ := orderedActualRationalInteriorKernel g
    (orderedRectBondSrc (n:=n) (h:=h)) orderedRectBondDst
    (orderedHardPinRectCollarSite n h) K T
  have hProj : Measurable project := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have hOut : @Measurable OrderedGlobalRationalPath J (orderedHardRectOutsideSigma n h) _
      (orderedHardRectOutsideRational n h) := fun D hD=>⟨D,hD,rfl⟩
  have hKer : Measurable ker := orderedActualRationalInteriorKernel_measurable g
    (orderedRectBondSrc (n:=n) (h:=h)) orderedRectBondDst (orderedHardPinRectCollarSite n h) K T hT
  have he : orderedHardRectKernelOnGlobal n h g K T =
      ker ∘ project ∘ orderedHardRectOutsideRational n h := rfl
  rw [he]
  exact hKer.comp (hProj.comp hOut)

def orderedHardRectRealOutside (n h : ℕ) (P : Ω→(ℤ×ℤ)→ℝ→Bool) : MeasurableSpace Ω :=
  orderedWorldlineRealSigma (fun w (z : OrderedHardRectOutsideGlobal n h)=>P w z.val)

theorem orderedHardRectRealSignedDLR_of_rational (n h : ℕ) (g : ℝ≥0) (K : ℝ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hmeas : ∀ x (t : OrderedUnitWorldlineTime), Measurable (fun w=>P w x t.val))
    (hLeft : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (P w x))
    (hJump : ∀ᵐ w ∂μ,∀ j : OrderedHardPinRectCollar n h,
      OrderedFiniteJump (fun t=>spin (P w (orderedHardPinRectOuter n h j) t)))
    (T : OrderedRationalRodArray (OrderedRectSite n h)→ℝ) (hT : Measurable T) :
    let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
    let ν := μ.map R
    let F := T∘orderedHardRectInnerRational n h
    let Q := orderedHardRectKernelOnGlobal n h g K T
    Integrable F ν → Integrable Q ν →
    MeasureTheory.condExp (orderedHardRectOutsideSigma n h) ν F =ᵐ[ν] Q →
    OrderedNearestNeighborWorldlineDLR (m₀:=m₀) μ (orderedHardRectRealOutside n h P)
      (orderedUniformPoissonWorldline (OrderedRectSite n h) g)
      orderedPoissonWorldlinePath orderedRectBondSrc orderedRectBondDst
      (orderedHardPinRectCollarSite n h) K (fun w j t=>P w (orderedHardPinRectOuter n h j) t)
      (fun w=>T (orderedWorldlineRationalRead (fun x t=>P w (orderedHardRectInnerPhysical x) t)))
      (fun a=>T (orderedWorldlineRationalRead (orderedPoissonWorldlinePath a))) := by
  dsimp only
  intro hF hQ hEq
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  let X := fun w (z : OrderedHardRectOutsideGlobal n h)=>P w z.val
  let S : OrderedConditionalSigmaPair Ω OrderedGlobalRationalPath :=
    ⟨orderedHardRectOutsideSigma n h,orderedHardRectRealOutside n h P⟩
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro z
    exact hmeas z.1 ⟨(z.2.val:ℝ),by
      constructor
      · exact_mod_cast (show (0:ℚ≥0)≤z.2.val from zero_le)
      · exact_mod_cast z.2.property.le⟩
  have hm' : S.source≤m₀ := by
    apply Measurable.comap_le
    exact Measurable.of_eval (fun z=>hmeas z.1.val z.2)
  have hSig : S.target.comap R=orderedWorldlineRationalSigma X := by
    change (MeasurableSpace.comap (orderedHardRectOutsideRational n h) inferInstance).comap R = _
    unfold orderedWorldlineRationalSigma
    rw [MeasurableSpace.comap_comp] <;> rfl
  have hr : S.target.comap R≤S.source := by
    rw [hSig]
    exact orderedWorldlineRationalSigma_le_real X
  have hs : S.source≤eventuallyMeasurableSpace (S.target.comap R) (ae μ) := by
    rw [hSig]
    exact orderedWorldlineRealSigma_le_eventually_rational μ X
      (hLeft.mono (fun w hw z=>hw z.val))
  unfold OrderedNearestNeighborWorldlineDLR
  refine orderedCondExp_map_of_eventualSigma_congr μ R hR S
    (orderedHardRectOutsideSigma_le n h) hm' hr hs
    (T∘orderedHardRectInnerRational n h) (orderedHardRectKernelOnGlobal n h g K T) _ _
    hF hQ (orderedHardRectKernelOnGlobal_outside_measurable n h g K T hT) hEq
    (EventuallyEq.refl _ _) ?_
  filter_upwards [hJump] with w hw
  exact orderedActualRationalInteriorKernel_read g orderedRectBondSrc orderedRectBondDst
    (orderedHardPinRectCollarSite n h) K T (fun j t=>P w (orderedHardPinRectOuter n h j) t) hw

end TFIMCKG
