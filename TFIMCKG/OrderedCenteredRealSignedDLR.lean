module
public import TFIMCKG.OrderedConditionalLawMap
public import TFIMCKG.OrderedCenteredPhysicalDLRLimit

/-! Centered-square real signed kernel, obtained using the same
verified pullback on its literal fixed collar. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal

variable {Ω : Type} [m₀ : MeasurableSpace Ω]

theorem orderedSparseCenteredExterior_not_in_range (r : ℕ) (j : CriticalSquareExit r) :
    orderedSparseCenteredExterior r j∉Set.range (orderedCenteredPhysicalSite r) := by
  rintro ⟨x,hx⟩
  have hx₁ := congrArg Prod.fst hx
  have hx₂ := congrArg Prod.snd hx
  have hX := x.1.isLt
  have hY := x.2.isLt
  unfold orderedCenteredPhysicalSite orderedSparseCenteredExterior at hx₁ hx₂
  split_ifs at hx₁ hx₂ <;> dsimp at hx₁ hx₂ <;> omega

def orderedCenteredCollarExteriorIndex (r : ℕ) (j : CriticalSquareExit r) :
    OrderedCenteredOutsideGlobal r :=
  ⟨orderedSparseCenteredExterior r j,orderedSparseCenteredExterior_not_in_range r j⟩

theorem orderedCenteredKernelOnGlobal_outside_measurable (r : ℕ) (g : ℝ≥0) (K : ℝ)
    (T : OrderedRationalRodArray (Site (2*r+1))→ℝ) (hT : Measurable T) :
    @Measurable OrderedGlobalRationalPath ℝ (orderedCenteredOutsideSigma r) _
      (orderedCenteredKernelOnGlobal r g K T) := by
  let J := OrderedRationalRodArray (OrderedCenteredOutsideGlobal r)
  let L := OrderedRationalRodArray (CriticalSquareExit r)
  let project : J→L := fun X z=>X (orderedCenteredCollarExteriorIndex r z.1,z.2)
  let ker : L→ℝ := orderedActualRationalInteriorKernel g
    (orderedRectBondSrc (n:=2*r) (h:=2*r)) orderedRectBondDst
    (criticalExitInner r) K T
  have hProj : Measurable project := Measurable.of_eval (fun _=>measurable_pi_apply _)
  have hOut : @Measurable OrderedGlobalRationalPath J (orderedCenteredOutsideSigma r) _
      (orderedCenteredOutsideRational r) := fun D hD=>⟨D,hD,rfl⟩
  have hKer : Measurable ker := orderedActualRationalInteriorKernel_measurable g
    (orderedRectBondSrc (n:=2*r) (h:=2*r)) orderedRectBondDst (criticalExitInner r) K T hT
  have he : orderedCenteredKernelOnGlobal r g K T =
      ker ∘ project ∘ orderedCenteredOutsideRational r := rfl
  rw [he]
  exact hKer.comp (hProj.comp hOut)

def orderedCenteredRealOutside (r : ℕ) (P : Ω→(ℤ×ℤ)→ℝ→Bool) : MeasurableSpace Ω :=
  orderedWorldlineRealSigma (fun w (z : OrderedCenteredOutsideGlobal r)=>P w z.val)

theorem orderedCenteredRealSignedDLR_of_rational (r : ℕ) (g : ℝ≥0) (K : ℝ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hmeas : ∀ x (t : OrderedUnitWorldlineTime), Measurable (fun w=>P w x t.val))
    (hLeft : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (P w x))
    (hJump : ∀ᵐ w ∂μ,∀ j : CriticalSquareExit r,
      OrderedFiniteJump (fun t=>spin (P w (orderedSparseCenteredExterior r j) t)))
    (T : OrderedRationalRodArray (Site (2*r+1))→ℝ) (hT : Measurable T) :
    let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
    let ν := μ.map R
    let F := T∘orderedCenteredInnerRational r
    let Q := orderedCenteredKernelOnGlobal r g K T
    Integrable F ν → Integrable Q ν →
    MeasureTheory.condExp (orderedCenteredOutsideSigma r) ν F =ᵐ[ν] Q →
    OrderedNearestNeighborWorldlineDLR (m₀:=m₀) μ (orderedCenteredRealOutside r P)
      (orderedUniformPoissonWorldline (Site (2*r+1)) g)
      orderedPoissonWorldlinePath orderedRectBondSrc orderedRectBondDst
      (criticalExitInner r) K (fun w j t=>P w (orderedSparseCenteredExterior r j) t)
      (fun w=>T (orderedWorldlineRationalRead (fun x t=>P w (orderedCenteredPhysicalSite r x) t)))
      (fun a=>T (orderedWorldlineRationalRead (orderedPoissonWorldlinePath a))) := by
  dsimp only
  intro hF hQ hEq
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  let X := fun w (z : OrderedCenteredOutsideGlobal r)=>P w z.val
  let S : OrderedConditionalSigmaPair Ω OrderedGlobalRationalPath :=
    ⟨orderedCenteredOutsideSigma r,orderedCenteredRealOutside r P⟩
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
    change (MeasurableSpace.comap (orderedCenteredOutsideRational r) inferInstance).comap R = _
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
    (orderedCenteredOutsideSigma_le r) hm' hr hs
    (T∘orderedCenteredInnerRational r) (orderedCenteredKernelOnGlobal r g K T) _ _
    hF hQ (orderedCenteredKernelOnGlobal_outside_measurable r g K T hT) hEq
    (EventuallyEq.refl _ _) ?_
  filter_upwards [hJump] with w hw
  exact orderedActualRationalInteriorKernel_read g orderedRectBondSrc orderedRectBondDst
    (criticalExitInner r) K T (fun j t=>P w (orderedSparseCenteredExterior r j) t) hw

end TFIMCKG
