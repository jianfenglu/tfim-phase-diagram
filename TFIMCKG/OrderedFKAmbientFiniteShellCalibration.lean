module
public import TFIMCKG.OrderedFKHaloShellAmbientTrace
public import TFIMCKG.OrderedFKAmbientFinitePlusTrace

/-! The literal finite native-plus masked atom is the corresponding
ordinary centered shell-code atom; the two masks are syntactically
the same as the moving-wired consumer's mask. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology NNReal
set_option warn.classDefReducibility false
attribute [local instance] orderedHaloAugmentedTag_measurableSpace orderedHaloAugmentedTag_measurableSingleton

theorem orderedFKAmbientFiniteMaskedShellCalibration_verified
    (v : ℝ) (hv : 0≤v) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (S : Finset OrderedRationalFKPoint) (c : OrderedFKColorTrace S) :
    ∀ᶠ R in atTop,
    ((orderedFKAmbientFinitePlusTraceLaw v hv g hg S R).map orderedFKHaloCalibrationMask).real {c} =
      (orderedFKAmbientWiredShellDyadicLaw R v hv (g:ℝ) hg).real
        (orderedFKEventWordSet (orderedFKAmbientHaloTraceFamily R
          (orderedFKRationalObservation S) (fun i=>orderedFKAmbientObservationSite R i.val))
          (orderedHaloCalibrationWordMask ⁻¹' {c})) := by
  filter_upwards [orderedFiniteObservationSites_eventual S] with R hR
  let p := orderedFKRationalObservation S
  let x (i : S) := orderedFKAmbientObservationSite R i.val
  let q (i : S) := i.val.2
  let Q := orderedPhysicalPlusQueryTimes q
  let t (i : S) : Q := (orderedPhysicalPlusQuery x q i).2
  let F := ({c}:Set (OrderedFKColorTrace S)).indicator (1 : OrderedFKColorTrace S→ℝ)
  have hF (T : OrderedFKColorTrace S) : |F T|≤1 := by
    by_cases h : T=c <;> simp [F,Set.indicator,h]
  have hQ (τ : ℝ) (hτ : τ∈Q) : τ∈Ico (0:ℝ) 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hτ
    exact (p i).2.property
  have hx (i : S) : orderedCenteredPhysicalSite R (x i)=(p i).1 :=
    orderedFKAmbientObservationSite_registered R i.val (hR i)
  have hc : MeasurableSet ({c}:Set (OrderedFKColorTrace S)) := measurableSet_singleton c
  have hFm : Measurable F := measurable_const.indicator hc
  rw [←integral_indicator_one hc,
    integral_map (measurable_of_finite (orderedFKHaloCalibrationMask (I:=S))).aemeasurable
      hFm.aestronglyMeasurable]
  exact (orderedHaloShellAugmented_maskedTrace_integral_eq v (g:ℝ) hv hg Q hQ x t F hF).symm.trans
    (orderedHaloShellCode_masked_atom_eq v (g:ℝ) hv hg Q hQ p x hx t (fun _=>rfl) c)

end TFIMCKG
