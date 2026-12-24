module
public import TFIMCKG.OrderedFKPinSetDyadicMonotone
public import TFIMCKG.OrderedFKAmbientHaloMovingComparison

/-! True finite wired shell laws decrease on each increasing test
written on a smaller halo's *fixed retained physical tags*. Shell-only
and ghost dummy tags are not silently treated as shared coordinates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Classical BigOperators
set_option warn.classDefReducibility false

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton
attribute [local instance] orderedHaloAugmentedTag_measurableSpace orderedHaloAugmentedTag_measurableSingleton

variable {I : Type} [Fintype I]

def orderedHaloAmbientDyadicRetainedIndex (r : ℕ)
    (q : OrderedFKDyadicIndex (OrderedHaloPhysicalRetainedTag r)) :
    OrderedFKDyadicIndex OrderedFKAmbientTag :=
  (orderedHaloAmbientRetainedTag r q.1,q.2)

theorem orderedFKAmbientWiredShell_retainedTest_le {r m : ℕ} (hrm : r≤m)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex (OrderedHaloPhysicalRetainedTag r))
    (F : (I→Bool)→ℝ) (hF : ∀ a,|F a|≤1) (h0 : ∀ a,0≤F a) (hm : Monotone F) :
    (∫ C,F (fun i=>C (orderedHaloAmbientDyadicRetainedIndex r (q i)))
      ∂orderedFKAmbientWiredShellDyadicLaw m K hK g hg) ≤
    ∫ C,F (fun i=>C (orderedHaloAmbientDyadicRetainedIndex r (q i)))
      ∂orderedFKAmbientWiredShellDyadicLaw r K hK g hg := by
  let h := hrm.trans_lt (Nat.lt_succ_self m)
  let h' := Nat.lt_succ_self r
  let q₁ (i : I) := (orderedCenteredHaloShellRetainedTag h (q i).1,(q i).2)
  let q₂ (i : I) := (orderedCenteredHaloShellRetainedTag h' (q i).1,(q i).2)
  let P := orderedCenteredHaloPinned m (m+1)
  let Q := orderedCenteredHaloPinned r (m+1)
  let X := fun C : OrderedFKAmbientDyadicCode=>F (fun i=>C (orderedHaloAmbientDyadicRetainedIndex r (q i)))
  have hX : Measurable X :=
    orderedFiniteRationalObservable_measurable
      (orderedFiniteRationalObservable_of_queries (fun i=>orderedHaloAmbientDyadicRetainedIndex r (q i)) F)
  change (∫ C,X C ∂orderedFKAmbientWiredShellDyadicLaw m K hK g hg) ≤
    ∫ C,X C ∂orderedFKAmbientWiredShellDyadicLaw r K hK g hg
  rw [orderedFKAmbientWiredShellDyadicLaw,orderedFKAmbientWiredShellDyadicLaw,
    integral_map (orderedFKAmbientDyadicReadout_measurable (m+1)).aemeasurable hX.aestronglyMeasurable,
    integral_map (orderedFKAmbientDyadicReadout_measurable (r+1)).aemeasurable hX.aestronglyMeasurable]
  have h₁ (w : PoissonIIDMarks ((OrderedRectBond (2*(m+1)) (2*(m+1))⊕Site (2*(m+1)+1))×ℝ)) :
      X (orderedFKAmbientDyadicReadout (m+1) w)=
        F (fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w (q₁ i)) := by
    unfold X
    congr 1
    funext i
    exact orderedFKAmbientDyadicReadout_registered (m+1) w _ _
      (orderedHaloAmbientRetainedTag_eq h (q i).1)
  have h₂ (w : PoissonIIDMarks ((OrderedRectBond (2*(r+1)) (2*(r+1))⊕Site (2*(r+1)+1))×ℝ)) :
      X (orderedFKAmbientDyadicReadout (r+1) w)=
        F (fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w (q₂ i)) := by
    unfold X
    congr 1
    funext i
    exact orderedFKAmbientDyadicReadout_registered (r+1) w _ _
      (orderedHaloAmbientRetainedTag_eq h' (q i).1)
  simp_rw [h₁,h₂]
  have hMono := orderedFKWiredDyadicPhysical_indexed_mono_pins
    (@orderedRectBondSrc (2*(m+1)) (2*(m+1))) orderedRectBondDst P Q
    (orderedCenteredHaloPinned_nonempty (Nat.lt_succ_self m))
    (orderedCenteredHaloPinned_antitone hrm (Nat.lt_succ_self m))
    (fun _=>K) (fun _=>hK) g hg q₁ F hF h0 hm
  have hqA := orderedCenteredHaloContinuum_retainedDyadic h K g hK hg q F hF
  have hqB := orderedCenteredHaloContinuum_retainedDyadic h' K g hK hg q F hF
  exact hMono.trans_eq (hqA.trans hqB.symm)

end TFIMCKG
