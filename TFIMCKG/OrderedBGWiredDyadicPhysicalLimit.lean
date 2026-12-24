module
public import TFIMCKG.OrderedBGWiredDyadicPhysicalRegistration

/-! An exact finite-window registration of the Björnberg–Grimmett
wired thermodynamic-limit input. This step does not ask for convergence
of path connectivity, coloring, free/wired equality, or a native collar
operator. It transports the finite physical cylinder statement only. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical Topology BigOperators

set_option warn.classDefReducibility false

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton
attribute [local instance] orderedHaloAugmentedTag_measurableSpace orderedHaloAugmentedTag_measurableSingleton

theorem orderedFKAmbientWiredShellDyadicLaw_isProbability (r : ℕ)
    (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    IsProbabilityMeasure (orderedFKAmbientWiredShellDyadicLaw r K hK g hg) := by
  let ν := orderedPhysicalFKWiredMarkLaw (@orderedRectBondSrc (2*(r+1)) (2*(r+1))) orderedRectBondDst
    (orderedCenteredHaloPinned r (r+1)) (fun _=>K) (fun _=>hK) g hg
  have : IsProbabilityMeasure ν := orderedPhysicalFKWiredMarkLaw_isProbability _ _ _ _ _ _ _
  exact (Measure.isProbabilityMeasure_map_iff (orderedFKAmbientDyadicReadout_measurable _).aemeasurable).mpr inferInstance

theorem orderedFKAmbientNativeWiredDyadicLaw_isProbability (r : ℕ)
    (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    IsProbabilityMeasure (orderedFKAmbientNativeWiredDyadicLaw r K hK g hg) := by
  have : IsProbabilityMeasure (orderedHaloNativeMarkLaw r K hK g hg) :=
    orderedPhysicalFKWiredMarkLaw_isProbability _ _ _ _ _ _ _
  exact (Measure.isProbabilityMeasure_map_iff (orderedHaloNativeAmbientReadout_measurable r).aemeasurable).mpr inferInstance

theorem orderedFKAmbientWiredDyadic_cylinder_eq_of_fit (r : ℕ)
    (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (S : Finset (OrderedFKDyadicIndex OrderedFKAmbientTag))
    (f : (S→Bool)→ℝ)
    (hFit : ∀ i : S,∃ q,orderedHaloAmbientRetainedTag r q=i.val.1) :
    (∫ C,f (S.restrict C) ∂orderedFKAmbientWiredShellDyadicLaw r K hK g hg)=
      ∫ C,f (S.restrict C) ∂orderedFKAmbientNativeWiredDyadicLaw r K hK g hg := by
  let q (i : S) : OrderedHaloPhysicalRetainedTag r := Classical.choose (hFit i)
  have hq (i : S) : orderedHaloAmbientRetainedTag r (q i)=i.val.1 :=
    Classical.choose_spec (hFit i)
  let h := Nat.lt_succ_self r
  let p (i : S) : OrderedFKDyadicIndex (OrderedHaloPhysicalRetainedTag r) := (q i,i.val.2)
  let C : ℝ := 1+∑ a,|f a|
  have hC : 0<C := by
    dsimp [C]
    positivity
  let F (a : S→Bool) := f a/C
  have hF (a : S→Bool) : |F a|≤1 := by
    change |f a/C|≤1
    rw [abs_div,abs_of_pos hC,div_le_iff₀ hC,one_mul]
    have hh : |f a|≤∑ b,|f b| :=
      Finset.single_le_sum (fun b _=>abs_nonneg (f b)) (Finset.mem_univ a)
    dsimp [C]
    linarith only [hh]
  have hW := orderedCenteredHaloContinuum_retainedDyadic h K g hK hg p F hF
  have hMeas : Measurable (fun X : OrderedFKAmbientDyadicCode=>f (S.restrict X)) :=
    orderedFiniteRationalObservable_measurable ⟨S,f,rfl⟩
  rw [orderedFKAmbientWiredShellDyadicLaw,orderedFKAmbientNativeWiredDyadicLaw,
    integral_map (orderedFKAmbientDyadicReadout_measurable _).aemeasurable hMeas.aestronglyMeasurable,
    integral_map (orderedHaloNativeAmbientReadout_measurable r).aemeasurable hMeas.aestronglyMeasurable]
  have hS (w : PoissonIIDMarks ((OrderedRectBond (2*(r+1)) (2*(r+1))⊕Site (2*(r+1)+1))×ℝ)) :
      S.restrict (orderedFKAmbientDyadicReadout (r+1) w) =
        fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w
          (orderedCenteredHaloShellRetainedTag h (p i).1,(p i).2) := by
    funext i
    exact orderedFKAmbientDyadicReadout_registered _ w i.val _
      ((orderedHaloAmbientRetainedTag_eq h (q i)).trans (hq i))
  have hN (w : PoissonIIDMarks ((OrderedCenteredHaloRetention r⊕(Site (2*r+1)⊕Unit))×ℝ)) :
      S.restrict (orderedHaloNativeAmbientReadout r w) =
        fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w
          (orderedHaloAugmentedRetainedTag r (p i).1,(p i).2) := by
    funext i
    exact orderedHaloNativeAmbientReadout_registered r w i.val _ (hq i)
  simp_rw [hS,hN]
  have hf (a : S→Bool) : f a=C*F a := by
    dsimp [F]
    calc
      f a = (f a / C) * C := (div_mul_cancel₀ _ hC.ne').symm
      _ = C * (f a / C) := mul_comm _ _
  simp_rw [hf,integral_const_mul]
  exact congrArg (C*·) hW

/-- Published-input boundary: normalized centered physical wired FK laws
in unit-period coordinates, with bridge rate 2K and death rate g, pushed
to actual fixed-site/fixed-edge dyadic event tests. One can derive this
field from geometric weak convergence by checking that the fixed
dyadic tests are continuity sets; this theorem does not silently take
that as a formalized result. No color or connectivity limit is included. -/
structure OrderedBGWiredDyadicPhysicalInput
    (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode) : Prop where
  physicalCylinderLimit :
    OrderedMultitimeCylinderConvergence
      (fun r=>orderedFKAmbientWiredShellDyadicLaw r K hK g hg)
      (ν : Measure OrderedFKAmbientDyadicCode)

/-- Exactly the same thermodynamic cylinder probabilities for the true
native finite ghost graph, after excluding its dummy temporal tag. -/
theorem ordered_BG_wiredNativeDyadic_limit (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν) :
    OrderedMultitimeCylinderConvergence
      (fun r=>orderedFKAmbientNativeWiredDyadicLaw r K hK g hg)
      (ν : Measure OrderedFKAmbientDyadicCode) := by
  intro S f
  have hFit : ∀ᶠ r : ℕ in atTop,∀ i : S,∃ q,orderedHaloAmbientRetainedTag r q=i.val.1 :=
    eventually_all.mpr (fun i=>orderedHaloAmbientRetainedTag_eventually_fits i.val.1)
  refine (hBG.physicalCylinderLimit S f).congr' ?_
  filter_upwards [hFit] with r hr
  exact orderedFKAmbientWiredDyadic_cylinder_eq_of_fit r K hK g hg S f hr

end TFIMCKG
