module
public import TFIMCKG.OrderedFKCenteredHaloContinuumLaw
public import TFIMCKG.OrderedFKAmbientDyadicLaw

/-! Register the actual centered physical wired box laws on the common
ambient dyadic carrier. The outer shell is spatially pinned; no physical
longitudinal ghost bridges are added. The native collapsed ghost's own
temporal cuts receive no ambient tag. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology BigOperators

set_option warn.classDefReducibility false

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

abbrev OrderedHaloAugmentedTag (r : ℕ) :=
  OrderedCenteredHaloRetention r ⊕ (Site (2*r+1)⊕Unit)

abbrev orderedHaloAugmentedTag_measurableSpace (r : ℕ) :
    MeasurableSpace (OrderedCenteredHaloRetention r⊕(Site (2*r+1)⊕Unit)) := ⊤

attribute [local instance] orderedHaloAugmentedTag_measurableSpace

theorem orderedHaloAugmentedTag_measurableSingleton (r : ℕ) :
    @MeasurableSingletonClass (OrderedCenteredHaloRetention r⊕(Site (2*r+1)⊕Unit))
      (orderedHaloAugmentedTag_measurableSpace r) := by
  refine @MeasurableSingletonClass.mk _ (orderedHaloAugmentedTag_measurableSpace r) ?_
  intro
  trivial

attribute [local instance] orderedHaloAugmentedTag_measurableSingleton

/-- A fixed native retained tag has these same physical endpoints in
every centered halo large enough to contain its crossing edge. -/
theorem orderedHaloShellTag_raw_independent {r R T : ℕ} (hR : r<R) (hT : r<T)
    (q : OrderedHaloPhysicalRetainedTag r) :
    orderedFKCenteredRawTag R (orderedCenteredHaloShellRetainedTag hR q) =
      orderedFKCenteredRawTag T (orderedCenteredHaloShellRetainedTag hT q) := by
  rcases q with (e|e)|x
  · have H (U : ℕ) (h : r<U) :
        orderedFKCenteredRawTag U (orderedCenteredHaloShellRetainedTag h (.inl (.inl e))) =
          orderedFKCenteredRawTag r (.inl e) := by
      change Sum.inl s(orderedCenteredPhysicalSite U (orderedRectBondSrc (orderedCenteredDLREdgeEquiv h (.inl (.inl e)))),
        orderedCenteredPhysicalSite U (orderedRectBondDst (orderedCenteredDLREdgeEquiv h (.inl (.inl e))))) = _
      apply congrArg Sum.inl
      apply Sym2.eq_iff.mpr
      rcases orderedCenteredDLR_incidence h (.inl (.inl e)) with he|he
      · exact Or.inl ⟨by rw [←he.1]; simp only [orderedPhysicalSplitSrc]; exact orderedCenteredDLR_innerPhysical h _,by rw [←he.2]; simp only [orderedPhysicalSplitDst]; exact orderedCenteredDLR_innerPhysical h _⟩
      · exact Or.inr ⟨by rw [←he.2]; simp only [orderedPhysicalSplitDst]; exact orderedCenteredDLR_innerPhysical h _,by rw [←he.1]; simp only [orderedPhysicalSplitSrc]; exact orderedCenteredDLR_innerPhysical h _⟩
    exact (H R hR).trans (H T hT).symm
  · exact (orderedCenteredHalo_crossing_tag hR e).trans (orderedCenteredHalo_crossing_tag hT e).symm
  · exact congrArg Sum.inr ((orderedCenteredDLR_innerPhysical hR x).trans (orderedCenteredDLR_innerPhysical hT x).symm)

def orderedHaloAmbientRetainedTag (r : ℕ) (q : OrderedHaloPhysicalRetainedTag r) : OrderedFKAmbientTag :=
  orderedFKCenteredTag (r+1) (orderedCenteredHaloShellRetainedTag (Nat.lt_succ_self r) q)

theorem orderedHaloAmbientRetainedTag_eq {r R : ℕ} (h : r<R) (q : OrderedHaloPhysicalRetainedTag r) :
    orderedFKCenteredTag R (orderedCenteredHaloShellRetainedTag h q)=orderedHaloAmbientRetainedTag r q :=
  Subtype.ext (orderedHaloShellTag_raw_independent h (Nat.lt_succ_self r) q)

theorem orderedHaloAmbientRetainedTag_injective (r : ℕ) :
    Function.Injective (orderedHaloAmbientRetainedTag r) := by
  intro a b hab
  have h := orderedFKCenteredTag_injective (r+1) hab
  rcases a with a|a <;> rcases b with b|b
  · exact congrArg Sum.inl (Sum.inl.inj ((orderedCenteredHaloEdgeClass (Nat.lt_succ_self r)).injective (Sum.inl.inj h)))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inl.inj ((orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r)).injective (Sum.inr.inj h)))

def orderedHaloRetainLocalTag (r : ℕ) :
    OrderedRectBond (2*r) (2*r)⊕Site (2*r+1) → OrderedHaloPhysicalRetainedTag r :=
  Sum.map Sum.inl id

theorem orderedHaloRetainLocalTag_ambient (r : ℕ)
    (z : OrderedRectBond (2*r) (2*r)⊕Site (2*r+1)) :
    orderedHaloAmbientRetainedTag r (orderedHaloRetainLocalTag r z)=orderedFKCenteredTag r z := by
  let h := Nat.lt_succ_self r
  apply Subtype.ext
  rcases z with e|x
  · change Sum.inl s(orderedCenteredPhysicalSite (r+1) (orderedRectBondSrc (orderedCenteredDLREdgeEquiv h (.inl (.inl e)))),
      orderedCenteredPhysicalSite (r+1) (orderedRectBondDst (orderedCenteredDLREdgeEquiv h (.inl (.inl e))))) = _
    apply congrArg Sum.inl
    apply Sym2.eq_iff.mpr
    rcases orderedCenteredDLR_incidence h (.inl (.inl e)) with he|he
    · exact Or.inl ⟨by rw [←he.1]; simp only [orderedPhysicalSplitSrc]; exact orderedCenteredDLR_innerPhysical h _,by rw [←he.2]; simp only [orderedPhysicalSplitDst]; exact orderedCenteredDLR_innerPhysical h _⟩
    · exact Or.inr ⟨by rw [←he.2]; simp only [orderedPhysicalSplitDst]; exact orderedCenteredDLR_innerPhysical h _,by rw [←he.1]; simp only [orderedPhysicalSplitSrc]; exact orderedCenteredDLR_innerPhysical h _⟩
  · exact congrArg Sum.inr (orderedCenteredDLR_innerPhysical h x)

theorem orderedHaloAmbientRetainedTag_eventually_fits (z : OrderedFKAmbientTag) :
    ∀ᶠ r : ℕ in atTop,∃ q,orderedHaloAmbientRetainedTag r q=z := by
  filter_upwards [orderedFKAmbientTag_eventually_fits z] with r hr
  obtain ⟨q,hq⟩ := hr
  exact ⟨orderedHaloRetainLocalTag r q,(orderedHaloRetainLocalTag_ambient r q).trans hq⟩

/-- Radius index is the inner radius r: the physical wired box is
the centered box of radius r+1, with exactly its outer shell wired. -/
def orderedFKAmbientWiredShellDyadicLaw (r : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    Measure OrderedFKAmbientDyadicCode :=
  (orderedPhysicalFKWiredMarkLaw (@orderedRectBondSrc (2*(r+1)) (2*(r+1))) orderedRectBondDst
    (orderedCenteredHaloPinned r (r+1)) (fun _=>K) (fun _=>hK) g hg).map
      (orderedFKAmbientDyadicReadout (r+1))

theorem orderedFKAmbientWiredShell_pins (r : ℕ) :
    orderedCenteredHaloPinned r (r+1)={v | criticalBoxBoundary (r+1) v} := by
  ext v
  exact orderedCenteredHaloPinned_eq_outerBoundary r v

def orderedHaloNativeMarkLaw (r : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    Measure (PoissonIIDMarks ((OrderedCenteredHaloRetention r⊕(Site (2*r+1)⊕Unit))×ℝ)) :=
  orderedPhysicalFKWiredMarkLaw (ghostFieldGraphSrc orderedRectBondSrc (criticalExitInner r))
    (ghostFieldGraphDst orderedRectBondDst) ({Sum.inr ()}:Set (Site (2*r+1)⊕Unit))
    (fun _=>K) (fun _=>hK) g hg

/-- Read native physical marks in ambient coordinates. A nonexistent
physical tag contributes no mark. This is just finite-volume padding
and never a hypothesis about the limiting marked geometry. -/
def orderedHaloNativeAmbientReadout (r : ℕ) (w : PoissonIIDMarks ((OrderedCenteredHaloRetention r⊕(Site (2*r+1)⊕Unit))×ℝ)) :
    OrderedFKAmbientDyadicCode :=
  fun z=>if h : ∃ q,orderedHaloAmbientRetainedTag r q=z.1 then
    orderedFKDyadicOpenCode id orderedFKTagIsDeath w
      (orderedHaloAugmentedRetainedTag r (Classical.choose h),z.2)
  else orderedFKAmbientIsDeath z.1

theorem orderedHaloNativeAmbientReadout_measurable (r : ℕ) :
    Measurable (orderedHaloNativeAmbientReadout r) := by
  apply Measurable.of_eval
  intro z
  by_cases h : ∃ q,orderedHaloAmbientRetainedTag r q=z.1
  · unfold orderedHaloNativeAmbientReadout
    simp only [dite_eq_left h]
    exact Measurable.eval (orderedFKDyadicOpenCode_measurable id measurable_id orderedFKTagIsDeath)
  · simpa only [orderedHaloNativeAmbientReadout,dite_eq_right h] using
      (measurable_const (a:=orderedFKAmbientIsDeath z.1) :
        Measurable (fun _ : PoissonIIDMarks ((OrderedCenteredHaloRetention r⊕(Site (2*r+1)⊕Unit))×ℝ)=>orderedFKAmbientIsDeath z.1))

theorem orderedHaloNativeAmbientReadout_registered (r : ℕ)
    (w : PoissonIIDMarks ((OrderedCenteredHaloRetention r⊕(Site (2*r+1)⊕Unit))×ℝ))
    (z : OrderedFKDyadicIndex OrderedFKAmbientTag) (q : OrderedHaloPhysicalRetainedTag r)
    (hq : orderedHaloAmbientRetainedTag r q=z.1) :
    orderedHaloNativeAmbientReadout r w z=
      orderedFKDyadicOpenCode id orderedFKTagIsDeath w (orderedHaloAugmentedRetainedTag r q,z.2) := by
  have h : ∃ t,orderedHaloAmbientRetainedTag r t=z.1 := ⟨q,hq⟩
  have H : Classical.choose h=q :=
    orderedHaloAmbientRetainedTag_injective r ((Classical.choose_spec h).trans hq.symm)
  rw [orderedHaloNativeAmbientReadout,dite_eq_left h,H]

def orderedFKAmbientNativeWiredDyadicLaw (r : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    Measure OrderedFKAmbientDyadicCode :=
  (orderedHaloNativeMarkLaw r K hK g hg).map (orderedHaloNativeAmbientReadout r)

end TFIMCKG
