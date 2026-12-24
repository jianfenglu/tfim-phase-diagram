module
public import TFIMCKG.OrderedFKAmbientHaloHitLower
public import TFIMCKG.OrderedFKWiredPairEnvelope

/-! The scalar hit probability of the actual moving wall converges to
the intersection of the fixed-wall events in the named BG ambient
limit. This combines exact first exits with the finite lower comparison,
rather than assuming a simultaneous coupling. Identification of this
event with the ordinary unbounded continuum cluster is separate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology
set_option warn.classDefReducibility false

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKAmbientHaloFixedHit_subset_of_physical {r m : ℕ} (hrm : r≤m)
    (x : Site (2*r+1)) (y : Site (2*m+1)) (t : ℝ)
    (hxy : orderedCenteredPhysicalSite r x=orderedCenteredPhysicalSite m y) :
    orderedFKAmbientHaloFixedHit m y t⊆orderedFKAmbientHaloFixedHit r x t := by
  rcases eq_or_lt_of_le hrm with h|h
  · subst m
    obtain rfl := orderedCenteredPhysicalSite_inj r hxy
    exact Subset.rfl
  · have he : orderedCenteredDLRVertexEquiv (Nat.lt_succ_self m) (.inl y)=
        orderedCenteredDLRVertexEquiv (h.trans (Nat.lt_succ_self m)) (.inl x) := by
      apply orderedCenteredPhysicalSite_inj (m+1)
      rw [orderedCenteredDLR_innerPhysical,orderedCenteredDLR_innerPhysical,hxy]
    unfold orderedFKAmbientHaloFixedHit
    rw [orderedFKAmbientWiredShell_pins m,orderedFKAmbientWiredShell_pins r,he]
    exact orderedFKAmbientHaloMovingHit_subset_fixed h x t

theorem orderedFKAmbientHaloFixedHit_measurable (r : ℕ) (x : Site (2*r+1)) (t : ℝ) :
    MeasurableSet (orderedFKAmbientHaloFixedHit r x t) :=
  orderedFKWindowPointColumnEvent_measurable _ _ _ _ _ _

theorem ordered_BG_movingHaloHit_prob_tendsto_inter
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν)
    (b : ℕ) (p : OrderedContinuumFKPoint) (x : ∀ n : ℕ,Site (2*(b+n)+1))
    (hx : ∀ n,orderedCenteredPhysicalSite (b+n) (x n)=p.1) :
    Tendsto (fun n=>(orderedFKAmbientWiredShellDyadicLaw (b+n) K hK g hg).real
      (orderedFKAmbientHaloFixedHit (b+n) (x n) p.2.val)) atTop
      (𝓝 ((ν : Measure OrderedFKAmbientDyadicCode).real
        (⋂ n : ℕ,orderedFKAmbientHaloFixedHit (b+n) (x n) p.2.val))) := by
  let μ := (ν : Measure OrderedFKAmbientDyadicCode)
  let s (n : ℕ) := orderedFKAmbientHaloFixedHit (b+n) (x n) p.2.val
  let μs (n : ℕ) := orderedFKAmbientWiredShellDyadicLaw (b+n) K hK g hg
  let z := μ.real (⋂ n,s n)
  have hAnti : Antitone s := by
    intro i j h
    exact orderedFKAmbientHaloFixedHit_subset_of_physical (Nat.add_le_add_left h b)
      (x i) (x j) p.2.val ((hx i).trans (hx j).symm)
  have hMeas (n : ℕ) : MeasurableSet (s n) := orderedFKAmbientHaloFixedHit_measurable _ _ _
  have hHi : Tendsto (fun n=>μ.real (s n)) atTop (𝓝 z) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ (⋂ n,s n))).comp
      (tendsto_measure_iInter_atTop (fun n=>(hMeas n).nullMeasurableSet) hAnti
        ⟨0,measure_ne_top μ _⟩)
  have hb : Tendsto (fun n : ℕ=>b+n) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  have hFixed (j : ℕ) : Tendsto (fun n=>(μs n).real (s j)) atTop (𝓝 (μ.real (s j))) := by
    let r := b+j
    let R := r+1
    let Q : Finset ℝ := {p.2.val}
    let y : CircleGraphQuery (Site (2*R+1)) Q :=
      (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl (x j)),⟨p.2.val,by simp [Q]⟩)
    have hQ (t : ℝ) (ht : t∈Q) : t∈Set.Ico (0:ℝ) 1 := by
      have he : t=p.2.val := by simpa [Q] using ht
      exact he.symm ▸ p.2.property
    have hf (z : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) :
        orderedFKAmbientIsDeath (orderedFKCenteredTag R z)=orderedFKTagIsDeath z := by
      cases z <;> rfl
    exact (orderedFKWindowPointColumn_wiredAmbient_tendsto K g hK hg orderedRectBondSrc orderedRectBondDst
      (orderedCenteredHaloPinned r R) Q hQ y (orderedFKCenteredTag R) hf ν hBG).comp hb
  have hLower (n : ℕ) : z≤(μs n).real (s n) := by
    have hs : (⋂ j,s j)⊆s n := Set.iInter_subset _ n
    have hx := ENNReal.toReal_mono (measure_ne_top μ (s n)) (measure_mono hs)
    exact hx.trans (ordered_BG_fixedHit_le_wiredShell_hit K g hK hg ν hBG (b+n) (x n) _ p.2.property)
  change Tendsto (fun n=>(μs n).real (s n)) atTop (𝓝 z)
  apply orderedFK_window_Tendsto_from_same_test_bounds
    (b:=fun _=>z) (d:=fun n=>μ.real (s n)) (c:=fun _ _=>z)
    (e:=fun j n=>(μs n).real (s j)) tendsto_const_nhds hHi
    (fun _=>tendsto_const_nhds) hFixed (fun _=>Eventually.of_forall hLower)
  intro j
  filter_upwards [eventually_ge_atTop j] with n hn
  have _ : IsProbabilityMeasure (μs n) := orderedFKAmbientWiredShellDyadicLaw_isProbability _ _ _ _ _
  exact ENNReal.toReal_mono (measure_ne_top (μs n) _) (measure_mono (hAnti hn))

end TFIMCKG
