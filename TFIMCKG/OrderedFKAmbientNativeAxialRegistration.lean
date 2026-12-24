module
public import TFIMCKG.OrderedFKAmbientNativePartitionReadout
public import TFIMCKG.OrderedRectSquarePhysicalBonds
public import TFIMCKG.FKGraphIsometry

/-! The common native free-limit code has the actual finite axial Born
seam readout, and actual fixed-window approximation on the same law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKAmbientInsideConnection_fixedWindow_tendsto
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (R : ℕ) (p q : OrderedContinuumFKPoint) :
    Tendsto (fun U=>(orderedFKAmbientFreeDyadicLaw U K hK g hg).real
      (orderedFKAmbientInsideConnection R p q)) atTop
      (𝓝 ((μ:Measure OrderedFKAmbientDyadicCode).real (orderedFKAmbientInsideConnection R p q))) := by
  by_cases h : (∃ x : Site (2*R+1),orderedCenteredPhysicalSite R x=p.1) ∧
      (∃ y : Site (2*R+1),orderedCenteredPhysicalSite R y=q.1)
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
    let S : Finset Unit := Finset.univ
    let P (_ : Unit) := p
    let Q (_ : Unit) := q
    let F := orderedFKAmbientWindowPairAtom R S P Q (fun _=>x) (fun _=>y)
    have he : orderedFKAmbientInsideConnection R p q=orderedFKAmbientInsideJoint R S P Q := by
      ext C
      constructor
      · intro hC i hi
        exact hC
      · intro hC
        exact hC () (Finset.mem_univ _)
    rw [he,orderedFKAmbientInsideJoint_eq_windowEvent R S P Q
      (fun _=>x) (fun _=>y) (fun _=>hx) (fun _=>hy)]
    exact orderedFKWindowJoint_ambient_tendsto K g hK hg orderedRectBondSrc orderedRectBondDst
      (orderedFKWindowPairClockSet S P Q) (orderedFKWindowPairClockSet_support S P Q)
      _ F (orderedFKCenteredTag R) (fun a=>by cases a <;> rfl) μ hμ hSupp
  · have he : orderedFKAmbientInsideConnection R p q=∅ := by
      ext C
      constructor
      · rintro ⟨x,y,hx,hy,_⟩
        exact (h ⟨⟨x,hx⟩,⟨y,hy⟩⟩).elim
      · simp
    simp only [he,measureReal_empty]
    exact tendsto_const_nhds

theorem orderedFKAmbientFreeDyadic_axialSeam_eq_Born
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (r N : ℕ) :
    (orderedFKAmbientFreeDyadicLaw (r+N) K hK g hg).real
      (orderedFKAmbientInsideConnection (r+N) (orderedContinuumFKSeam 0) (orderedContinuumFKSeam r)) =
      orderedAxialFiniteBorn K g r N := by
  let R := r+N
  let x := criticalBoxCenter R
  let y := orderedCenteredAxialTarget R r (Nat.le_add_right r N)
  let s := @orderedRectBondSrc (2*R) (2*R)
  let d := @orderedRectBondDst (2*R) (2*R)
  let J (_ : OrderedRectBond (2*R) (2*R)) := K
  have hJ (e : OrderedRectBond (2*R) (2*R)) : 0≤J e := hK
  let η := orderedPhysicalFKFreeMarkLaw s d J hJ g hg
  let rd := orderedFKAmbientDyadicReadout R
  let D := orderedFKAmbientInsideConnection R (orderedContinuumFKSeam 0) (orderedContinuumFKSeam r)
  have hD := orderedFKAmbientInsideConnection_measurable R (orderedContinuumFKSeam 0) (orderedContinuumFKSeam r)
  have hx : orderedCenteredPhysicalSite R x=(orderedContinuumFKSeam 0).1 := by
    ext <;> simp [x,criticalBoxCenter,orderedCenteredPhysicalSite,orderedContinuumFKSeam]
  have hy : orderedCenteredPhysicalSite R y=(orderedContinuumFKSeam r).1 := by
    ext <;> simp [y,orderedCenteredAxialTarget,orderedCenteredPhysicalSite,orderedContinuumFKSeam]
  let Q : Finset ℝ := {0}
  have hQ (t : ℝ) (ht : t∈Q) : t∈Set.Ico (0:ℝ) 1 := by
    have e : t=0 := Finset.mem_singleton.mp ht
    subst t
    simp
  let A := orderedFKCircleConnectedEvent s d Q (x,⟨0,by simp [Q]⟩) (y,⟨0,by simp [Q]⟩)
  have hNum : (η.map rd).real D=η.real A := by
    rw [measureReal_def,Measure.map_apply (orderedFKAmbientDyadicReadout_measurable R) hD,
      ←measureReal_def]
    apply measureReal_congr
    have h₁ := orderedFKAmbientInsideConnection_native_ae R K g hK hg
      (orderedContinuumFKSeam 0) (orderedContinuumFKSeam r) x y hx hy Q hQ
      (by simp [Q,orderedContinuumFKSeam]) (by simp [Q,orderedContinuumFKSeam])
    have h₂ := (orderedFKCircleConnectedEvent_ae s d J hJ g hg Q hQ
      (x,⟨0,by simp [Q]⟩) (y,⟨0,by simp [Q]⟩)).filter_mono
        (orderedPhysicalFKFreeMarkLaw_absolutelyContinuous s d J hJ g hg).ae_le
    filter_upwards [h₁,h₂] with w hw hw'
    exact (propext hw).trans hw'.symm
  change (η.map rd).real D=_
  rw [hNum,show η.real A=orderedAnnulusPlainSeamRate s d J g hJ hg.le x y from
    orderedPhysicalFKFreeMarkLaw_seam s d J hJ g hg x y]
  have hPoisson := orderedAnnulusMeshSeamRate_tendsto s d J hJ g hg x y
  have hBorn := fkTrotterSameTimeConnection_tendsto (2*R+1) .free K g hg x y
  apply tendsto_nhds_unique hPoisson
  apply hBorn.congr
  intro M
  unfold orderedAnnulusMeshSeamRate
  rw [orderedFKWeightedEvent_eq_average]
  symm
  exact fkFreeConnection_iso (Equiv.refl _) (orderedRectSquareMeshEquiv (2*R) M)
    (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) fkTrotterSrc fkTrotterDst
    (fkTrotterCoupling K g) (orderedRectSquareMesh_strength (2*R) M K g)
    (orderedRectSquareMesh_incidence (2*R) M) (x,0) (y,0)

end TFIMCKG
