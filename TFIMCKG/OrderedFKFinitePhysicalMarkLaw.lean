module
public import TFIMCKG.OrderedFKFiniteMarkedProbability
public import TFIMCKG.OrderedAnnulusSeamRateLimit

/-! Measurable representative of true fixed-box connectivity and
its exact physical normalized marked-law probability. The radius
of the event is not exhausted implicitly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators NNReal ENNReal Topology

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
variable [MeasurableSingletonClass (E⊕V)] [Nonempty V]

def orderedGraphPhysicalTagMass (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (x : E⊕V) : ℝ≥0 :=
  graphPoissonMarkIntensity J hJ g hg.le x / graphPoissonTotalIntensity (V:=V) J hJ g hg.le

theorem orderedGraphPhysicalTagMass_sum (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) :
    ∑ x : E⊕V, orderedGraphPhysicalTagMass J hJ g hg x=1 := by
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  have h : 0<r := by
    have hl := Finset.single_le_sum (s:=(Finset.univ : Finset (E⊕V)))
      (f:=graphPoissonMarkIntensity J hJ g hg.le) (fun _ _=>zero_le)
      (Finset.mem_univ (.inr (Classical.choice ‹Nonempty V›)))
    exact (show 0<(⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le hl
  unfold orderedGraphPhysicalTagMass
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  exact mul_inv_cancel₀ h.ne'

def orderedPhysicalFKFreeMarkLaw (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (g : ℝ) (hg : 0<g) : Measure (PoissonIIDMarks ((E⊕V)×ℝ)) :=
  orderedNormalizedFKCircleMarks s d (graphPoissonTotalIntensity (V:=V) J hJ g hg.le)
    (orderedGraphPhysicalTagMass J hJ g hg)

theorem orderedPhysicalFKFreeMarkLaw_isProbability (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (g : ℝ) (hg : 0<g) : IsProbabilityMeasure (orderedPhysicalFKFreeMarkLaw s d J hJ g hg) :=
  orderedNormalizedFKCircleMarks_isProbability s d (graphPoissonTotalIntensity (V:=V) J hJ g hg.le)
    _ (orderedGraphPhysicalTagMass_sum J hJ g hg)

theorem orderedPhysicalFKFreeMarkLaw_integral (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (g : ℝ) (hg : 0<g) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (F : PoissonIIDMarks ((E⊕V)×ℝ)→ℝ) :
    (∫w,F w ∂orderedPhysicalFKFreeMarkLaw s d J hJ g hg)=
      commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg.le) (circleGraphMarkedClusters s d Q) F :=
  orderedNormalizedFKCircleMarks_integral s d (graphPoissonTotalIntensity (V:=V) J hJ g hg.le)
    _ (orderedGraphPhysicalTagMass_sum J hJ g hg) Q hQ F

theorem orderedPhysicalFKFreeMarkLaw_absolutelyContinuous (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) :
    orderedPhysicalFKFreeMarkLaw s d J hJ g hg ≪ graphPoissonPhysicalLaw J hJ g hg.le := by
  unfold orderedPhysicalFKFreeMarkLaw orderedNormalizedFKCircleMarks
  exact withDensity_absolutelyContinuous _ _

def orderedFKCircleConnectedEvent (s d : E→V) (Q : Finset ℝ) (x y : CircleGraphQuery V Q) :
    Set (PoissonIIDMarks ((E⊕V)×ℝ)) :=
  {w | ∀ᶠ M : ℕ in atTop,meshCircleQueries M s d Q (graphPoissonSampleOpen w.2 M) x y=true}

theorem orderedFKCircleConnectedEvent_measurable (s d : E→V) (Q : Finset ℝ)
    (x y : CircleGraphQuery V Q) :
    MeasurableSet (orderedFKCircleConnectedEvent s d Q x y) := by
  let B (M : ℕ) := fun w : PoissonIIDMarks ((E⊕V)×ℝ)=>
    meshCircleQueries M s d Q (graphPoissonSampleOpen w.2 M) x y
  have hB (M : ℕ) : Measurable (B M) :=
    orderedFK_markedMeshObservable_measurable M (fun a=>meshCircleQueries M s d Q a x y)
  have he : orderedFKCircleConnectedEvent s d Q x y =
    ⋃ n : ℕ, ⋂ m : ℕ, ⋂ _ : m≥n,(B m) ⁻¹' {true} := by
    ext w
    simp [orderedFKCircleConnectedEvent,Filter.eventually_atTop,B]
  rw [he]
  exact MeasurableSet.iUnion (fun k=>MeasurableSet.iInter (fun m=>
    MeasurableSet.iInter (fun _ : m≥k=>hB m (measurableSet_singleton true))))

theorem orderedFKCircleConnectedEvent_ae (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (g : ℝ) (hg : 0<g) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (x y : CircleGraphQuery V Q) :
    orderedFKCircleConnectedEvent s d Q x y =ᵐ[graphPoissonPhysicalLaw J hJ g hg.le]
      {w | circleGraphMarkedConnected s d Q x.1 y.1 x.2.val y.2.val x.2.property y.2.property w} := by
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p := orderedGraphPhysicalTagMass (V:=V) J hJ g hg
  change _ =ᵐ[markedPoissonCircleLaw r p] _
  filter_upwards [graphPoissonSample_observations_eventually s d r p
      (orderedGraphPhysicalTagMass_sum J hJ g hg) Q hQ] with w hw
  apply propext
  change (∀ᶠ M : ℕ in atTop,meshCircleQueries M s d Q (graphPoissonSampleOpen w.2 M) x y=true) ↔
    circleGraphMarkedConnected s d Q x.1 y.1 x.2.val y.2.val x.2.property y.2.property w
  constructor
  · intro h
    obtain ⟨M,hM,hS⟩ := (h.and hw).exists
    rw [hS.2] at hM
    exact of_decide_eq_true hM
  · intro h
    filter_upwards [hw] with M hM
    rw [hM.2]
    exact decide_eq_true h

theorem orderedPhysicalFKFreeMarkLaw_connection (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1) (x y : CircleGraphQuery V Q) :
    (orderedPhysicalFKFreeMarkLaw s d J hJ g hg).real (orderedFKCircleConnectedEvent s d Q x y) =
      commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg.le) (circleGraphMarkedClusters s d Q)
        (fun w=>if circleGraphMarkedConnected s d Q x.1 y.1 x.2.val y.2.val x.2.property y.2.property w
          then 1 else 0) := by
  let A := orderedFKCircleConnectedEvent s d Q x y
  have hA : MeasurableSet A := orderedFKCircleConnectedEvent_measurable s d Q x y
  rw [←integral_indicator_one hA,orderedPhysicalFKFreeMarkLaw_integral s d J hJ g hg Q hQ]
  unfold commonPoissonFKMean
  congr 1
  apply integral_congr_ae
  filter_upwards [orderedFKCircleConnectedEvent_ae s d J hJ g hg Q hQ x y] with w hw
  change (w∈A) = _ at hw
  simp [Set.indicator_apply,hw]

theorem orderedPhysicalFKFreeMarkLaw_seam (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (g : ℝ) (hg : 0<g) (x y : V) :
    (orderedPhysicalFKFreeMarkLaw s d J hJ g hg).real
      (orderedFKCircleConnectedEvent s d {0} (x,⟨0,by simp⟩) (y,⟨0,by simp⟩))=
      orderedAnnulusPlainSeamRate s d J g hJ hg.le x y := by
  exact orderedPhysicalFKFreeMarkLaw_connection s d J hJ g hg {0}
    (fun q hq=>by have he : q=0 := Finset.mem_singleton.mp hq; subst q; simp) (x,⟨0,by simp⟩) (y,⟨0,by simp⟩)

end TFIMCKG
