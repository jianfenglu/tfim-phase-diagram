module
public import TFIMCKG.OrderedFKFiniteWiredTraceLaw
public import TFIMCKG.OrderedFKWiredStablePathLimit

/-! An arbitrary bounded observable of the genuine finite timed pinned
trace is the limit of its native common-mesh pinned expectations. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology NNReal BigOperators

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [Nonempty V]
  [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]

def orderedMeshWiredTraceReadout (s d : E→V) (P : Set V) (Q : Finset ℝ)
    (obs : I→CircleGraphQuery V Q) (M : ℕ) (a : GraphFKEdge V E M→Bool) :
    OrderedFKColorTrace I :=
  let T := orderedMeshPinnedTrace M s d P Q a
  (fun i j=>T.1 (obs i) (obs j),fun i=>T.2 (obs i))

theorem orderedPhysicalWiredTraceLaw_mesh_tendsto (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Ico (0:ℝ) 1) (obs : I→CircleGraphQuery V Q)
    (F : OrderedFKColorTrace I→ℝ) (hF : ∀ q,|F q|≤1) :
    Tendsto (fun M : ℕ=>meshCountTiltedMean M (graphMeshTrotterOpen M J g)
      (graphMeshUnpinnedClusters M s d P) (fun a=>F (orderedMeshWiredTraceReadout s d P Q obs M a))) atTop
      (𝓝 (∫ T,F T ∂orderedPhysicalWiredTraceLaw s d P J hJ g hg Q obs)) := by
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p := orderedGraphPhysicalTagMass (V:=V) J hJ g hg
  have hp := orderedGraphPhysicalTagMass_sum (V:=V) J hJ g hg
  let H := fun T : OrderedFKColorTrace (CircleGraphQuery V Q) =>
    F (fun i j=>T.1 (obs i) (obs j),fun i=>T.2 (obs i))
  let L (w : PoissonIIDMarks ((E⊕V)×ℝ)) := H (orderedCirclePinnedTrace s d P Q w)
  have hStable : ∀ᵐ w ∂markedPoissonCircleLaw r p,∀ᶠ M in atTop,
      F (orderedMeshWiredTraceReadout s d P Q obs M (graphPoissonSampleOpen w.2 M))=L w := by
    filter_upwards [orderedPoisson_pinnedTrace_eventually s d P r p hp Q hQ] with w h
    exact h.mono (fun _ h=>congrArg H h)
  have hS (e : E) : (r:ℝ)*(p (.inl e):ℝ)=2*J e := by
    rw [←NNReal.coe_mul,orderedGraphPhysicalTagMass_total_mul J hJ g hg]
    rfl
  have hT (x : V) : (r:ℝ)*(p (.inr x):ℝ)=g := by
    rw [←NNReal.coe_mul,orderedGraphPhysicalTagMass_total_mul J hJ g hg]
    rfl
  rw [orderedPhysicalWiredTraceLaw_integral s d P J hJ g hg Q hQ obs F (measurable_of_finite F)]
  change Tendsto _ _ (𝓝 (∫ w,L w ∂orderedPhysicalFKWiredMarkLaw s d P J hJ g hg))
  rw [orderedPhysicalFKWiredMarkLaw_integral s d P J hJ g hg ∅ (by simp) L]
  exact orderedFKWired_tendsto_stable_path s d J hJ g hg P r p hp hS hT _ L
    (fun _ _=>hF _) hStable

end TFIMCKG
