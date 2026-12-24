module
public import TFIMCKG.OrderedWorldlineConstantGhostKernel
public import TFIMCKG.OrderedRectPinFloorFromPlus

/-! The scalar exact constant-boundary kernel and the existing quantum
pin observable have one common finite-mesh sequence. The latter chart
is made explicit for rectangles: each true crossing edge must occur
exactly once before using this numerical identification. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal

variable {V E H : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype H]
variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Pointwise fixed-sign conditional kernel equals the finite ghost-pin
quantum one-point moment for that exact graph/collar. -/
theorem orderedPoisson_constKernel_spinMoment
    (r : ℝ≥0) (p : V→ℝ≥0) (hp : ∑ x,p x=1) (g : ℝ≥0)
    (hr : ∀ x,r*p x=g) (hg : 0<(g:ℝ))
    (s d : E→V) (h : H→V) (K : ℝ) (x : V) (b : Bool) :
    orderedWorldlineTiltMean (orderedPoissonWorldlineBridge r p)
      (fun w=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath w) (fun _ _=>b))
      (fun w=>spin (orderedPoissonWorldlinePath w x 0)) =
    orderedLocalGhostQuantumMean s d h (fun _=>K) (fun _=>K*spin b) (g:ℝ) x := by
  apply orderedPoisson_constKernel_eq_meshLimit r p hp g hr hg s d h K b
    (fun _ a=>spin (a (x,0))) _ (orderedPoissonPhysicalSpinRiemann _ x)
  apply (orderedLocalGhostMeshMean_tendsto s d h (fun _=>K) (fun _=>K*spin b) (g:ℝ) hg x
    (fun _=>0)).congr
  intro M
  rw [orderedLocalGhostMeshMean_as_Ising]
  exact (orderedGhostPinnedAverage_as_Ising M s d h (fun _=>K) (fun _=>K*spin b)
    (g:ℝ) (fun σ=>spin (σ (x,0)))).symm

/-- Compare the literal hard-pin rectangle to a spin-path kernel given
the exact finite mesh identification of their normalized laws. The
chart is intentionally left explicit here, rather than replacing the
hard-pin rectangle by an unrelated ghost specification. -/
theorem orderedPoisson_constKernel_rectPin_of_meshChart
    (r : ℝ≥0) (p : V→ℝ≥0) (hp : ∑ x,p x=1) (g : ℝ≥0)
    (hr : ∀ x,r*p x=g) (hg : 0<(g:ℝ))
    (n height : ℕ) (z : RectPinVertex n height)
    (s d : E→V) (h : H→V) (K : ℝ) (x : V)
    (hChart : ∀ M,
      fkPinnedExpectation (graphFKSrc (M:=M) (rectPinSrc (n:=n) (h:=height)))
        (graphFKDst rectPinDst)
        (graphPinColumns M (rectPinBottom n height)) (graphPinColumns M (rectPinPositive n height))
        (graphFKCoupling M (fun _=>K) (g:ℝ)) true (fun σ=>spin (σ (z,0))) =
      orderedLocalGhostMeshMean M s d h (fun _=>K) (fun _=>K*spin true) (g:ℝ) x 0) :
    orderedWorldlineTiltMean (orderedPoissonWorldlineBridge r p)
      (fun w=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath w) (fun _ _=>true))
      (fun w=>spin (orderedPoissonWorldlinePath w x 0)) =
    rectPinMean n height K (g:ℝ) z := by
  rw [orderedPoisson_constKernel_spinMoment r p hp g hr hg s d h K x true]
  unfold rectPinMean
  apply tendsto_nhds_unique
    (orderedLocalGhostMeshMean_tendsto s d h (fun _=>K) (fun _=>K*spin true) (g:ℝ) hg x (fun _=>0))
  apply (graphFKExpectation_tendsto_quantumMean rectPinSrc rectPinDst (fun _=>K) (g:ℝ) hg
    (rectPinBottom n height) (rectPinPositive n height) (rectPin_disjoint n height) true
    (fun σ=>spin (σ z)) (fun _=>0)).congr
  exact hChart

end TFIMCKG
