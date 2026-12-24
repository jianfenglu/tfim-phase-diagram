module
public import TFIMCKG.OrderedFKLocalGeometryStep

/-! Conditional, but otherwise complete, neighboring geometry to
physical measured closed-edge estimate. A supplied exterior bound
is on exactly the three local failure tests, not already on signs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E X I : Type*} [Fintype V] [Fintype E]

structure OrderedNeighborComparison (V X I : Type*) where
  dist : V→V→ℕ
  zero : ∀ x,dist x x=0
  symm : ∀ x y,dist x y=dist y x
  tri : ∀ x y z,dist x z≤dist x y+dist y z
  center : I→V
  region : I→Set V
  block : I→Bool→Finset X
  query : X→V
  r : ℕ
  j : ℕ
  T : ℕ
  r_pos : 0<r
  j_pos : 0<j
  long : j+j/2≤T
  long_r : 2*r≤T
  pad : ∀ i t,∀ x∈block i t,∀ y,dist (query x) y<2*r → y∈region i
  central : ∀ i t,∀ x∈block i t,dist (center i) (query x)≤j/2

theorem orderedFKNeighborComparison_separatedClosed
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e) (C : OrderedNeighborComparison V X I)
    (hNear : ∀ x e,C.dist x (s e)≤C.dist x (d e)+1 ∧ C.dist x (d e)≤C.dist x (s e)+1)
    (S : Finset I) (M D N q : ℝ) (hM : 0<M) (hD : 0<D) (hN : 0<N) (hq : 0≤q)
    (hSize : ∀ i∈S,∀ t,((C.block i t).card:ℝ)≤N)
    (hSep : ∀ i∈S,∀ j∈S,i≠j → Disjoint (C.region i) (C.region j))
    (hSeam : ∀ w i,i∈S → ∀ t c,orderedFKSmallCluster s d w C.dist C.r c →
      orderedBlockClusterOccupancy (C.block i t)
        (fun x=> Quotient.mk (fkClusterSetoid s d w) (C.query x)) c≤D)
    (hExt : ∀ i∈S,∀ P,OrderedFKReadsOn (orderedFKRegionBonds s d (C.region i))ᶜ P →
      0<orderedMeasuredEventMass (orderedFKNormalizedGeometry s d J) P →
      orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) P
        (fun w=>¬orderedFKBlockGeometryGood s d C.dist w (C.region i) C.query (C.center i)
          C.r C.j C.T (C.block i) M)≤q) :
    orderedFKNormalizedJointClosed s d J C.block C.query S≤
      (q+4*Real.exp (-(M/4)^2/(2*(D*N))))^S.card := by
  let Bad i w := ¬orderedFKBlockGeometryGood s d C.dist w (C.region i) C.query (C.center i)
    C.r C.j C.T (C.block i) M
  let small w (_ : I) := orderedFKSmallCluster s d w C.dist C.r
  have hRead (i) := orderedFKBlockGeometryBad_readsOn s d C.dist (C.region i) C.query (C.center i)
    C.r C.j C.T (C.block i) M
  have hSepBond : ∀ i∈S,∀ j∈S,i≠j →
      Disjoint (orderedFKRegionBonds s d (C.region i)) (orderedFKRegionBonds s d (C.region j)) := by
    intro i hi j hj h
    apply Set.disjoint_left.mpr
    intro e he hf
    exact Set.disjoint_left.mp (hSep i hi j hj h) he.1 hf.1
  have hGeom := orderedFKGeometry_intersection_from_exterior s d J hJ
    (fun i=>orderedFKRegionBonds s d (C.region i)) Bad hRead S q hq hSepBond hExt
  apply orderedFKSeparatedWaveCost s d J hJ C.block C.query S Bad q (M/4) (M/8) (D*N)
    (by positivity) (mul_pos hD hN) small hGeom
  · intro w i hi hB
    have hGo : orderedFKBlockGeometryGood s d C.dist w (C.region i) C.query (C.center i)
        C.r C.j C.T (C.block i) M := by simpa [Bad] using hB
    have hOcc := orderedFKBlockGood_occupancy s d C.dist w (C.region i) C.query C.zero C.symm C.tri
      hNear (C.center i) C.r C.j C.T C.r_pos C.j_pos C.long C.long_r (C.block i) M hM D hD.le
      (C.pad i) (C.central i) hGo.1 hGo.2.1 hGo.2.2 (hSeam w i hi)
    obtain ⟨⟨W,hW,hDom,hComp⟩,hBud⟩ := hOcc
    refine ⟨⟨W,hW,?_,hComp⟩,?_⟩
    · intro t
      convert hDom t using 1 <;> ring
    · intro t
      exact (hBud t).trans (mul_le_mul_of_nonneg_left (hSize i hi t) hD.le)
  · intro w i hi j hj hij _ _
    exact orderedAlarm_supports_disjoint_of_internal (orderedFKClusterSites s d w)
      (orderedFKClusterSites_nonempty s d w) (C.region i) (C.region j) (hSep i hi j hj hij)
      _ _
      (orderedFKSmallAlarmInternal s d w C.dist C.r C.query (C.block i) (C.region i) (C.pad i))
      (orderedFKSmallAlarmInternal s d w C.dist C.r C.query (C.block j) (C.region j) (C.pad j))

end TFIMCKG
