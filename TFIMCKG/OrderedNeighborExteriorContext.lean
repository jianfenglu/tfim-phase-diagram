module
public import TFIMCKG.OrderedFKNeighborClosedCost

/-! A common signature for the same normalized exterior test on every
neighbor, kept abstract until the physical joint-cut lemma is applied. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E X I : Type*} [Fintype V] [Fintype E]

def OrderedNeighborExteriorContext
    (s d : E→V) (J : E→ℝ) (C : OrderedNeighborComparison V X I)
    (M q : ℝ) : Prop :=
  ∀ i P,OrderedFKReadsOn (orderedFKRegionBonds s d (C.region i))ᶜ P →
    0<orderedMeasuredEventMass (orderedFKNormalizedGeometry s d J) P →
    orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) P
      (fun w=>¬orderedFKBlockGeometryGood s d C.dist w (C.region i) C.query (C.center i)
        C.r C.j C.T (C.block i) M)≤q

theorem orderedFKNeighborComparison_separatedClosed_of_context
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e) (C : OrderedNeighborComparison V X I)
    (hNear : ∀ x e,C.dist x (s e)≤C.dist x (d e)+1 ∧ C.dist x (d e)≤C.dist x (s e)+1)
    (S : Finset I) (M D N q : ℝ) (hM : 0<M) (hD : 0<D) (hN : 0<N) (hq : 0≤q)
    (hSize : ∀ i∈S,∀ t,((C.block i t).card:ℝ)≤N)
    (hSep : ∀ i∈S,∀ j∈S,i≠j → Disjoint (C.region i) (C.region j))
    (hSeam : ∀ w i,i∈S → ∀ t c,orderedFKSmallCluster s d w C.dist C.r c →
      orderedBlockClusterOccupancy (C.block i t)
        (fun x=> Quotient.mk (fkClusterSetoid s d w) (C.query x)) c≤D)
    (hExt : OrderedNeighborExteriorContext s d J C M q) :
    orderedFKNormalizedJointClosed s d J C.block C.query S≤
      (q+4*Real.exp (-(M/4)^2/(2*(D*N))))^S.card :=
  orderedFKNeighborComparison_separatedClosed s d J hJ C hNear S M D N q hM hD hN hq
    hSize hSep hSeam (fun i _=>hExt i)

end TFIMCKG
