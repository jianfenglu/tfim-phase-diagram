module
public import TFIMCKG.OrderedFKOneBoxBudget
public import TFIMCKG.OrderedFKNeighborClosedCost

/-! The conditional ordered neighboring-bond endpoint names each
remaining static test in the original finite law. No hidden
assumption about a measured sign or any dynamical estimate remains. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E X I : Type*} [Fintype V] [Fintype E]

structure OrderedNeighborTestBudget (V E X I : Type*) [Fintype V] [Fintype E]
    (s d : E→V) (J : E→ℝ) (C : OrderedNeighborComparison V X I)
    (S : Finset I) (M u v z : ℝ) : Prop where
  tests : ∀ i∈S,∀ A,OrderedFKReadsOn (orderedFKRegionBonds s d (C.region i))ᶜ A →
    0<orderedMeasuredEventMass (orderedFKNormalizedGeometry s d J) A →
    orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) A
      (orderedFKBlockTwoArmFailure s d C.dist (C.region i) (C.center i) C.j)≤u ∧
    (∀ t,orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) A
      (orderedFKBlockLowCount s d C.dist (C.region i) C.query C.r (C.block i t) M)≤v) ∧
    (∀ t,orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) A
      (orderedFKBlockLongLoss s d C.dist (C.region i) C.query C.r C.T (C.block i t) M)≤z)

theorem orderedFKNeighborComparison_closed_of_three_tests
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e) (C : OrderedNeighborComparison V X I)
    (hNear : ∀ x e,C.dist x (s e)≤C.dist x (d e)+1 ∧ C.dist x (d e)≤C.dist x (s e)+1)
    (S : Finset I) (M D N u v z : ℝ) (hM : 0<M) (hD : 0<D) (hN : 0<N)
    (hq : 0≤u+2*v+2*z)
    (hSize : ∀ i∈S,∀ t,((C.block i t).card:ℝ)≤N)
    (hSep : ∀ i∈S,∀ j∈S,i≠j → Disjoint (C.region i) (C.region j))
    (hSeam : ∀ w i,i∈S → ∀ t c,orderedFKSmallCluster s d w C.dist C.r c →
      orderedBlockClusterOccupancy (C.block i t)
        (fun x=> Quotient.mk (fkClusterSetoid s d w) (C.query x)) c≤D)
    (hBudget : OrderedNeighborTestBudget V E X I s d J C S M u v z) :
    orderedFKNormalizedJointClosed s d J C.block C.query S≤
      (u+2*v+2*z+4*Real.exp (-(M/4)^2/(2*(D*N))))^S.card := by
  apply orderedFKNeighborComparison_separatedClosed s d J hJ C hNear S M D N _ hM hD hN hq
    hSize hSep hSeam
  intro i hi A hRead hMass
  have h := hBudget.tests i hi A hRead hMass
  exact orderedFKBlockGeometry_bad_conditional_budget (orderedFKNormalizedGeometry s d J)
    (fun w=>div_nonneg (fkFreeBondMarginal_nonneg s d J hJ w) (fkFreePartition_pos s d J hJ).le)
    A hMass s d C.dist (C.region i) C.query (C.center i) C.r C.j C.T (C.block i) M u v z
    h.1 h.2.1 h.2.2

end TFIMCKG
