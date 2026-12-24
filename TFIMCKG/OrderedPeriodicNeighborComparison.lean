module
public import TFIMCKG.OrderedPeriodicNeighborSeparation
public import TFIMCKG.OrderedInsetIndexBlockDef
public import TFIMCKG.OrderedMeasuredSeamIdentification

/-! Exact comparison geometry on the physical bond law for each
neighboring pair. The remaining quantitative condition is precisely
hExt for the three tests in this same comparison region. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedPeriodicActualComparison
    (L M n b o A r : ℕ) (hb : 0<b) (hr : 0<r) (hrb : r≤b) (hA : 4≤A)
    (hFit : o+b*(n+1)≤L) :
    OrderedNeighborComparison (FKTrotterVertex L M) (Site L) (OrderedRectBond n n) where
  dist := orderedTrotterSupMetric .periodic
  zero := orderedTrotterSupMetric_zero _
  symm := orderedTrotterSupMetric_symm _
  tri := orderedTrotterSupMetric_tri _
  center := fun i=>(orderedPhysicalAnchorCoord b o i hb hFit,0)
  region := orderedPeriodicNeighborRegion M L n b o A hb hFit
  block := orderedInsetIndexBlocks L b n o
  query := fun x=>(x,0)
  r := r
  j := 6*b
  T := 12*b
  r_pos := hr
  j_pos := by omega
  long := by omega
  long_r := by omega
  pad := by
    intro i t x hx y hy
    have h := orderedPhysicalAnchor_near_block b o M hb hFit i t x hx
    have hTri := orderedTrotterSupMetric_tri .periodic (orderedPhysicalAnchorCoord b o i hb hFit,0) (x,0) y
    have hAb := Nat.mul_le_mul_right b hA
    change orderedTrotterSupMetric .periodic (orderedPhysicalAnchorCoord b o i hb hFit,0) y≤A*b
    omega
  central := by
    intro i t x hx
    have h := orderedPhysicalAnchor_near_block b o M hb hFit i t x hx
    have hNum : 2*b≤6*b/2 := by omega
    exact h.trans hNum

def OrderedPeriodicActualExteriorBudget
    (L M n b o A r : ℕ) (K g m ε : ℝ) (hb : 0<b) (hr : 0<r) (hrb : r≤b) (hA : 4≤A)
    (hFit : o+b*(n+1)≤L) : Prop :=
  let C := orderedPeriodicActualComparison L M n b o A r hb hr hrb hA hFit
  let μ := orderedFKNormalizedGeometry (@fkTrotterSrc L M .periodic) fkTrotterDst (fkTrotterCoupling K g)
  ∀ i P,OrderedFKReadsOn (orderedFKRegionBonds fkTrotterSrc fkTrotterDst (C.region i))ᶜ P →
    0<orderedMeasuredEventMass μ P →
    orderedMeasuredCondMass μ P
      (fun w=>¬orderedFKBlockGeometryGood fkTrotterSrc fkTrotterDst C.dist w (C.region i)
        C.query (C.center i) C.r C.j C.T (C.block i) (m*(b:ℝ)^2))≤ε

end TFIMCKG
