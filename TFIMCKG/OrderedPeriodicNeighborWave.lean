module
public import TFIMCKG.OrderedPeriodicExteriorContext

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedPeriodic_actualSeparated_jointTerm
    (L M n b o A r : ℕ) (K g m ε : ℝ) (hb : 0<b) (hr : 0<r) (hrb : r≤b) (hA : 4≤A)
    (hFit : o+b*(n+1)≤L) (hLo : A*b≤o) (hHi : o+b*(n+1)+A*b<L)
    (hK : 0≤K) (hg : 0<g) (hm : 0<m) (hε : 0≤ε)
    (hExt : OrderedPeriodicNativeExteriorContext L M n b o A r K g m ε hb hr hrb hA hFit)
    (S : Finset (OrderedRectBond n n))
    (hSep : ∀ i∈S,∀ j∈S,i≠j→j∉orderedInsetTypedConflict n A i) :=
  let C := orderedPeriodicActualComparison L M n b o A r hb hr hrb hA hFit
  let D : ℝ := ((8*r+1:ℕ):ℝ)^2
  let N : ℝ := (b:ℝ)^2
  have hN : 0<N := by unfold N; positivity
  have hD : 0<D := by unfold D; positivity
  let hSize (i : OrderedRectBond n n) (_ : i∈S) (t : Bool) : ((C.block i t).card:ℝ)≤N := by
    have hh := orderedMeasuredBlock_card_exact L b (n+1) o hFit
      (if t then orderedRectBondDst i else orderedRectBondSrc i)
    change (((orderedMeasuredBlock L b (n+1) o
      (if t then orderedRectBondDst i else orderedRectBondSrc i)).card:ℕ):ℝ)≤(b:ℝ)^2
    exact_mod_cast hh.le
  have hSep' : ∀ i∈S,∀ j∈S,i≠j→Disjoint (C.region i) (C.region j) := by
    intro i hi j hj hne
    exact orderedPeriodicNeighborRegion_disjoint b o A hb hFit hLo hHi (hSep i hi j hj hne)
  let s := @fkTrotterSrc L M .periodic
  let d := @fkTrotterDst L M .periodic
  let J := fkTrotterCoupling (L:=L) (M:=M) (b:=.periodic) K g
  have hJ : ∀ e,0≤J e := fkTrotterCoupling_nonneg hK hg
  have hSeam : ∀ w i,i∈S→∀ t c,orderedFKSmallCluster s d w C.dist C.r c →
      orderedBlockClusterOccupancy (C.block i t)
        (fun x=>Quotient.mk (fkClusterSetoid s d w) (C.query x)) c≤D := by
    intro w i _ t c hc
    exact orderedTrotterSmallCluster_occupancy .periodic w r (C.block i t) c hc
  orderedFKNeighborComparison_separatedClosed_of_context s d J hJ C
    (orderedTrotterSupMetric_near .periodic) S (m*N) D N ε (mul_pos hm hN) hD hN hε hSize hSep' hSeam
    hExt

def orderedPeriodic_actualSeparated_closed
    (L M n b o A r : ℕ) (K g m ε : ℝ) (hb : 0<b) (hr : 0<r) (hrb : r≤b) (hA : 4≤A)
    (hFit : o+b*(n+1)≤L) (hLo : A*b≤o) (hHi : o+b*(n+1)+A*b<L)
    (hK : 0≤K) (hg : 0<g) (hm : 0<m) (hε : 0≤ε)
    (hExt : OrderedPeriodicNativeExteriorContext L M n b o A r K g m ε hb hr hrb hA hFit)
    (S : Finset (OrderedRectBond n n))
    (hSep : ∀ i∈S,∀ j∈S,i≠j→j∉orderedInsetTypedConflict n A i) :=
  let K₀ := orderedPeriodic_actualSeparated_jointTerm L M n b o A r K g m ε hb hr hrb hA hFit hLo hHi
    hK hg hm hε hExt S hSep
  (orderedFKMeasuredJoint_eq_actual_wave L M .periodic K g (orderedInsetIndexBlocks L b n o) S).symm.le.trans K₀

end TFIMCKG
