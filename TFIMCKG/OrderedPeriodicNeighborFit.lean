module
public import TFIMCKG.OrderedPeriodicNeighborComparison
public import TFIMCKG.OrderedDyadicOutgoingFace

/-! The actual common comparison region contains all finite local
tests, simultaneously, before taking the large M limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedPeriodicNeighbor_contains_local_radii
    (L M n b o A r R U F : ℕ) (hb : 0<b) (hr : 0<r) (hrb : r≤b)
    (hR : R≤b) (hU : 1≤U) (hF : 1≤F)
    (hA : 24*max U F+4≤A) (hFit : o+b*(n+1)≤L)
    (i : OrderedRectBond n n) (t : Bool) (x : Site L)
    (hx : x∈orderedInsetIndexBlocks L b n o i t) (s : ℕ) (hs : s≤12*b) :
    let q : FKTrotterVertex L M := (x,0)
    let d := orderedTrotterSupMetric .periodic q
    let S := orderedPeriodicNeighborRegion M L n b o A hb hFit i
    {y | d y≤R}⊆S ∧ {y | d y≤U*s}⊆S ∧
      {y | d y≤orderedDyadicFaceDepth F s}⊆S := by
  intro q d S
  let z : FKTrotterVertex L M := (orderedPhysicalAnchorCoord b o i hb hFit,0)
  have hCenter := orderedPhysicalAnchor_near_block b o M hb hFit i t x hx
  have hMax : 1≤max U F := hU.trans (le_max_left _ _)
  have h := orderedNeighborActualFit_radial (orderedTrotterSupMetric .periodic)
    (orderedTrotterSupMetric_tri .periodic) (max U F) A b r R s hMax hA hR hrb hs
    (x:=q) (z:=z) hCenter
  have hU' : U*s≤2*max U F*s := by
    have h₂ : max U F≤2*max U F := by omega
    have h' : U≤2*max U F := (le_max_left _ _).trans h₂
    exact Nat.mul_le_mul_right s h'
  have hF' : orderedDyadicFaceDepth F s≤2*max U F*s := by
    unfold orderedDyadicFaceDepth
    exact Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 (le_max_right U F))
  exact ⟨h.2.1,fun y hy=>h.1 (hy.trans hU'),fun y hy=>h.1 (hy.trans hF')⟩

theorem orderedPeriodicNeighbor_seam_margin_for_local_seed
    (L b q o A R : ℕ) (hb : 0<b) (hR : R≤b) (hA : 1≤A)
    (hLo : A*b≤o) (hHi : o+b*q+A*b<L) (k : Site q) (x : Site L)
    (hx : x∈orderedMeasuredBlock L b q o k) :
    R≤x.1.val ∧ R≤x.2.val ∧ x.1.val+R<L ∧ x.2.val+R<L := by
  have hB := (Finset.mem_filter.mp hx).2
  change o+b*k.1.val≤x.1.val ∧ x.1.val<o+b*(k.1.val+1) ∧
    o+b*k.2.val≤x.2.val ∧ x.2.val<o+b*(k.2.val+1) at hB
  have hbA : b≤A*b := by simpa using Nat.mul_le_mul_right b hA
  have hx₁ := Nat.mul_le_mul_left b k.1.isLt
  have hx₂ := Nat.mul_le_mul_left b k.2.isLt
  change b*(k.1.val+1)≤b*q at hx₁
  change b*(k.2.val+1)≤b*q at hx₂
  omega

end TFIMCKG
