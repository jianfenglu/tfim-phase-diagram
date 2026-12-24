module
public import TFIMCKG.OrderedFKAmbientHaloMovingHitLimit
public import TFIMCKG.OrderedFKWindowWholeColumnWitness

/-! Infinite physical reach is exactly the intersection of actual fixed
wall hits on simple decoded ambient mark codes. A hit must give an
actual timed endpoint, not a synthetic ghost time. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology
set_option warn.classDefReducibility false
attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

def orderedFKAmbientSpaceRadius (z : ℤ×ℤ) : ℕ := max z.1.natAbs z.2.natAbs

theorem orderedFKAmbientSpaceRadius_inside (R : ℕ) (x : Site (2*R+1)) :
    orderedFKAmbientSpaceRadius (orderedCenteredPhysicalSite R x)≤R := by
  unfold orderedFKAmbientSpaceRadius orderedCenteredPhysicalSite
  have h1 := x.1.isLt
  have h2 := x.2.isLt
  exact max_le (by omega) (by omega)

theorem orderedFKAmbientSpaceRadius_boundary (R : ℕ) (x : Site (2*R+1))
    (h : criticalBoxBoundary R x) :
    orderedFKAmbientSpaceRadius (orderedCenteredPhysicalSite R x)=R := by
  apply le_antisymm (orderedFKAmbientSpaceRadius_inside R x)
  unfold orderedFKAmbientSpaceRadius orderedCenteredPhysicalSite criticalBoxBoundary at *
  rcases h with h|h|h|h
  · exact (by omega : R≤((x.1.val:ℤ)-(R:ℤ)).natAbs).trans (le_max_left _ _)
  · exact (by omega : R≤((x.1.val:ℤ)-(R:ℤ)).natAbs).trans (le_max_left _ _)
  · exact (by omega : R≤((x.2.val:ℤ)-(R:ℤ)).natAbs).trans (le_max_right _ _)
  · exact (by omega : R≤((x.2.val:ℤ)-(R:ℤ)).natAbs).trans (le_max_right _ _)

theorem orderedFKAmbientHaloFixedHit_timedWitness (r : ℕ) (p : OrderedContinuumFKPoint)
    (x : Site (2*r+1)) (hx : orderedCenteredPhysicalSite r x=p.1)
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C)
    (h : C∈orderedFKAmbientHaloFixedHit r x p.2.val) :
    ∃ q : OrderedContinuumFKPoint,orderedFKAmbientSpaceRadius q.1=r+1∧
      C∈orderedFKAmbientInsideConnection (r+1) p q := by
  let R := r+1
  let P := orderedCenteredHaloPinned r R
  let f := orderedFKCenteredTag R
  let Q : Finset ℝ := {p.2.val}
  let X : CircleGraphQuery (Site (2*R+1)) Q :=
    (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x),⟨p.2.val,by simp [Q]⟩)
  have hQ (t : ℝ) (ht : t∈Q) : t∈Ico (0:ℝ) 1 := by
    have h : t=p.2.val := by simpa [Q] using ht
    exact h.symm ▸ p.2.property
  have hf (z : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) :
      orderedFKAmbientIsDeath (f z)=orderedFKTagIsDeath z := by cases z <;> rfl
  obtain ⟨w,hw⟩ := orderedFKWindowDecodedSample_exists C hC f
  have hW (j : Fin w.1) : (w.2 j).2∈Set.Ico (0:ℝ) 1 :=
    orderedFKDecodedTime_mem_unit ((hw (w.2 j)).1 ⟨j,rfl⟩)
  have hCode := orderedFKWindowDecodedSample_code_eq C hC f hf w hw
  change (∀ᶠ n : ℕ in atTop,orderedFKWindowPointColumnDyadic orderedRectBondSrc orderedRectBondDst
    P X.1 X.2.val (orderedFKDyadicRestrict f C) n) at h
  rw [hCode] at h
  have hP := (orderedFKWindowPointColumn_eventual_supported_sample orderedRectBondSrc orderedRectBondDst
    P w Q hW hQ X).mp h
  obtain ⟨y,hy,t,ht,hPath⟩ := orderedFKWindowPointColumn_circle_timedWitness orderedRectBondSrc orderedRectBondDst
    P w Q X hW hQ hP
  let q : OrderedContinuumFKPoint := (orderedCenteredPhysicalSite R y,⟨t,ht⟩)
  refine ⟨q,orderedFKAmbientSpaceRadius_boundary _ _ ((orderedCenteredHaloPinned_eq_outerBoundary r y).mp hy),?_⟩
  refine ⟨X.1,y,(orderedCenteredDLR_innerPhysical (Nat.lt_succ_self r) x).trans hx,rfl,?_⟩
  rw [hCode]
  exact hPath

theorem orderedFKAmbientHaloFixedHit_of_farReached (r : ℕ) (p q : OrderedContinuumFKPoint)
    (x : Site (2*r+1)) (hx : orderedCenteredPhysicalSite r x=p.1)
    (C : OrderedFKAmbientDyadicCode) (hq : r<orderedFKAmbientSpaceRadius q.1)
    (h : C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q) :
    C∈orderedFKAmbientHaloFixedHit r x p.2.val := by
  obtain ⟨R,hR⟩ := Set.mem_iUnion.mp h
  obtain ⟨u,v,hu,hv,hPath⟩ := hR
  have hUp := orderedFKAmbientSpaceRadius_inside R v
  rw [hv] at hUp
  have hr : r<R := hq.trans_le hUp
  let z := orderedCenteredDLRVertexEquiv hr (.inl x)
  have huz : u=z := orderedCenteredPhysicalSite_inj R
    (hu.trans ((orderedCenteredDLR_innerPhysical hr x).trans hx).symm)
  have hvout : v∈orderedCenteredHaloPinned r R := by
    by_contra hh
    obtain ⟨(y|y),rfl⟩ := (orderedCenteredDLRVertexEquiv hr).surjective v
    · rw [orderedCenteredDLR_innerPhysical] at hv
      exact (not_le_of_gt hq) (hv ▸ orderedFKAmbientSpaceRadius_inside r y)
    · exact hh y.property
  have hH : C∈orderedFKWindowPointColumnEvent orderedRectBondSrc orderedRectBondDst
      (orderedCenteredHaloPinned r R) z p.2.val (orderedFKCenteredTag R) := by
    rw [huz] at hPath
    exact hPath.mono (fun n hn=>⟨(v,halfOpenCircleCell (orderedFKDyadicMeshSize n) q.2.val),hvout,hn⟩)
  rw [orderedFKAmbientHaloPointColumn_event_eq hr x p.2.val] at hH
  unfold orderedFKAmbientHaloFixedHit
  rwa [orderedFKAmbientWiredShell_pins]

theorem orderedFKAmbientHalo_interHit_iff_unbounded
    (b : ℕ) (p : OrderedContinuumFKPoint) (x : ∀ n : ℕ,Site (2*(b+n)+1))
    (hx : ∀ n,orderedCenteredPhysicalSite (b+n) (x n)=p.1)
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C) :
    C∈(⋂ n,orderedFKAmbientHaloFixedHit (b+n) (x n) p.2.val) ↔
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p := by
  constructor
  · intro h n
    obtain ⟨q,hq,hInside⟩ := orderedFKAmbientHaloFixedHit_timedWitness (b+n) p (x n) (hx n) C hC
      (Set.mem_iInter.mp h n)
    exact ⟨q,by change n<orderedFKAmbientSpaceRadius q.1; rw [hq]; omega,
      Set.mem_iUnion.mpr ⟨b+n+1,hInside⟩⟩
  · intro h
    apply Set.mem_iInter.mpr
    intro n
    obtain ⟨q,hq,hPath⟩ := h (b+n)
    exact orderedFKAmbientHaloFixedHit_of_farReached (b+n) p q (x n) (hx n) C hq hPath

end TFIMCKG
