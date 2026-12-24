module
public import TFIMCKG.OrderedPeriodicThinTerm
public import TFIMCKG.OrderedCenteredFreeSeedLaw

/-! The only free centered-arm seed is stated on the true local
Trotter square. In the ambient physical torus it yields the same
short connection under any positive event on the complementary bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedPeriodicShortMissing {L M : ℕ} (q : FKTrotterVertex L M) (r : ℕ)
    (w : OrderedPeriodicBits L M) : Prop :=
  ¬orderedFKRadialArm fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .periodic q) w q r

theorem orderedFKTorus_short_conditional_of_seed
    {R L r : ℕ} [NeZero L] (h : 2*R+3≤L) (hr : r≤R)
    (M : ℕ) (q : FKTrotterVertex L M) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (A : OrderedPeriodicBits L M→Prop) (δ : ℝ)
    (hSeed : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r q.2)≤δ)
    (hA : OrderedFKReadsOn (Set.range (orderedTorusCompareEdge h M (orderedTorusCenterOffset h q.1)))ᶜ A)
    (hPos : OrderedPeriodicOutsidePositive K g A) :
    OrderedPeriodicCondCeiling K g A (orderedPeriodicShortMissing q r) δ := by
  let C := orderedFKSupTorusRegisteredSlice h M (orderedTorusCenterOffset h q.1) K g
  let s₀ := @fkTrotterSrc (2*R+1) M .free
  let d₀ := @fkTrotterDst (2*R+1) M .free
  let J₀ := fkTrotterCoupling (L:=2*R+1) (M:=M) (b:=.free) K g
  let F : (FKTrotterEdge (2*R+1) M .free→Bool)→Prop := fun w=>
    ¬orderedFKRadialArm s₀ d₀ (orderedTrotterSupMetric .free (criticalBoxCenter R,q.2))
      w (criticalBoxCenter R,q.2) r
  have hRef : OrderedUniformWireUpper s₀ d₀ J₀ (orderedRegisteredIndicator F) δ :=
    orderedFKTorus_centeredShort_wire R M r q.2 K g δ hK hg hSeed
  refine orderedPeriodic_condTest_of_wire_and_sub L M K g hK hg s₀ d₀ J₀ C A _ F δ hA hPos hRef ?_
  intro w hw
  exact (orderedCenteredSup_radialArm_eq h hr M q w).not.mpr hw

end TFIMCKG
