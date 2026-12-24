module
public import TFIMCKG.OrderedAnnulusReferencePhysicalRadial
public import TFIMCKG.OrderedAnnulusMeshEquilibriumSupplier
public import TFIMCKG.OrderedCenteredTrotterSupRange
public import TFIMCKG.OrderedPeriodicThinTerm
public import TFIMCKG.OrderedAnnulusPhysicalWireLaw

/-! Conditional uniqueness in the actual periodic comparison box,
as opposed to an estimate on an unrelated finite square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedPeriodicContainedUniqueFailure {L M : ℕ} (x : Site L) (B n : ℕ)
    (w : OrderedPeriodicBits L M) : Prop :=
  let rad := orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1)))
  orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst rad
    (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (fun z=>rad z≤B) w) n

theorem orderedAnnulusPeriodic_conditional_of_mesh
    {B L n : ℕ} [NeZero L] (h : 2*B+3≤L) (hn : n≤B)
    (M : ℕ) (x : Site L) (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (A : OrderedPeriodicBits L M→Prop)
    (hLocal : OrderedUniformWireUpper (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
      (orderedAnnulusSquareK B M K g) (orderedAnnulusSquareFailureIndicator B M n) δ)
    (hA : OrderedFKReadsOn (Set.range (orderedTorusCompareEdge h M (orderedTorusCenterOffset h x)))ᶜ A)
    (hPos : OrderedPeriodicOutsidePositive K g A) :
    OrderedPeriodicCondCeiling K g A (orderedPeriodicContainedUniqueFailure x B n) δ := by
  let C := orderedFKSupTorusRegisteredSlice h M (orderedTorusCenterOffset h x) K g
  let s₀ := @fkTrotterSrc (2*B+1) M .free
  let d₀ := @fkTrotterDst (2*B+1) M .free
  let J₀ := fkTrotterCoupling (L:=2*B+1) (M:=M) (b:=.free) K g
  let F : (FKTrotterEdge (2*B+1) M .free→Bool)→Prop := fun w=>
    orderedFKRadialTwoArmFailure s₀ d₀ (orderedTrotterSupMetric .free (criticalBoxCenter B,0)) w n
  have hRef : OrderedUniformWireUpper s₀ d₀ J₀ (orderedRegisteredIndicator F) δ :=
    orderedAnnulusReference_physical_wire B M n K g δ hLocal
  refine orderedPeriodic_condTest_of_wire_and_sub L M K g hK hg s₀ d₀ J₀ C A _ F δ hA hPos hRef ?_
  intro w hw
  exact (orderedCenteredSup_radialTwoArm_iff h hn M (x,(0 : Fin (M+1))) w).mpr hw

end TFIMCKG
