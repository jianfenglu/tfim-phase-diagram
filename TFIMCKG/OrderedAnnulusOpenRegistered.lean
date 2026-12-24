module
public import TFIMCKG.OrderedAnnulusReferencePhysicalRadial
public import TFIMCKG.OrderedAnnulusMeshEquilibriumSupplier
public import TFIMCKG.OrderedCenteredOpenSupChart
public import TFIMCKG.OrderedOpenThinTerm
public import TFIMCKG.OrderedAnnulusPhysicalWireLaw

/-! Conditional uniqueness in the actual open comparison box,
as opposed to an estimate on an unrelated finite square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedOpenNativeContainedUniqueFailure {L M : ℕ} (x : Site L) (B n : ℕ)
    (w : OrderedOpenNativeBits L M) : Prop :=
  let rad := orderedTrotterSupMetric .free (x,(0 : Fin (M+1)))
  orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst rad
    (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (fun z=>rad z≤B) w) n

theorem orderedAnnulusOpen_conditional_of_mesh
    {B L n : ℕ} (hn : n≤B)
    (M : ℕ) (x : Site L) (h : OrderedOpenCenterFits x B) (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (A : OrderedOpenNativeBits L M→Prop)
    (hLocal : OrderedUniformWireUpper (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
      (orderedAnnulusSquareK B M K g) (orderedAnnulusSquareFailureIndicator B M n) δ)
    (hA : OrderedFKReadsOn (Set.range (orderedOpenCenterEdge h M))ᶜ A)
    (hPos : OrderedOpenNativeOutsidePositive K g A) :
    OrderedOpenNativeCondCeiling K g A (orderedOpenNativeContainedUniqueFailure x B n) δ := by
  let C := orderedOpenCenterSlice h M K g
  let s₀ := @fkTrotterSrc (2*B+1) M .free
  let d₀ := @fkTrotterDst (2*B+1) M .free
  let J₀ := fkTrotterCoupling (L:=2*B+1) (M:=M) (b:=.free) K g
  let F : (FKTrotterEdge (2*B+1) M .free→Bool)→Prop := fun w=>
    orderedFKRadialTwoArmFailure s₀ d₀ (orderedTrotterSupMetric .free (criticalBoxCenter B,0)) w n
  have hRef : OrderedUniformWireUpper s₀ d₀ J₀ (orderedRegisteredIndicator F) δ :=
    orderedAnnulusReference_physical_wire B M n K g δ hLocal
  refine orderedOpenNative_condTest_of_wire_and_sub L M K g hK hg s₀ d₀ J₀ C A _ F δ hA hPos hRef ?_
  intro w hw
  exact (orderedOpenCenter_radialTwoArm_iff h hn M (0 : Fin (M+1)) w).mpr hw

end TFIMCKG
