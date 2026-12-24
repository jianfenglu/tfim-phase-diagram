module
public import TFIMCKG.OrderedOpenThinTerm
public import TFIMCKG.OrderedCenteredFreeSeedLaw

/-! The only free centered-arm seed is stated on the true local
Trotter square. In the ambient physical open square it yields the same
short connection under any positive event on the complementary bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedOpenNativeShortMissing {L M : ℕ} (q : FKTrotterVertex L M) (r : ℕ)
    (w : OrderedOpenNativeBits L M) : Prop :=
  ¬orderedFKRadialArm fkTrotterSrc fkTrotterDst (orderedTrotterSupMetric .free q) w q r

theorem orderedFKOpen_short_conditional_of_seed
    {R L r : ℕ} (hr : r≤R)
    (M : ℕ) (q : FKTrotterVertex L M) (h : OrderedOpenCenterFits q.1 R) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (A : OrderedOpenNativeBits L M→Prop) (δ : ℝ)
    (hSeed : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r q.2)≤δ)
    (hA : OrderedFKReadsOn (Set.range (orderedOpenCenterEdge h M))ᶜ A)
    (hPos : OrderedOpenNativeOutsidePositive K g A) :
    OrderedOpenNativeCondCeiling K g A (orderedOpenNativeShortMissing q r) δ := by
  let C := orderedOpenCenterSlice h M K g
  let s₀ := @fkTrotterSrc (2*R+1) M .free
  let d₀ := @fkTrotterDst (2*R+1) M .free
  let J₀ := fkTrotterCoupling (L:=2*R+1) (M:=M) (b:=.free) K g
  let F : (FKTrotterEdge (2*R+1) M .free→Bool)→Prop := fun w=>
    ¬orderedFKRadialArm s₀ d₀ (orderedTrotterSupMetric .free (criticalBoxCenter R,q.2))
      w (criticalBoxCenter R,q.2) r
  have hRef : OrderedUniformWireUpper s₀ d₀ J₀ (orderedRegisteredIndicator F) δ :=
    orderedFKTorus_centeredShort_wire R M r q.2 K g δ hK hg hSeed
  refine orderedOpenNative_condTest_of_wire_and_sub L M K g hK hg s₀ d₀ J₀ C A _ F δ hA hPos hRef ?_
  intro w hw
  exact (orderedOpenCenter_radialArm_iff h hr M q.2 w).not.mpr hw

end TFIMCKG
