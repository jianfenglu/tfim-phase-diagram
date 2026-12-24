module
public import TFIMCKG.OrderedFKRegisteredSlice
public import TFIMCKG.OrderedFKShortWireSupplier
public import TFIMCKG.OrderedCenteredTrotterSupChart

/-! Exact centered free-square seed and its all-wiring comparison,
independent of specializing the ambient conditional law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedReferenceCenteredShortMissing (R M r : ℕ) (t : Fin (M+1)) :
    (FKTrotterEdge (2*R+1) M .free→Bool)→ℝ :=
  orderedFKShortArmMissing fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .free (criticalBoxCenter R,t)) (criticalBoxCenter R,t) r

theorem orderedFKTorus_centeredShort_wire
    (R M r : ℕ) (t : Fin (M+1)) (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (hSeed : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r t)≤δ) :
    OrderedUniformWireUpper (@fkTrotterSrc (2*R+1) M .free) fkTrotterDst (fkTrotterCoupling K g)
      (orderedRegisteredIndicator (fun a=>¬orderedFKRadialArm fkTrotterSrc fkTrotterDst
        (orderedTrotterSupMetric .free (criticalBoxCenter R,t)) a (criticalBoxCenter R,t) r)) δ := by
  let s := @fkTrotterSrc (2*R+1) M .free
  let d := @fkTrotterDst (2*R+1) M .free
  let J := fkTrotterCoupling (L:=2*R+1) (M:=M) (b:=.free) K g
  let c : FKTrotterVertex (2*R+1) M := (criticalBoxCenter R,t)
  let rad := orderedTrotterSupMetric .free c
  have hJ : ∀ e,0≤J e := fkTrotterCoupling_nonneg hK hg
  have hw := orderedFK_shortWire_bound_of_free s d J hJ rad c r δ hSeed
  have he : orderedRegisteredIndicator (fun a=>¬orderedFKRadialArm s d rad a c r) =
    orderedFKShortArmMissing s d rad c r := by
    funext a
    by_cases ha : orderedFKRadialArm s d rad a c r <;>
      simp [orderedRegisteredIndicator,orderedFKShortArmMissing,ha]
  change OrderedUniformWireUpper s d J (orderedRegisteredIndicator (fun a=>¬orderedFKRadialArm s d rad a c r)) δ
  rw [he]
  exact hw

end TFIMCKG
