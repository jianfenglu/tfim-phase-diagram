module
public import TFIMCKG.OrderedPeriodicSeedColorGeometry

/-! Local short arm in the correct common comparison box under
every exterior event of its registered seed neighborhood. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedFKPeriodic_local_short_conditional_of_seed
    {L R r : ℕ} [NeZero L] (h : 2*R+3≤L) (hr : r≤R) (M : ℕ) (x : Site L)
    (K g δ : ℝ) (hK : 0≤K) (hg : 0<g)
    (S : Set (FKTrotterVertex L M)) (P : (FKTrotterEdge L M .periodic→Bool)→Prop)
    (hFit : ∀ y,orderedTrotterSupMetric .periodic (x,(0 : Fin (M+1))) y≤r→ y∈S)
    (hRead : OrderedFKReadsOn (Set.range (orderedTorusCompareEdge h M (orderedTorusCenterOffset h x)))ᶜ P)
    (hSeed : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r (0 : Fin (M+1)))≤δ)
    (hPos : OrderedPeriodicOutsidePositive K g P) :
    let q := fun z : Site L=>(z,(0 : Fin (M+1)))
    OrderedPeriodicCondCeiling K g P (fun w=>¬orderedFKBlockLocalArm fkTrotterSrc fkTrotterDst
      (orderedTrotterSupMetric .periodic) w S q r x) δ := by
  intro q
  have hRef := orderedFKTorus_short_conditional_of_seed h hr M (q x) K g hK hg P δ hSeed hRead hPos
  refine orderedPeriodic_condTest_imp L M K g hK hg P _ _ δ hPos ?_ hRef
  intro w hw
  exact (not_congr (orderedFKLocalArm_full_of_fit fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .periodic) w S q r x hFit)).mp hw

end TFIMCKG
