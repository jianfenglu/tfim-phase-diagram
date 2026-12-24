module
public import TFIMCKG.OrderedRegisteredContextCalculus
public import TFIMCKG.OrderedFKTorusRegisteredSlice

/-! Single source of truth for the physical sender/receiver and each
conditional test. This is an inferred specialization, not an additional
proof comparing two different-looking physical partition sums. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedPeriodicBits (L M : ℕ) := FKTrotterEdge L M .periodic→Bool

abbrev orderedPeriodicSrc (L M : ℕ) := @fkTrotterSrc L M .periodic
abbrev orderedPeriodicDst (L M : ℕ) := @fkTrotterDst L M .periodic
abbrev orderedPeriodicJ (L M : ℕ) (K g : ℝ) := fkTrotterCoupling (L:=L) (M:=M) (b:=.periodic) K g

abbrev orderedPeriodicGeometryLaw (L M : ℕ) (K g : ℝ) :=
  orderedFKNormalizedGeometry (orderedPeriodicSrc L M) (orderedPeriodicDst L M) (orderedPeriodicJ L M K g)

abbrev OrderedPeriodicOutsidePositive {L M : ℕ} (K g : ℝ) :=
  orderedRegisteredCondSupport (orderedPeriodicSrc L M) (orderedPeriodicDst L M) (orderedPeriodicJ L M K g)

abbrev OrderedPeriodicCondCeiling {L M : ℕ} (K g : ℝ) :=
  orderedRegisteredCondTest (orderedPeriodicSrc L M) (orderedPeriodicDst L M) (orderedPeriodicJ L M K g)

def orderedPeriodic_condTest_of_wire_and_sub
    {V E : Type} [Fintype V] [Fintype E] (L M : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g) :=
  @orderedRegistered_condTest_of_wire_and_sub V (FKTrotterVertex L M) E (FKTrotterEdge L M .periodic)
    _ _ _ _ (orderedPeriodicSrc L M) (orderedPeriodicDst L M) (orderedPeriodicJ L M K g)
    (fkTrotterCoupling_nonneg hK hg)

def orderedPeriodic_condTest_imp
    (L M : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g) :=
  @orderedRegistered_condTest_imp (FKTrotterVertex L M) (FKTrotterEdge L M .periodic)
    _ _ (orderedPeriodicSrc L M) (orderedPeriodicDst L M) (orderedPeriodicJ L M K g)
    (fkTrotterCoupling_nonneg hK hg)

end TFIMCKG
