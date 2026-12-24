module
public import TFIMCKG.OrderedRegisteredContextCalculus
public import TFIMCKG.OrderedCenteredOpenSupChart

/-! Single source of truth for the physical sender/receiver and each
conditional test. This is an inferred specialization, not an additional
proof comparing two different-looking physical partition sums. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedOpenNativeBits (L M : ℕ) := FKTrotterEdge L M .free→Bool

abbrev orderedOpenNativeSrc (L M : ℕ) := @fkTrotterSrc L M .free
abbrev orderedOpenNativeDst (L M : ℕ) := @fkTrotterDst L M .free
abbrev orderedOpenNativeJ (L M : ℕ) (K g : ℝ) := fkTrotterCoupling (L:=L) (M:=M) (b:=.free) K g

abbrev orderedOpenNativeGeometryLaw (L M : ℕ) (K g : ℝ) :=
  orderedFKNormalizedGeometry (orderedOpenNativeSrc L M) (orderedOpenNativeDst L M) (orderedOpenNativeJ L M K g)

abbrev OrderedOpenNativeOutsidePositive {L M : ℕ} (K g : ℝ) :=
  orderedRegisteredCondSupport (orderedOpenNativeSrc L M) (orderedOpenNativeDst L M) (orderedOpenNativeJ L M K g)

abbrev OrderedOpenNativeCondCeiling {L M : ℕ} (K g : ℝ) :=
  orderedRegisteredCondTest (orderedOpenNativeSrc L M) (orderedOpenNativeDst L M) (orderedOpenNativeJ L M K g)

def orderedOpenNative_condTest_of_wire_and_sub
    {V E : Type} [Fintype V] [Fintype E] (L M : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g) :=
  @orderedRegistered_condTest_of_wire_and_sub V (FKTrotterVertex L M) E (FKTrotterEdge L M .free)
    _ _ _ _ (orderedOpenNativeSrc L M) (orderedOpenNativeDst L M) (orderedOpenNativeJ L M K g)
    (fkTrotterCoupling_nonneg hK hg)

def orderedOpenNative_condTest_imp
    (L M : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g) :=
  @orderedRegistered_condTest_imp (FKTrotterVertex L M) (FKTrotterEdge L M .free)
    _ _ (orderedOpenNativeSrc L M) (orderedOpenNativeDst L M) (orderedOpenNativeJ L M K g)
    (fkTrotterCoupling_nonneg hK hg)

end TFIMCKG
