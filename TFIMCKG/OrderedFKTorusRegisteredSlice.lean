module
public import TFIMCKG.OrderedFKRegisteredSlice
public import TFIMCKG.OrderedCenteredTrotterSupChart

/-! A ready-to-instantiate registered physical free square on the
ambient periodic graph. The complement is the actual torus exterior. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedFKSupTorusRegisteredSlice {R L : ℕ} [NeZero L] (h : 2*R+3≤L)
    (M : ℕ) (o : Site L) (K g : ℝ) :
    OrderedFKRegisteredSlice (@fkTrotterSrc L M .periodic) fkTrotterDst (fkTrotterCoupling K g)
      (@fkTrotterSrc (2*R+1) M .free) fkTrotterDst (fkTrotterCoupling K g) where
  v := orderedTorusCompareVertex h M o
  e := orderedTorusCompareEdge h M o
  weight := orderedTorusCompare_weight_eq h M o K g

end TFIMCKG
