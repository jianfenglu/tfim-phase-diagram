module
public import TFIMCKG.OrderedInsetPhysicalBondIndex

@[expose] public noncomputable section
namespace TFIMCKG

def orderedInsetIndexBlocks (L B n o : ℕ) (i : OrderedRectBond n n) : Bool→Finset (Site L) :=
  fun t=>orderedMeasuredBlock L B (n+1) o
    (if t then orderedRectBondDst i else orderedRectBondSrc i)

end TFIMCKG
