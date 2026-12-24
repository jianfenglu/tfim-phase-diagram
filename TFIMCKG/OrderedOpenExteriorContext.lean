module
public import TFIMCKG.OrderedOpenNeighborComparison
public import TFIMCKG.OrderedNeighborExteriorContext
public import TFIMCKG.OrderedOpenThinTerm

@[expose] public noncomputable section
namespace TFIMCKG

abbrev OrderedOpenNativeExteriorContext
    (L M n b o A r : ℕ) (K g m ε : ℝ) (hb : 0<b) (hr : 0<r) (hrb : r≤b) (hA : 4≤A)
    (hFit : o+b*(n+1)≤L) :=
  OrderedNeighborExteriorContext (orderedOpenNativeSrc L M) (orderedOpenNativeDst L M) (orderedOpenNativeJ L M K g)
    (orderedOpenActualComparison L M n b o A r hb hr hrb hA hFit) (m*(b:ℝ)^2) ε

end TFIMCKG
