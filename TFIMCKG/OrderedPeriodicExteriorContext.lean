module
public import TFIMCKG.OrderedPeriodicNeighborComparison
public import TFIMCKG.OrderedNeighborExteriorContext
public import TFIMCKG.OrderedPeriodicThinTerm

@[expose] public noncomputable section
namespace TFIMCKG

abbrev OrderedPeriodicNativeExteriorContext
    (L M n b o A r : ℕ) (K g m ε : ℝ) (hb : 0<b) (hr : 0<r) (hrb : r≤b) (hA : 4≤A)
    (hFit : o+b*(n+1)≤L) :=
  OrderedNeighborExteriorContext (orderedPeriodicSrc L M) (orderedPeriodicDst L M) (orderedPeriodicJ L M K g)
    (orderedPeriodicActualComparison L M n b o A r hb hr hrb hA hFit) (m*(b:ℝ)^2) ε

end TFIMCKG
