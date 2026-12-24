module

public import TFIMCKG.NewResults.Rods.HeatBath

/-! The rate-one per site rod gap of §6.3, pp. 38–39, L1789. -/
@[expose] public noncomputable section

namespace TFIMCKG

/-- Infimum of the heat-bath Rayleigh quotients over bounded measurable
real functions of the continuum rods with positive variance. -/
def rodHeatBathGap (L : ℕ) (b : Boundary) (K g : ℝ)
    (_hL : 0 < L) (hg : 0 < g) : ℝ :=
  sInf (rodRayleighSet (rodMeasure L b K ⟨g, hg.le⟩))

end TFIMCKG
