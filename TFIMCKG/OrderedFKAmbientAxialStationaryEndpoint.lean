module
public import TFIMCKG.OrderedFKAmbientAxialFromPercolation
public import TFIMCKG.OrderedFKAmbientReachedStationary

/-! Final native axial lower bound with FKG and translation supplied
by the actual free thermodynamic law. The two external probabilistic
inputs are positive percolation density and uniqueness on that law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical Topology

theorem orderedFKAmbientAxialBornLower_from_density_unique
    (K g a : ℝ) (hK : 0≤K) (hg : 0<g) (ha : 0≤a)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (hDensity : a≤(μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam 0)))
    (hUnique : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),∀ p q,
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q) :
    OrderedAxialBornLimitLower K g (a^2) := by
  exact orderedAxialBornLimitLower_of_infinite_free_FK K g a hK hg ha (μ:Measure OrderedFKAmbientDyadicCode)
    (orderedFKAmbientInfiniteFreeAxialFK K g a hK hg μ hμ hSupp hDensity
      (orderedFKAmbientFree_unbounded_axial_stationarity K g hK hg μ hμ hSupp) hUnique)

end TFIMCKG
