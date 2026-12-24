module
public import TFIMCKG.OrderedFKAmbientNativeAxialRegistration
public import TFIMCKG.OrderedFKAmbientUnboundedAssociation

/-! Assemble the actual free axial registration from the native limit
and verified FKG. Only geometric percolation density, stationarity
and uniqueness remain external to this client. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology

def orderedFKAmbientInfiniteFreeAxialFK (K g a : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (hDensity : a≤(μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam 0)))
    (hTrans : ∀ r,(μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam r)) =
      (μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam 0)))
    (hUnique : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),∀ p q,
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q) :
    OrderedInfiniteFreeAxialFK K g hK hg (μ:Measure OrderedFKAmbientDyadicCode) a where
  inside := orderedFKAmbientInsideConnection
  inside_mono := orderedFKAmbientInsideConnection_mono_window
  finite r N := orderedFKAmbientFreeDyadicLaw (r+N) K hK g hg
  finite_probability r N := orderedFKAmbientFreeDyadicLaw_isProbability (r+N) K hK g hg
  finite_seam r N :=
    (orderedFKAmbientFreeDyadic_axialSeam_eq_Born K g hK hg r N).trans
      (orderedFiniteFreeAxialSeamRate_eq_Born K g hK hg r N).symm
  local_approx r R := by
    have h := orderedFKAmbientInsideConnection_fixedWindow_tendsto K g hK hg μ hμ hSupp R
      (orderedContinuumFKSeam 0) (orderedContinuumFKSeam r)
    have hR : Tendsto (fun n : ℕ=>r+n) atTop atTop := by
      simpa only [Nat.add_comm] using tendsto_add_atTop_nat r
    exact h.comp hR
  percolation_density := hDensity
  percolation_translation := hTrans
  uniqueness := hUnique
  fkg_unbounded := orderedFKAmbientFree_unbounded_association K g hK hg μ hμ hSupp

end TFIMCKG
