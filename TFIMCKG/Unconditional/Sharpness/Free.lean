module

public import TFIMCKG.Unconditional.Sharpness.Halving
public import TFIMCKG.Unconditional.Transfer.Step
public import TFIMCKG.Unconditional.Iteration.Slope
public import TFIMCKG.Unconditional.Slope.Finite
public import TFIMCKG.DisorderedBGPoissonSusceptibility

/-!
The finite FK differential estimate yields a subcritical field slope.
Bound every finite-volume zero-field derivative by this same slope,
then convert to the physical time interval of length g.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open Sharpness

/-- Uniformly bounded integrated correlations below the thermal threshold.
The positive starting coupling in the iteration also allows the target K = 0. -/
theorem subcritical_susceptibility_finite (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hsub : K < tfimThermalCriticalCoupling g) :
    DisorderedInfiniteSusceptibilityFinite K g := by
  apply finite_susceptibility_of_slope K g hK hg
  refine subcritical_slope_of_inputs K g hK hg hsub ?_
  intro P hP
  have hL := costFactor_pos P hg
  have hD := mul_pos hL hP
  exact ⟨costFactor P g + 1, costFactor P g * P, by positivity, hD,
    thermal_step_of_inputs g hg P _ _ hD (finite_step g P hg hP)⟩

/-- Free Poisson susceptibility has a finite limit for every subcritical
ferromagnetic coupling and positive transverse field. -/
theorem subcriticalSharpness : DisorderedBGPoissonFreeSharpness := by
  intro K g hK hg hsub
  have hχ := subcritical_susceptibility_finite K g hK hg hsub
  refine ⟨g * disorderedInfiniteTimeSusceptibility K g,
    ((disorderedCenteredTimeSusceptibility_tendsto K g hK hg hχ).const_mul g).congr ?_⟩
  intro R
  exact (disordered_BG_finite_susceptibility_eq K g R
    (disorderedBGPoissonPhysicalTimePair K g hK hg R)
    (disorderedBGPoissonPhysicalTimePair_match K g hK hg R)).symm

end TFIMCKG
