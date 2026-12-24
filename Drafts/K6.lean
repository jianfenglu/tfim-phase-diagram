module

public import TFIMCKG.NewResults.Providers.K6

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

open MeasureTheory
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem tfim_ordered_two_sided_from_BG_native_nonexceptional_shell
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (K : ℝ) (g : ℝ≥0) (hg : 0<(g:ℝ)) (hOrdered : tfimThermalCriticalCoupling (g:ℝ)<K)
    (B : ℝ→ℕ→ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hFields : OrderedBGFieldRegistration (g:ℝ) M m)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (hOrder : (orderedBGPositiveSet m).Nonempty)
    (exceptional : Set ℝ) (free wired : ℝ→ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hAgree : OrderedBGCountableAgreement
      (fun ρ=>(free ρ:Measure OrderedFKAmbientDyadicCode))
      (fun ρ=>(wired ρ:Measure OrderedFKAmbientDyadicCode)) exceptional)
    (hRegister : ∀ v : ℝ,tfimThermalCriticalCoupling (g:ℝ)<v → v<K →
      ∀ hv : 0≤v,orderedBGRawRatio (g:ℝ) v∉exceptional →
        OrderedBGNativeDyadicComparison g hg v hv
          (free (orderedBGRawRatio (g:ℝ) v)) (wired (orderedBGRawRatio (g:ℝ) v)))
    (hGHS : OrderedFiniteFerromagneticIsingGHS) :
    (OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      Real.exp (-C * ((L : ℝ) + 1)) ≤ tfimGaussianKMSGap L b K g ∧
      (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        Real.exp (-C * ((L : ℝ) + 1)) *
          umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
            gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℝ,
        Real.exp (C * ((L : ℝ) + 1)) * (1 + Real.log ε⁻¹) ≤ t →
        ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
          ρ.PosSemidef → ρ.trace = 1 →
            matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
              (pauliProposals L) t ρ -
                (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤ ε) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact TFIMCKG.tfim_ordered_two_sided_from_BG_native_nonexceptional_shell_proof K g hg hOrdered B M m hFields hWired hOrder exceptional free wired hAgree hRegister hGHS
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end TFIMCKG
-- FROZEN_ANCHOR_SUFFIX_END
