module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
public import TFIMCKG.FieldCutPhaseBoundary
public import TFIMCKG.OrderedNativeFromBGMovingWired
import TFIMCKG.NewResults.Providers.K3
import TFIMCKG.NewResults.Assembly.Critical

/-! Theorem 1.3(iii). The inherited ordered hypotheses enter the
slowdown direction only. Corollary 2.12 supplies the three upper rates. -/

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

open MeasureTheory
open scoped NNReal

theorem tfim_ordered_two_sided_from_BG_native_nonexceptional_shell_proof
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
  ⟨tfim_CKG_both_exponential_from_BG_native_nonexceptional_shell
    K g hg hOrdered B M m hFields hWired hOrder exceptional free wired hAgree hRegister hGHS,
    tfim_exponential_rates_proof K (g:ℝ)
      ((tfimThermalCriticalCoupling_nonneg _).trans hOrdered.le) hg⟩

end TFIMCKG
