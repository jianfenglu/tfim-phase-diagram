module
public import TFIMCKG.CriticalDarkParentLift
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact dark lift for an integrable family of genuine
jumps, including a continuous clock/frequency pair. The measure and
integrability requirements are explicit; there is no approximation of
the dark vector or claim of spatial propagation here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped InnerProductSpace ComplexOrder CStarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} [MeasurableSpace I]

def criticalAuxDarkIntegralGenerator (μ : Measure I) (J : I → (H →L[ℂ] H)) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ∫ i, criticalAuxDarkJump (J i) ∂μ

def criticalAuxDarkIntegralParent (μ : Measure I) (J : I → (H →L[ℂ] H)) :
    H →L[ℂ] H :=
  ∫ i, star (J i) * J i ∂μ

theorem criticalAuxDarkIntegralGenerator_on_vacuum (μ : Measure I) (J : I → (H →L[ℂ] H))
    (A : H →L[ℂ] H) (Ω : H) (h : ∀ᵐ i ∂μ, J i Ω = 0)
    (hD : Integrable (fun i => criticalAuxDarkJump (J i)) μ)
    (hH : Integrable (fun i => star (J i) * J i) μ) :
    criticalAuxDarkIntegralGenerator μ J A Ω = -(criticalAuxDarkIntegralParent μ J (A Ω)) := by
  let eD := (ContinuousLinearMap.apply ℂ H Ω).comp
    (ContinuousLinearMap.apply ℂ (H →L[ℂ] H) A)
  let eH := ContinuousLinearMap.apply ℂ H (A Ω)
  change eD (∫ i, criticalAuxDarkJump (J i) ∂μ) = -(eH (∫ i, star (J i) * J i ∂μ))
  rw [← eD.integral_comp_comm hD, ← eH.integral_comp_comm hH, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with i hi
  exact criticalAuxDarkJump_on_vacuum (J i) A Ω hi

set_option maxHeartbeats 1000000 in
theorem criticalAuxDarkIntegralHeat_intertwines (μ : Measure I) (J : I → (H →L[ℂ] H))
    (A : H →L[ℂ] H) (Ω : H) (h : ∀ᵐ i ∂μ, J i Ω = 0)
    (hD : Integrable (fun i => criticalAuxDarkJump (J i)) μ)
    (hH : Integrable (fun i => star (J i) * J i) μ) (t : ℝ) :
    NormedSpace.exp ((t:ℂ) • criticalAuxDarkIntegralGenerator μ J) A Ω =
      NormedSpace.exp ((-t:ℂ) • criticalAuxDarkIntegralParent μ J) (A Ω) := by
  let U := (t:ℂ) • criticalAuxDarkIntegralGenerator μ J
  let V := (-t:ℂ) • criticalAuxDarkIntegralParent μ J
  have hStep (B : H →L[ℂ] H) : U B Ω = V (B Ω) := by
    change ((t:ℂ) • criticalAuxDarkIntegralGenerator μ J B) Ω = _
    rw [smul_apply,criticalAuxDarkIntegralGenerator_on_vacuum μ J B Ω h hD hH]
    simp [V,neg_smul,smul_neg]
  have hPow (k : ℕ) : (U^k) A Ω = (V^k) (A Ω) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' U,pow_succ' V]
      change U ((U^k) A) Ω = V ((V^k) (A Ω))
      rw [hStep,ih]
  let eU := (ContinuousLinearMap.apply ℂ H Ω).comp
    (ContinuousLinearMap.apply ℂ (H →L[ℂ] H) A)
  let eV := ContinuousLinearMap.apply ℂ H (A Ω)
  change eU (NormedSpace.exp U) = eV (NormedSpace.exp V)
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℂ)) U,congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℂ)) V,
    eU.map_tsum (NormedSpace.expSeries_summable' U),eV.map_tsum (NormedSpace.expSeries_summable' V)]
  exact tsum_congr fun k => by
    simp only [map_smul]
    exact congrArg ((k.factorial:ℂ)⁻¹ • ·) (hPow k)

end TFIMCKG
