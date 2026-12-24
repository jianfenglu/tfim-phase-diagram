module
public import TFIMCKG.CriticalDarkIntegratedLift
public import TFIMCKG.CriticalDissipativePairedContraction

/-! Dark intertwining survives arbitrary finite center restrictions.
No spectral gap for the restricted parent is assumed or inferred. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory NormedSpace
open scoped Classical BigOperators InnerProductSpace CStarAlgebra

variable {H I c : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [MeasurableSpace I]

theorem criticalDissipativeEndExp_nat
    (P : H→L[ℂ]H) (k : ℕ) :
    criticalDissipativeEndExp (-P)^k=criticalDissipativeEndExp ((k:ℝ)•(-P)) := by
  let _ : NormedAlgebra ℚ (H→L[ℂ]H) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold criticalDissipativeEndExp
  rw [←exp_nsmul]
  congr 1
  change k•(-P)=((k:ℝ):ℂ)•(-P)
  rw [←Nat.cast_smul_eq_nsmul ℂ]
  norm_cast

theorem criticalAuxDarkSumIntegralHeat_intertwines
    (S : Finset c) (μ : c→Measure I) (J : c→I→(H→L[ℂ]H)) (A : H→L[ℂ]H) (Ω : H)
    (h : ∀ x∈S,∀ᵐ i ∂μ x,J x i Ω=0)
    (hD : ∀ x∈S,Integrable (fun i=>criticalAuxDarkJump (J x i)) (μ x))
    (hH : ∀ x∈S,Integrable (fun i=>star (J x i)*J x i) (μ x)) (t : ℝ) :
    let D := ∑ x∈S,criticalAuxDarkIntegralGenerator (μ x) (J x)
    let H₀ := ∑ x∈S,criticalAuxDarkIntegralParent (μ x) (J x)
    exp (t•D) A Ω=exp (t•(-H₀)) (A Ω) := by
  intro D H₀
  have ht : t•(-H₀)=(-t:ℂ)•H₀ := by
    change (t:ℂ)•(-H₀)=(-t:ℂ)•H₀
    rw [smul_neg,neg_smul]
  let U := (t:ℂ)•D
  let V := (-t:ℂ)•H₀
  have heD (B : H→L[ℂ]H) : D B Ω=-(H₀ (B Ω)) := by
    dsimp only [D,H₀]
    rw [sum_apply,sum_apply,sum_apply,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx=>
      criticalAuxDarkIntegralGenerator_on_vacuum (μ x) (J x) B Ω (h x hx) (hD x hx) (hH x hx)
  have hStep (B : H→L[ℂ]H) : U B Ω=V (B Ω) := by
    change ((t:ℂ)•D B) Ω=_
    rw [smul_apply,heD]
    simp [V,neg_smul,smul_neg]
  have hPow (k : ℕ) : (U^k) A Ω=(V^k) (A Ω) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' U,pow_succ' V]
      change U ((U^k) A) Ω=V ((V^k) (A Ω))
      rw [hStep,ih]
  let eU := (ContinuousLinearMap.apply ℂ H Ω).comp
    (ContinuousLinearMap.apply ℂ (H→L[ℂ]H) A)
  let eV := ContinuousLinearMap.apply ℂ H (A Ω)
  rw [ht]
  change eU (exp U)=eV (exp V)
  rw [congrFun (exp_eq_tsum (𝕂:=ℂ)) U,congrFun (exp_eq_tsum (𝕂:=ℂ)) V,
    eU.map_tsum (expSeries_summable' U),eV.map_tsum (expSeries_summable' V)]
  exact tsum_congr fun k=>by
    simp only [map_smul]
    exact congrArg ((k.factorial:ℂ)⁻¹•·) (hPow k)

end TFIMCKG
