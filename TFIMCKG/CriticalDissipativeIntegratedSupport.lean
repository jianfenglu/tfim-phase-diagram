module
public import TFIMCKG.CriticalPauliInfluence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Closing the exact physical support algebra under positive weighted
jump integration. The individual signed telescope differences have
zero action on the complementary algebra; no CP assumption is needed
for those differences. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical CStarAlgebra

variable {s I : Type*} [Fintype s] [DecidableEq s] [MeasurableSpace I]

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem criticalPaired_integral_right_comp (μ : Measure I) (D : I→(E→L[ℂ]E))
    (hD : Integrable D μ) (T : E→L[ℂ]E) :
    (∫ i,D i ∂μ)*T=∫ i,D i*T ∂μ := by
  let R := (ContinuousLinearMap.compL ℂ E E E).flip T
  exact (ContinuousLinearMap.integral_comp_comm (E:=E→L[ℂ]E) R hD).symm

private theorem criticalPaired_integral_left_comp (μ : Measure I) (D : I→(E→L[ℂ]E))
    (hD : Integrable D μ) (T : E→L[ℂ]E) :
    T*(∫ i,D i ∂μ)=∫ i,T*D i ∂μ := by
  let L := ContinuousLinearMap.compL ℂ E E E T
  exact (ContinuousLinearMap.integral_comp_comm (E:=E→L[ℂ]E) L hD).symm
end Generic

theorem criticalPauliPairedIntegratedDarkJump_influence_factor
    (μ : Measure I) (X : Finset s) (J : I→CriticalPairedOp s)
    (hD : Integrable (fun i=>criticalAuxDarkJump (J i)) μ)
    (hJ : ∀ᵐ i ∂μ, exteriorDoubledLocalCLM (X:Set s) (J i) ∧
      exteriorDoubledLocalCLM (X:Set s) (star (J i))) :
    (∫ i,criticalAuxDarkJump (J i) ∂μ)*criticalPauliPairedInfluence X=
      ∫ i,criticalAuxDarkJump (J i) ∂μ := by
  rw [criticalPaired_integral_right_comp μ _ hD]
  apply integral_congr_ae
  exact hJ.mono fun i h=>criticalPauliPairedDarkJump_influence_factor X (J i) h.1 h.2

theorem criticalPauliPairedIntegratedDarkJump_disjoint_influence_commute
    (μ : Measure I) (X : Finset s) {Y : Set s} (hd : Disjoint (X:Set s) Y)
    (J : I→CriticalPairedOp s)
    (hD : Integrable (fun i=>criticalAuxDarkJump (J i)) μ)
    (hJ : ∀ᵐ i ∂μ,exteriorDoubledLocalCLM Y (J i) ∧ exteriorDoubledLocalCLM Y (star (J i))) :
    Commute (criticalPauliPairedInfluence X) (∫ i,criticalAuxDarkJump (J i) ∂μ) := by
  change criticalPauliPairedInfluence X*(∫ i,criticalAuxDarkJump (J i) ∂μ)=_
  rw [criticalPaired_integral_left_comp μ _ hD,criticalPaired_integral_right_comp μ _ hD]
  apply integral_congr_ae
  exact hJ.mono fun i h=>(criticalPauliPairedDarkJump_disjoint_influence_commute X hd (J i) h.1 h.2).eq

theorem criticalPauliPairedIntegratedShell_influence_factor
    (μ : Measure I) (X : Finset s) (J K : I→CriticalPairedOp s)
    (hJ : Integrable (fun i=>criticalAuxDarkJump (J i)) μ)
    (hK : Integrable (fun i=>criticalAuxDarkJump (K i)) μ)
    (hJs : ∀ᵐ i ∂μ,exteriorDoubledLocalCLM (X:Set s) (J i) ∧
      exteriorDoubledLocalCLM (X:Set s) (star (J i)))
    (hKs : ∀ᵐ i ∂μ,exteriorDoubledLocalCLM (X:Set s) (K i) ∧
      exteriorDoubledLocalCLM (X:Set s) (star (K i))) :
    ((∫ i,criticalAuxDarkJump (J i) ∂μ)-(∫ i,criticalAuxDarkJump (K i) ∂μ))*
      criticalPauliPairedInfluence X=
        (∫ i,criticalAuxDarkJump (J i) ∂μ)-(∫ i,criticalAuxDarkJump (K i) ∂μ) := by
  rw [sub_mul,criticalPauliPairedIntegratedDarkJump_influence_factor μ X J hJ hJs,
    criticalPauliPairedIntegratedDarkJump_influence_factor μ X K hK hKs]

end TFIMCKG
