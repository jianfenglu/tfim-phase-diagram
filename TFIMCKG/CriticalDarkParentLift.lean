module
public import TFIMCKG.PhysicalCellSweep
public import Mathlib.Analysis.Normed.Operator.Mul

/-! Exact intertwining of an auxiliary dark-state Heisenberg Lindblad
semigroup with the original frustration-free parent heat flow. Jumps
need not be Hermitian and can be restricted by their site labels.
No propagation claim follows merely from this identity. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace ComplexOrder CStarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type}

def criticalAuxDarkJump (J : (H →L[ℂ] H)) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  (2:ℂ) • ContinuousLinearMap.mulLeftRight ℂ _ (star J) J -
    ContinuousLinearMap.mul ℂ _ (star J*J) -
      (ContinuousLinearMap.mul ℂ _).flip (star J*J)

def criticalAuxDarkGenerator (S : Finset I) (J : I→(H →L[ℂ] H)) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ∑ i ∈ S,criticalAuxDarkJump (J i)

def criticalAuxDarkParent (S : Finset I) (J : I→(H →L[ℂ] H)) : (H →L[ℂ] H) :=
  ∑ i ∈ S,star (J i)*J i

theorem criticalAuxDarkJump_apply (J A : (H →L[ℂ] H)) :
    criticalAuxDarkJump J A=(2:ℂ) • (star J*A*J) - (star J*J)*A - A*(star J*J) := by
  rfl

theorem criticalAuxDarkJump_on_vacuum (J A : (H →L[ℂ] H)) (Ω : H) (h : J Ω=0) :
    criticalAuxDarkJump J A Ω= -((star J*J) (A Ω)) := by
  rw [criticalAuxDarkJump_apply]
  simp [mul_apply_eq_comp,h]

theorem criticalAuxDarkGenerator_on_vacuum (S : Finset I) (J : I→(H →L[ℂ] H))
    (A : (H →L[ℂ] H)) (Ω : H) (h : ∀ i∈S,J i Ω=0) :
    criticalAuxDarkGenerator S J A Ω= -(criticalAuxDarkParent S J (A Ω)) := by
  classical
  simp only [criticalAuxDarkGenerator,criticalAuxDarkParent,sum_apply]
  rw [←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi=>criticalAuxDarkJump_on_vacuum (J i) A Ω (h i hi)

set_option maxHeartbeats 1000000 in
theorem criticalAuxDarkHeat_intertwines (S : Finset I) (J : I→(H →L[ℂ] H))
    (A : (H →L[ℂ] H)) (Ω : H) (h : ∀ i∈S,J i Ω=0) (t : ℝ) :
    NormedSpace.exp ((t:ℂ) • criticalAuxDarkGenerator S J) A Ω=
      NormedSpace.exp ((-t:ℂ) • criticalAuxDarkParent S J) (A Ω) := by
  let U := (t:ℂ) • criticalAuxDarkGenerator S J
  let V := (-t:ℂ) • criticalAuxDarkParent S J
  have hStep (B : (H →L[ℂ] H)) : U B Ω=V (B Ω) := by
    change ((t:ℂ) • criticalAuxDarkGenerator S J B) Ω=_
    rw [smul_apply,criticalAuxDarkGenerator_on_vacuum S J B Ω h]
    simp [V,neg_smul,smul_neg]
  have hPow (k : ℕ) : (U^k) A Ω=(V^k) (A Ω) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' U,pow_succ' V]
      change U ((U^k) A) Ω=V ((V^k) (A Ω))
      rw [hStep,ih]
  let eU := (ContinuousLinearMap.apply ℂ (H) Ω).comp
    (ContinuousLinearMap.apply ℂ ((H →L[ℂ] H)) A)
  let eV := ContinuousLinearMap.apply ℂ (H) (A Ω)
  change eU (NormedSpace.exp U)=eV (NormedSpace.exp V)
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℂ)) U,congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℂ)) V,
    eU.map_tsum (NormedSpace.expSeries_summable' U),eV.map_tsum (NormedSpace.expSeries_summable' V)]
  exact tsum_congr fun k=>by
    simp only [map_smul]
    exact congrArg ((k.factorial:ℂ)⁻¹ • ·) (hPow k)

end TFIMCKG
