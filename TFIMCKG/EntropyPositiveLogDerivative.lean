module
public import TFIMCKG.EntropyPositiveLogScalar
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Pointwise noncommutative resolvent derivative and the finite-interval
dominated-integral interface. The latter consumes uniform invertibility on
an open ball around the fixed faithful reference. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.L2Operator Interval RightActions

variable {n : Type*} [Fintype n] [DecidableEq n]

def entropyPositiveLogDenom (A : Matrix n n ℂ) (u : ℝ) : Matrix n n ℂ :=
  1+u • (A-1)

def entropyPositiveLogMatrixIntegrand (A : Matrix n n ℂ) (u : ℝ) : Matrix n n ℂ :=
  (A-1)*Ring.inverse (entropyPositiveLogDenom A u)

def entropyPositiveLogMatrixIntegrandD (A : Matrix n n ℂ) (u : ℝ) :
    Matrix n n ℂ→L[ℝ]Matrix n n ℂ :=
  let R := Ring.inverse (entropyPositiveLogDenom A u)
  ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) R R

theorem entropyPositiveLogMatrixIntegrand_hasFDerivAt (A : Matrix n n ℂ) (u : ℝ)
    (hA : IsUnit (entropyPositiveLogDenom A u)) :
    HasFDerivAt (fun X=>entropyPositiveLogMatrixIntegrand X u)
      (entropyPositiveLogMatrixIntegrandD A u) A := by
  let M := Matrix n n ℂ
  let R := Ring.inverse (entropyPositiveLogDenom A u)
  let J := ContinuousLinearMap.id ℝ M
  have hSub : HasFDerivAt (fun X : M=>X-1) J A := (hasFDerivAt_id A).sub_const 1
  have hDen : HasFDerivAt (fun X=>entropyPositiveLogDenom X u) (u • J) A :=
    (hSub.const_smul u).const_add 1
  obtain ⟨d,hd⟩ := hA
  have hr : R=(↑d⁻¹:M) := by
    change Ring.inverse (entropyPositiveLogDenom A u)=_
    rw [←hd,Ring.inverse_unit]
  have hj := hasFDerivAt_ringInverse (𝕜:=ℝ) d
  rw [hd] at hj
  have hInv : HasFDerivAt (fun X : M=>Ring.inverse (entropyPositiveLogDenom X u))
      ((-ContinuousLinearMap.mulLeftRight ℝ M R R).comp (u • J)) A := by
    rw [hr]
    exact hj.comp A hDen
  let B := (-ContinuousLinearMap.mulLeftRight ℝ M R R).comp (u • J)
  have ht : HasFDerivAt (fun X=>entropyPositiveLogMatrixIntegrand X u)
      ((A-1) • B + J <• R) A := hSub.mul' hInv
  have hLinear : entropyPositiveLogMatrixIntegrandD A u=(A-1) • B + J <• R := by
    apply ContinuousLinearMap.ext
    intro H
    change R*H*R=(A-1)*(-(R*(u • H)*R))+H*R
    have hR : entropyPositiveLogDenom A u*R=1 := by
      rw [←hd,hr]
      exact d.mul_inv
    have he : R=1-u • ((A-1)*R) := by
      unfold entropyPositiveLogDenom at hR
      rw [add_mul,one_mul,smul_mul_assoc] at hR
      exact eq_sub_of_add_eq hR
    calc
      _ = (1-u • ((A-1)*R))*H*R := congrArg (fun Z : M=>Z*H*R) he
      _ = _ := by
        let P : M := A-1
        change (1-u • (P*R))*H*R=P*(-(R*(u • H)*R))+H*R
        have hL : (u • (P*R))*H*R=u • ((P*R)*H*R) := by
          simp only [smul_mul_assoc]
        have hR : P*(R*(u • H)*R)=u • ((P*R)*H*R) := by
          simp only [mul_smul_comm,smul_mul_assoc,mul_assoc]
        rw [sub_mul,one_mul,sub_mul,hL,mul_neg,hR,sub_eq_add_neg,add_comm]
  rw [hLinear]
  exact ht

theorem entropyPositiveLogMatrix_integral_hasFDerivAt (A : Matrix n n ℂ)
    {U : Set (Matrix n n ℂ)} (hU : U∈𝓝 A) (C : ℝ)
    (hmeas : ∀ᶠ X in 𝓝 A,
      AEStronglyMeasurable (entropyPositiveLogMatrixIntegrand X) (volume.restrict (Ι (0:ℝ) 1)))
    (hI : IntervalIntegrable (entropyPositiveLogMatrixIntegrand A) volume 0 1)
    (hmD : AEStronglyMeasurable (entropyPositiveLogMatrixIntegrandD A) (volume.restrict (Ι (0:ℝ) 1)))
    (hUnit : ∀ X∈U,∀ u∈Icc (0:ℝ) 1,IsUnit (entropyPositiveLogDenom X u))
    (hB : ∀ X∈U,∀ u∈Icc (0:ℝ) 1,‖entropyPositiveLogMatrixIntegrandD X u‖≤C) :
    HasFDerivAt (fun X=>∫u in (0:ℝ)..1,entropyPositiveLogMatrixIntegrand X u)
      (∫u in (0:ℝ)..1,entropyPositiveLogMatrixIntegrandD A u) A := by
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le hU hmeas hI hmD
    (bound:=fun _=>C) (Eventually.of_forall ?_) intervalIntegrable_const
    (Eventually.of_forall ?_)
  · intro u hu X hX
    exact hB X hX u (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hu)
  · intro u hu X hX
    exact entropyPositiveLogMatrixIntegrand_hasFDerivAt X u (hUnit X hX u (by
      simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hu))

end TFIMCKG
