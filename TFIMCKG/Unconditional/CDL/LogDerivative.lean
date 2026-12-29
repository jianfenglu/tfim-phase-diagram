module
public import TFIMCKG.EntropyPositiveLogUniform

/-! # Differential of the logarithm on matrix modes

The real Fréchet derivative from the positive-log calculation extends
complex-linearly to matrices. The commutator identity evaluates it between
different energies, and an explicit integral gives the commuting case. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Interval

variable {n : Type} [Fintype n] [DecidableEq n]
variable {A T : Matrix n n ℂ}

def logD (A : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ∫ u in (0:ℝ)..1, entropyPositiveLogMatrixIntegrandD A u

private theorem continuousOn_resolvent (hA : A.PosDef) :
    ContinuousOn (fun u => Ring.inverse (entropyPositiveLogDenom A u)) (Icc (0:ℝ) 1) := by
  intro u hu
  obtain ⟨d,hd⟩ := entropyPositiveLog_denom_isUnit hA hu
  have hD : Continuous (entropyPositiveLogDenom A) := by unfold entropyPositiveLogDenom; fun_prop
  have hInv : ContinuousAt Ring.inverse (entropyPositiveLogDenom A u) :=
    hd ▸ NormedRing.inverse_continuousAt d
  exact (hInv.comp hD.continuousAt).continuousWithinAt

theorem logD_apply (hA : A.PosDef) (T : Matrix n n ℂ) :
    logD A T = ∫ u in (0:ℝ)..1, Ring.inverse (entropyPositiveLogDenom A u) *
      T * Ring.inverse (entropyPositiveLogDenom A u) := by
  have hc := continuousOn_resolvent hA
  have hF : ContinuousOn (entropyPositiveLogMatrixIntegrandD A) (Icc (0:ℝ) 1) :=
    ((ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ)).continuous.comp_continuousOn hc).clm_apply hc
  exact ContinuousLinearMap.intervalIntegral_apply (hF.intervalIntegrable_of_Icc zero_le_one) T

theorem logD_smul (hA : A.PosDef) (z : ℂ) (T : Matrix n n ℂ) :
    logD A (z • T) = z • logD A T := by
  simp only [logD_apply hA, Matrix.mul_smul, Matrix.smul_mul, intervalIntegral.integral_smul]

private theorem resolvent_comm {D B : Matrix n n ℂ} (hD : IsUnit D) (h : Commute D B) :
    Ring.inverse D * B = B * Ring.inverse D := by
  rw [Ring.inverse_mul_eq_iff_eq_mul _ _ _ hD, ← mul_assoc, h.eq,
    Ring.mul_inverse_cancel_right _ _ hD]

private theorem logD_integrand_comm {u : ℝ} (hu : IsUnit (entropyPositiveLogDenom A u))
    (T : Matrix n n ℂ) :
    Ring.inverse (entropyPositiveLogDenom A u) * (A*T-T*A) *
      Ring.inverse (entropyPositiveLogDenom A u) =
      entropyPositiveLogMatrixIntegrand A u * T - T * entropyPositiveLogMatrixIntegrand A u := by
  let D := entropyPositiveLogDenom A u
  let R := Ring.inverse D
  let B := A-1
  have h : A*T-T*A = B*T*D-D*T*B := by
    change A*T-T*A = B*T*(1+u • B)-(1+u • B)*T*B
    simp only [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_assoc]
    unfold B
    simp only [Matrix.sub_mul, Matrix.mul_sub, mul_one, one_mul]
    abel
  have hr : R * B = B * R :=
    resolvent_comm hu ((Commute.one_left B).add_left ((Commute.refl B).smul_left u))
  change R*(A*T-T*A)*R = B*R*T-T*(B*R)
  rw [h, Matrix.mul_sub, Matrix.sub_mul, ← mul_assoc R (B*T), ← mul_assoc R B, hr,
    Ring.mul_inverse_cancel_right _ _ hu, ← mul_assoc R (D*T), ← mul_assoc R D,
    Ring.inverse_mul_cancel _ hu, one_mul, mul_assoc T B R]

theorem logD_comm (hA : A.PosDef) (T : Matrix n n ℂ) :
    logD A (A*T-T*A) = cfc Real.log A * T - T * cfc Real.log A := by
  let L := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip T -
    ContinuousLinearMap.mul ℝ (Matrix n n ℂ) T
  have hi : IntervalIntegrable (entropyPositiveLogMatrixIntegrand A) volume 0 1 :=
    (continuousOn_const.mul (continuousOn_resolvent hA)).intervalIntegrable_of_Icc zero_le_one
  rw [logD_apply hA, entropyPositiveLog_cfc_eq_integral hA]
  refine Eq.trans ?_ (L.intervalIntegral_comp_comm hi)
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  exact logD_integrand_comm (entropyPositiveLog_denom_isUnit hA hu) T

private theorem resolvent_primitive {u : ℝ} (hu : IsUnit (entropyPositiveLogDenom A u)) :
    HasDerivAt (fun s : ℝ => (s-1) • Ring.inverse (entropyPositiveLogDenom A s))
      (Ring.inverse (entropyPositiveLogDenom A u) * A *
        Ring.inverse (entropyPositiveLogDenom A u)) u := by
  let D := entropyPositiveLogDenom A u
  let R := Ring.inverse D
  have hd : HasDerivAt (entropyPositiveLogDenom A) (A-1) u := by
    have hh := ((hasDerivAt_id' u).smul_const (A-1)).const_add 1
    rw [one_smul] at hh
    exact hh
  have hr : HasDerivAt (fun s => Ring.inverse (entropyPositiveLogDenom A s))
      (-(R*(A-1)*R)) u := by
    obtain ⟨d,he⟩ := hu
    have he' : R = (↑d⁻¹ : Matrix n n ℂ) := by unfold R D; rw [← he, Ring.inverse_unit]
    rw [he']
    exact (hasFDerivAt_ringInverse (𝕜:=ℝ) d).comp_hasDerivAt_of_eq u hd he
  have he : (u-1) • (-(R*(A-1)*R)) + (1:ℝ) • R = R*A*R := by
    have ha : D - (u-1) • (A-1) = A := by
      unfold D entropyPositiveLogDenom
      rw [sub_smul, one_smul]
      abel
    calc
      _ = R*(D - (u-1) • (A-1))*R := by
        rw [Matrix.mul_sub R D, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
          Ring.inverse_mul_cancel _ hu, one_mul, one_smul, smul_neg]
        abel
      _ = _ := by rw [ha]
  rw [← he]
  exact ((hasDerivAt_id' u).sub_const 1).smul hr

theorem logD_self (hA : A.PosDef) : logD A A = 1 := by
  have hc := continuousOn_resolvent hA
  rw [logD_apply hA]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => (s-1) • Ring.inverse (entropyPositiveLogDenom A s))
    (fun u hu => resolvent_primitive (entropyPositiveLog_denom_isUnit hA ?_))
    (((hc.mul continuousOn_const).mul hc).intervalIntegrable_of_Icc zero_le_one)).trans ?_
  · simpa only [uIcc_of_le zero_le_one] using hu
  · simp [entropyPositiveLogDenom]

theorem logD_mul (hA : A.PosDef) (h : Commute A T) : logD A (A*T) = T := by
  have hc := continuousOn_resolvent hA
  let L := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip T
  have hi : IntervalIntegrable (fun u => Ring.inverse (entropyPositiveLogDenom A u) * A *
      Ring.inverse (entropyPositiveLogDenom A u)) volume 0 1 :=
    ((hc.mul continuousOn_const).mul hc).intervalIntegrable_of_Icc zero_le_one
  have hh : L (logD A A) = T := by rw [logD_self hA]; exact one_mul T
  rw [logD_apply hA, ← L.intervalIntegral_comp_comm hi] at hh
  rw [logD_apply hA]
  refine Eq.trans ?_ hh
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have hr := resolvent_comm (entropyPositiveLog_denom_isUnit hA hu)
    ((Commute.one_left T).add_left ((h.sub_left (Commute.one_left T)).smul_left u))
  show _ = Ring.inverse (entropyPositiveLogDenom A u) * A *
    Ring.inverse (entropyPositiveLogDenom A u) * T
  simp only [mul_assoc, hr]

end TFIMCKG.CDL
