module
public import TFIMCKG.CriticalDissipativeMatrixIntegral

/-! One square-integrable common amplitude pays the registered drift,
gain and jump generator. There is no dynamical or locality assumption
in this conversion, and no factor depending on matrix dimension. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator CStarAlgebra

variable {I n : Type*} [MeasurableSpace I] [Fintype n] [DecidableEq n]

private theorem criticalDissipativeMatrixConj_formula (J : Matrix n n ℂ) :
    criticalDissipativeMatrixConj J=ContinuousLinearMap.mulLeftRight ℂ _ (star J) J := by
  ext A : 1
  exact criticalDissipativeMatrixConj_apply J A

private theorem criticalDissipativeMatrixJump_formula (J : Matrix n n ℂ) :
    criticalDissipativeMatrixJump J=(2:ℂ)•criticalDissipativeMatrixConj J-
      ContinuousLinearMap.mul ℂ _ (star J*J)-
      (ContinuousLinearMap.mul ℂ _).flip (star J*J) := by
  ext A : 1
  exact criticalDissipativeMatrixJump_apply J A

theorem criticalDissipativeMatrixConj_continuous :
    Continuous (criticalDissipativeMatrixConj (n:=n)) := by
  have he := funext (criticalDissipativeMatrixConj_formula (n:=n))
  rw [he]
  fun_prop

theorem criticalDissipativeMatrixJump_continuous :
    Continuous (criticalDissipativeMatrixJump (n:=n)) := by
  have he := funext (criticalDissipativeMatrixJump_formula (n:=n))
  rw [he]
  have hC := criticalDissipativeMatrixConj_continuous (n:=n)
  fun_prop

theorem criticalDissipativeMatrixConj_norm_le (J : Matrix n n ℂ) :
    ‖criticalDissipativeMatrixConj J‖≤‖J‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro A
  rw [criticalDissipativeMatrixConj_apply,←Matrix.star_eq_conjTranspose]
  calc
    _ ≤ ‖star J*A‖*‖J‖ := norm_mul_le _ _
    _ ≤ (‖star J‖*‖A‖)*‖J‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by rw [norm_star]; ring

theorem criticalDissipativeMatrixJump_norm_le (J : Matrix n n ℂ) :
    ‖criticalDissipativeMatrixJump J‖≤4*‖J‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (sq_nonneg _))
  intro A
  rw [criticalDissipativeMatrixJump_apply,←Matrix.star_eq_conjTranspose]
  have hg : ‖star J*J‖≤‖J‖^2 := by
    simpa only [norm_star,pow_two] using norm_mul_le (star J) J
  have hA := (criticalDissipativeMatrixConj J).le_opNorm A
  rw [criticalDissipativeMatrixConj_apply,←Matrix.star_eq_conjTranspose] at hA
  have hB := hA.trans (mul_le_mul_of_nonneg_right
    (criticalDissipativeMatrixConj_norm_le J) (norm_nonneg A))
  calc
    _ ≤ (‖(2:ℂ)•(star J*A*J)‖+‖(star J*J)*A‖)+‖A*(star J*J)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))
    _ ≤ (2*(‖J‖^2*‖A‖)+‖J‖^2*‖A‖)+‖A‖*‖J‖^2 := by
      rw [norm_smul,show ‖(2:ℂ)‖=2 by norm_num]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB (by norm_num))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg A))))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg A)))
    _ = _ := by ring

theorem criticalDissipativeMatrix_integrable_of_square
    (μ : Measure I) (J : I→Matrix n n ℂ) (hJ : AEStronglyMeasurable J μ)
    (h₂ : Integrable (fun i=>‖J i‖^2) μ) :
    Integrable (fun i=>criticalDissipativeMatrixJump (J i)) μ ∧
    Integrable (fun i=>criticalDissipativeMatrixConj (J i)) μ ∧
    Integrable (fun i=>(J i)ᴴ*J i) μ := by
  refine ⟨?_,?_,?_⟩
  · exact Integrable.mono' (β:=CriticalMatrixEnd n) (h₂.const_mul 4)
      (criticalDissipativeMatrixJump_continuous.comp_aestronglyMeasurable hJ)
      (ae_of_all _ fun i=>criticalDissipativeMatrixJump_norm_le (J i))
  · exact Integrable.mono' (β:=CriticalMatrixEnd n) h₂
      (criticalDissipativeMatrixConj_continuous.comp_aestronglyMeasurable hJ)
      (ae_of_all _ fun i=>criticalDissipativeMatrixConj_norm_le (J i))
  · have h : Continuous (fun A : Matrix n n ℂ=>star A*A) := by fun_prop
    apply h₂.mono' (h.comp_aestronglyMeasurable hJ)
    exact ae_of_all _ fun i=>by
      have hi := norm_mul_le (star (J i)) (J i)
      rw [norm_star] at hi
      simpa only [Matrix.star_eq_conjTranspose,pow_two] using hi

end TFIMCKG
