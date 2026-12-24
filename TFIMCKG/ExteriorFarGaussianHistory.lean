module
public import TFIMCKG.ExteriorFarInverseHistory
public import TFIMCKG.GaussianLocalParent
import all TFIMCKG.GaussianCutFilter

/-! Push the inverse history commutator through the exact Gaussian
Fourier filter, including the right endpoint's frequency shift. The
central error has a Gaussian zeroth-moment coefficient and the time
growth is paid by a true Gaussian exponential moment. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Matrix Matrix.Norms.Operator
variable {n V : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The multiplier D can already include a commutator with the central
test, followed by a physical left or right regular representation. -/
theorem exterior_far_gaussian_history_transfer
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S : Matrix n n ℂ)
    (D : Matrix n n ℂ→L[ℂ]V) (d e ν : ℝ)
    (hd : 0≤d) (he : 0≤e) (hν : 0≤ν)
    (hHistory : ∀t,‖D (heisenbergTime Q S t)‖≤d+e*Real.exp (ν*|t|))
    (v z : ℝ) :
    ‖D (heisenbergTime Q (gaussianJump Q S z) v)‖≤
      ‖(gaussianNormalization:ℂ)‖ *
        (d*(∫ t : ℝ,Real.exp (-t^2))+
          e*Real.exp (ν*|v|)*(∫ t : ℝ,Real.exp (-t^2)*Real.exp (ν*|t|))) := by
  let f (t : ℝ) := cutFilterKernel z t • heisenbergTime Q S (v+t)
  let c := ‖(gaussianNormalization:ℂ)‖
  let B (t : ℝ) := Real.exp (-t^2)
  let A (t : ℝ) := Real.exp (-t^2)*Real.exp (ν*|t|)
  let b (t : ℝ) := c*(d*B t+(e*Real.exp (ν*|v|))*A t)
  have hB : Integrable B := by simpa only [B,neg_mul,one_mul] using
    (integrable_exp_neg_mul_sq (b:=(1:ℝ)) (by norm_num))
  have hA : Integrable A := integrable_cutGaussianMoment ν
  have hb : Integrable b :=
    (((hB.const_mul d).add (hA.const_mul (e*Real.exp (ν*|v|)))).const_mul c)
  rw [shifted_gaussianJump_time hQ]
  change ‖D (∫ t : ℝ,f t)‖≤_
  have hlin : (∫ t : ℝ,D (f t))=D (∫ t : ℝ,f t) :=
    (D.restrictScalars ℝ).integral_comp_comm (φ:=f) (integrable_cutFilteredTime hQ S z v)
  rw [←hlin]
  have hh : ‖∫ t : ℝ,D (f t)‖≤∫ t : ℝ,b t := by
    apply norm_integral_le_of_norm_le hb
    apply ae_of_all
    intro t
    have hp : Real.exp (ν*|v+t|)≤Real.exp (ν*|v|)*Real.exp (ν*|t|) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le v t) hν
    have hn := (hHistory (v+t)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp he))
    change ‖D (cutFilterKernel z t • heisenbergTime Q S (v+t))‖≤b t
    rw [map_smul,norm_smul,norm_cutFilterKernel]
    change (c*B t)*‖D (heisenbergTime Q S (v+t))‖≤_
    apply (mul_le_mul_of_nonneg_left hn (by unfold c B; positivity)).trans_eq
    unfold b A B
    ring
  apply hh.trans_eq
  unfold b
  rw [integral_const_mul,integral_add (hB.const_mul d) (hA.const_mul _),
    integral_const_mul,integral_const_mul]

/-- The right endpoint has the same normalized Gaussian time clock,
multiplied by exactly exp(z/2+1/4). Dropping or squaring this factor
prematurely changes the actual generator energy. -/
theorem exterior_far_gaussian_right_history_transfer
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S : Matrix n n ℂ)
    (D : Matrix n n ℂ→L[ℂ]V) (d e ν : ℝ)
    (hd : 0≤d) (he : 0≤e) (hν : 0≤ν)
    (hHistory : ∀t,‖D (heisenbergTime Q S t)‖≤d+e*Real.exp (ν*|t|))
    (v z : ℝ) :
    ‖D (heisenbergTime Q (gaussianRightEndpoint Q S z) v)‖≤
      Real.exp (z/2+1/4) * (‖(gaussianNormalization:ℂ)‖ *
        (d*(∫ t : ℝ,Real.exp (-t^2))+
          e*Real.exp (ν*|v|)*(∫ t : ℝ,Real.exp (-t^2)*Real.exp (ν*|t|)))) := by
  rw [gaussianRightEndpoint_eq_shift hQ]
  have hScale (c : ℝ) (X : Matrix n n ℂ) :
      heisenbergTime Q (c • X) v=c • heisenbergTime Q X v := by
    unfold heisenbergTime
    rw [mul_smul_comm,smul_mul_assoc]
  have hMap (c : ℝ) (X : Matrix n n ℂ) : D (c • X)=c • D X :=
    (D.restrictScalars ℝ).map_smul c X
  rw [hScale,hMap,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left
    (exterior_far_gaussian_history_transfer hQ S D d e ν hd he hν hHistory v (z+1)) (Real.exp_pos _).le

end TFIMCKG
