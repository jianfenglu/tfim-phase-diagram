module
public import TFIMCKG.GaussianCutFilter

/-! Exponential frequency tail from imaginary-time control, obtained from
the exact finite spectral Gaussian identity rather than a frequency
contour shift. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exterior_gaussianModularAt_bohr {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (a : ℝ) :
    gaussianModularAt Q S a=bohrMultiplier hQ (fun ω=>(Real.exp (a*ω):ℂ)) S := by
  conv_lhs => rw [←bohrMultiplier_one hQ S]
  simp only [gaussianModularAt,exp_mul_bohrMultiplier_mul_exp hQ,mul_one]

theorem exterior_gaussianJump_shift {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (a z : ℝ) :
    gaussianJump Q (gaussianModularAt Q S a) z =
      Real.exp (a*z+a^2) • gaussianJump Q S (z+2*a) := by
  rw [gaussianJump_eq_bohrMultiplier hQ,gaussianJump_eq_bohrMultiplier hQ,
    exterior_gaussianModularAt_bohr hQ,bohrMultiplier_comp,real_smul_bohrMultiplier]
  congr 1
  funext ω
  have h : Real.exp (-((ω-z)^2)/4)*Real.exp (a*ω) =
      Real.exp (a*z+a^2)*Real.exp (-((ω-(z+2*a))^2)/4) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = (gaussianNormalization : ℂ) * (Real.sqrt Real.pi:ℂ) *
        ((Real.exp (-((ω-z)^2)/4)*Real.exp (a*ω):ℝ):ℂ) := by push_cast;ring
    _ = _ := by rw [h];push_cast;ring

theorem exterior_gaussianJump_norm_spectral {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (z : ℝ) :
    ‖gaussianJump Q S z‖≤(‖(gaussianNormalization:ℂ)‖*‖S‖)*(∫ t : ℝ,Real.exp (-t^2)) := by
  obtain ⟨_,_,h,_,_⟩ := gaussianFiltered_cut_bounds hQ hQ S
    (D:=0) (x:=0) (ν:=0) le_rfl le_rfl (fun u=>by simp)
  simpa using h 0 z

theorem exterior_gaussianJump_tail_of_local_imaginary {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (a : ℝ) (ha : 0≤a) {B : ℝ}
    (hp : ‖gaussianModularAt Q S a‖≤B)
    (hm : ‖gaussianModularAt Q S (-a)‖≤B) (z : ℝ) :
    ‖gaussianJump Q S z‖≤Real.exp (-a*|z|+a^2)*
      ((‖(gaussianNormalization:ℂ)‖*B)*(∫ t : ℝ,Real.exp (-t^2))) := by
  let b := if 0≤z then a else -a
  have hN : ‖gaussianModularAt Q S b‖≤B := by
    by_cases h : 0≤z <;> simp [b,h,hp,hm]
  have hZ : b*z=a*|z| := by
    by_cases h : 0≤z
    · simp [b,h,abs_of_nonneg h]
    · simp [b,h,abs_of_nonpos (le_of_not_ge h)]
  have hB : b^2=a^2 := by
    by_cases h : 0≤z <;> simp [b,h]
  have he : gaussianJump Q S z=Real.exp (-b*z+b^2) •
      gaussianJump Q (gaussianModularAt Q S b) (z-2*b) := by
    rw [exterior_gaussianJump_shift hQ,show z-2*b+2*b=z by ring,smul_smul,←Real.exp_add,
      show -b*z+b^2+(b*(z-2*b)+b^2)=0 by ring,Real.exp_zero,one_smul]
  rw [he,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),neg_mul,hZ,hB]
  rw [neg_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact (exterior_gaussianJump_norm_spectral hQ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (norm_nonneg _))
      (integral_nonneg fun _ => Real.exp_nonneg _))

end TFIMCKG
