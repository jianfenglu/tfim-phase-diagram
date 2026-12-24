module

public import TFIMCKG.GaussianOperatorGain

/-! Bochner integrability for the two exact diagonal squares in §4.1. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem integrable_gaussianDiagonalPhase (ω : ℝ) :
    Integrable (fun v : ℝ => (gaussianParentTimeWeight v : ℂ) *
      Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ))) := by
  let p (v : ℝ) := Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ))
  have hp : Continuous p := by dsimp only [p]; fun_prop
  apply integrable_gaussianParentTimeWeight.smul_bdd 1 hp.aestronglyMeasurable
  apply ae_of_all
  intro v
  simp only [p, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, Real.exp_zero, le_refl]

/-- A fixed operator's real-time orbit is integrable against the actual sech
kernel. The finite Bohr expansion only adds phases of modulus one. -/
theorem integrable_gaussianParentTimeWeight_heisenbergTime
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (T : Matrix n n ℂ) :
    gaussianBochnerIntegrable (fun v : ℝ => gaussianParentTimeWeight v • heisenbergTime Q T v) := by
  unfold gaussianBochnerIntegrable
  simp_rw [heisenbergTime_eq_bohrMultiplier hQ, bohrMultiplier_eq_sum,
    Finset.smul_sum, ← Complex.coe_smul, smul_smul]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (integrable_gaussianDiagonalPhase (hQ.eigenvalues i - hQ.eigenvalues j)).smul_const _))

/-- Both diagonal operator squares are frequency integrable at each time,
and their frequency integrals are real-time integrable with the sech kernel.
No matrix factor from the input observable is included. -/
theorem gaussianParent_diagonal_integrable
    {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian) (hS : S.IsHermitian) :
    let L (v z : ℝ) := heisenbergTime Q (gaussianJump Q S z) v
    let R (v z : ℝ) := heisenbergTime Q (gaussianRightEndpoint Q S z) v
    let F (v z : ℝ) := gaussianWeight z • ((L v z)ᴴ * L v z)
    let G (v z : ℝ) := gaussianWeight z • (R v z * (R v z)ᴴ)
    (∀ v : ℝ, gaussianBochnerIntegrable (F v)) ∧
    (∀ v : ℝ, gaussianBochnerIntegrable (G v)) ∧
    gaussianBochnerIntegrable (fun v : ℝ => gaussianParentTimeWeight v • ∫ z : ℝ, F v z) ∧
    gaussianBochnerIntegrable (fun v : ℝ => gaussianParentTimeWeight v • ∫ z : ℝ, G v z) := by
  intro L R F G
  let H (M : Matrix n n ℂ) (v : ℝ) := heisenbergTime Q
    (NormedSpace.exp ((1/2 : ℂ) • Q) * M * NormedSpace.exp ((-1/2 : ℂ) • Q)) v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    exact integrable_weighted_gaussianJump hQ S
      (fun M => (heisenbergTime Q M v)ᴴ * heisenbergTime Q M v)
      (by unfold heisenbergTime; fun_prop)
  · intro v
    exact integrable_weighted_gaussianJump hQ S
      (fun M => H M v * (H M v)ᴴ) (by unfold H heisenbergTime; fun_prop)
  · simp only [F, L]
    simp_rw [integral_gaussian_left_loss_at_time hQ]
    exact integrable_gaussianParentTimeWeight_heisenbergTime hQ _
  · simp only [G, R]
    simp_rw [integral_gaussian_right_loss_at_time hQ S hS]
    exact integrable_gaussianParentTimeWeight_heisenbergTime hQ _

end TFIMCKG
