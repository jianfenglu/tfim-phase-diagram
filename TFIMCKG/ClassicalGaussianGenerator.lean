module
public import TFIMCKG.ClassicalMonomialJumps
public import TFIMCKG.ClassicalFlipBalance
public import TFIMCKG.GaussianParentGram

/-! The diagonal entries of an exact Gaussian CKG generator close on the
ordinary single-spin generator. No hypothesis of a diagonal input is required. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

private def classicalEntry (i j : n) : Matrix n n ℂ →L[ℂ] ℂ :=
  (show Matrix n n ℂ →ₗ[ℂ] ℂ from
    { toFun := fun A => A i j
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }).toContinuousLinearMap

theorem classical_integral_entry (f : ℝ → Matrix n n ℂ) (hf : gaussianGramIntegrable f) (i j : n) :
    (∫ z, f z) i j = ∫ z, f z i j :=
  ((classicalEntry i j).integral_comp_comm hf).symm

theorem classicalMonomial_heis_dissipator_diag (p : n → n) (hp : Function.Involutive p)
    (v : n → ℂ) (A : Matrix n n ℂ) (i : n) :
    heisenbergJumpDissipator (classicalMonomial p v) A i i =
      (star (v i)*v i) * (A (p i) (p i) - A i i) := by
  unfold heisenbergJumpDissipator
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,classicalMonomial_loss p hp,
    Matrix.diagonal_mul,Matrix.mul_diagonal,classicalMonomial_right,
    classicalMonomial_star p hp,classicalMonomial_left p hp,hp i,smul_eq_mul]
  ring

theorem gaussianCoherent_classicalMonomial_zero {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (e : n → ℝ) (hdiag : Q = Matrix.diagonal (fun a => (e a : ℂ)))
    {ι : Type*} [Fintype ι] (p : ι → n → n) (hp : ∀ i, Function.Involutive (p i))
    (v : ι → n → ℂ) :
    gaussianCoherent hQ (fun k => classicalMonomial (p k) (v k)) = 0 := by
  ext a b
  simp only [gaussianCoherent,Matrix.smul_apply,bohrMultiplier_diagonal_entry hQ e hdiag,
    Matrix.zero_apply,smul_eq_mul]
  by_cases hab : a = b
  · subst b; simp
  have hoff : gaussianRateOperator Q (fun k => classicalMonomial (p k) (v k)) a b = 0 := by
    unfold gaussianRateOperator
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    let S := classicalMonomial (p k) (v k)
    have hi := integrable_weighted_gaussianJump hQ S (fun J => Jᴴ*J) (by fun_prop)
    rw [classical_integral_entry (n:=n) _ hi a b]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    simp only [S,Matrix.smul_apply,gaussianJump_classicalMonomial_real hQ e hdiag,
      classicalMonomial_loss _ (hp k),Matrix.diagonal_apply_ne _ hab,smul_zero,Pi.zero_apply]
  simp [hoff]

theorem classical_gaussian_integral_rate (d : ℝ) (a : ℂ) :
    (∫ z : ℝ, (gaussianWeight z : ℂ) * (classicalGaussAmplitude d z : ℂ)^2 * a) =
      (classicalSingleFlipRate d : ℂ) * a := by
  rw [integral_mul_const]
  congr 1
  change _ = ((∫ z : ℝ, gaussianWeight z * gaussianBohrCoefficient d z * gaussianBohrCoefficient d z : ℝ) : ℂ)
  rw [← integral_complex_ofReal]
  congr 1
  funext z
  simp only [Complex.ofReal_mul, classicalGaussAmplitude, gaussianBohrCoefficient]
  ring

theorem gaussianHeisenberg_classicalMonomial_diagonal {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (e : n → ℝ) (hd : Q = Matrix.diagonal (fun a => (e a : ℂ)))
    {ι : Type*} [Fintype ι] (p : ι → n → n) (hp : ∀ k, Function.Involutive (p k))
    (v : ι → n → ℂ) (hv : ∀ k i, star (v k i)*v k i = 1)
    (A : Matrix n n ℂ) (i : n) :
    gaussianHeisenberg hQ (fun k => classicalMonomial (p k) (v k)) A i i =
      ∑ k, (classicalSingleFlipRate (e (p k i)-e i) : ℂ) * (A (p k i) (p k i)-A i i) := by
  unfold gaussianHeisenberg
  simp only [gaussianCoherent_classicalMonomial_zero hQ e hd p hp v,zero_mul,mul_zero,
    sub_self,smul_zero,zero_add,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hi := integrable_weighted_gaussianJump hQ (classicalMonomial (p k) (v k))
    (fun J => heisenbergJumpDissipator J A) (by unfold heisenbergJumpDissipator; fun_prop)
  rw [classical_integral_entry (n:=n) _ hi i i,←classical_gaussian_integral_rate]
  congr 1
  funext z
  rw [Matrix.smul_apply,gaussianJump_classicalMonomial_real hQ e hd,
    classicalMonomial_heis_dissipator_diag _ (hp k)]
  simp only [star_mul', Complex.star_def,Complex.conj_ofReal,Complex.real_smul]
  have hh := hv k i
  change (starRingEnd ℂ) (v k i) * v k i = 1 at hh
  linear_combination (gaussianWeight z : ℂ) * (classicalGaussAmplitude (e (p k i)-e i) z : ℂ)^2 *
    (A (p k i) (p k i)-A i i) * hh

end TFIMCKG

