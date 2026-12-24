module
public import TFIMCKG.GaussianOperatorGain
public import TFIMCKG.RealTimeCut
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A dimension-free, real-time representation for the tanh multiplier on
an arbitrary observable. The singular kernel need not be estimated: differentiate
tanh along the frequency scale and use two regular sech factors. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Interval
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem t_hasDeriv (a s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.tanh (a*x)) (a/(Real.cosh (a*s))^2) s := by
  have h := ((Real.hasDerivAt_sinh (a*s)).div (Real.hasDerivAt_cosh (a*s)) (Real.cosh_pos _).ne').comp s
    ((hasDerivAt_id s).const_mul a)
  have hh : HasDerivAt (fun x : ℝ => Real.tanh (a*x)) ((Real.cosh (a*s)^2)⁻¹*a) s := by
    simpa only [Real.tanh_eq_sinh_div_cosh, Function.comp_def,id_eq,mul_one,Pi.div_apply,
      ← sq,Real.cosh_sq_sub_sinh_sq,one_div,div_mul_eq_mul_div,one_mul] using h
  convert hh using 1; ring


private theorem t_scalar (ω : ℝ) :
    (∫ s : ℝ in (0:ℝ)..1, (ω/4) / (Real.cosh ((ω/4)*s))^2) = Real.tanh (ω/4) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => Real.tanh ((ω/4)*s)) (a := (0:ℝ)) (b := 1)
    (fun s _ => t_hasDeriv _ s) (by
      exact (continuous_const.div ((Real.continuous_cosh.comp (by fun_prop)).pow 2)
        (fun s => pow_ne_zero _ (Real.cosh_pos _).ne')).intervalIntegrable _ _)
  simpa using h

/-- The commutator with Q is the unweighted Bohr-frequency multiplier. -/
theorem bohrMultiplier_frequency_eq_comm {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (O : Matrix n n ℂ) :
    bohrMultiplier hQ (fun ω => (ω:ℂ)) O = Q*O-O*Q := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ))
  let X := Uᴴ*O*U
  have hdiag : Q=U*D*Uᴴ := hQ.spectral_theorem
  have hU : U*Uᴴ=1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have he : (Matrix.of fun i j => (((hQ.eigenvalues i-hQ.eigenvalues j:ℝ):ℂ))*X i j) =
      D*X-X*D := by
    ext i j; simp [D,Matrix.diagonal_mul,Matrix.mul_diagonal,sub_mul,mul_comm]
  change U*(Matrix.of fun i j => _ * X i j)*Uᴴ = _
  rw [he]
  conv_rhs => rw [hdiag]
  have h1 : U*(D*X)*Uᴴ = (U*D*Uᴴ)*O := by
    dsimp only [X]
    calc
      _ = (U*D*Uᴴ)*O*(U*Uᴴ) := by simp only [mul_assoc]
      _ = _ := by rw [hU,mul_one]
  have h2 : U*(X*D)*Uᴴ = O*(U*D*Uᴴ) := by
    dsimp only [X]
    calc
      _ = (U*Uᴴ)*O*(U*D*Uᴴ) := by simp only [mul_assoc]
      _ = _ := by rw [hU,one_mul]
  rw [Matrix.mul_sub,Matrix.sub_mul,h1,h2]

/-- Normalized sech averaging at scale s; integrals use the physical spectral
matrix norm and ordinary real-time Hamiltonian dynamics. -/
def modularSechScreen (Q A : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  2 • (∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q A (s*v))

private theorem msPhase (ω : ℝ) : Integrable (fun v : ℝ =>
    (gaussianParentTimeWeight v:ℂ)*Complex.exp (Complex.I*(ω:ℂ)*(v:ℂ))) := by
  let p (v : ℝ) := Complex.exp (Complex.I*(ω:ℂ)*(v:ℂ))
  have hp : Continuous p := by dsimp only [p]; fun_prop
  apply integrable_gaussianParentTimeWeight.smul_bdd 1 hp.aestronglyMeasurable
  apply ae_of_all
  intro v
  simp only [p, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, Real.exp_zero, le_refl]

/-- The regular positive average acts by the scalar sech multiplier. -/
theorem modularSechScreen_eq_bohr {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ)
    (s : ℝ) :
    modularSechScreen Q A s = bohrMultiplier hQ (fun ω => ((Real.cosh (s*ω/4):ℂ))⁻¹) A := by
  let ω (i j : n) := hQ.eigenvalues i - hQ.eigenvalues j
  let e (i j : n) := bohrEntry hQ A i j
  let f (i j : n) (v : ℝ) := (gaussianParentTimeWeight v : ℂ) *
      Complex.exp (Complex.I * ((s*ω i j :ℝ):ℂ) * (v:ℂ))
  have heq (v : ℝ) : gaussianParentTimeWeight v • heisenbergTime Q A (s*v) =
      ∑ i, ∑ j, f i j v • e i j := by
    rw [heisenbergTime_eq_bohrMultiplier hQ,bohrMultiplier_eq_sum]
    simp only [Finset.smul_sum,← Complex.coe_smul,smul_smul,f,ω,e,Complex.ofReal_mul]
    congr 1; funext i; congr 1; funext j; congr 3; ring
  have hi (i j : n) : Integrable (fun v => f i j v • e i j) := (msPhase _).smul_const _
  unfold modularSechScreen
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),bohrMultiplier_eq_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_smul_const]
  change 2 • ((gaussianParentBohrTimeMultiplier (s*ω i j)) • e i j) = _
  rw [gaussianParentBohrTimeMultiplier_eq, two_smul,← add_smul]
  congr 1
  change _ = ((Real.cosh (s*ω i j/4) :ℂ))⁻¹
  field_simp [show (Real.cosh (s*ω i j/4):ℂ) ≠ 0 by exact_mod_cast (Real.cosh_pos _).ne']; ring

private theorem msWeightHalf : (∫ v : ℝ, gaussianParentTimeWeight v) = 1/2 := by
  have h := gaussianParentBohrTimeMultiplier_eq 0
  have hh : (∫ v : ℝ, (gaussianParentTimeWeight v:ℂ)) = (2:ℂ)⁻¹ := by
    simpa [gaussianParentBohrTimeMultiplier] using h
  rw [integral_complex_ofReal] at hh
  simpa using congrArg Complex.re hh

/-- Normalized sech screening contracts the physical spectral norm,
independently of dimension, scale, and the Hamiltonian norm. -/
theorem modularSechScreen_contract {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (s : ℝ) : ‖modularSechScreen Q A s‖ ≤ ‖A‖ := by
  let f (v : ℝ) := gaussianParentTimeWeight v • heisenbergTime Q A (s*v)
  have he (v : ℝ) : ‖f v‖ = gaussianParentTimeWeight v * ‖A‖ := by
    rw [show ‖f v‖ = _ from norm_smul _ _,Real.norm_eq_abs,abs_of_pos (gaussianParentTimeWeight_pos _),
      norm_heisenbergTime_spectral Q A hQ]
  have hi := norm_integral_le_integral_norm f (μ := volume)
  simp_rw [he] at hi
  rw [integral_mul_const,msWeightHalf] at hi
  unfold modularSechScreen
  rw [two_smul]
  exact (norm_add_le _ _).trans ((add_le_add hi hi).trans_eq (by ring))

/-- The whole tanh multiplier, not just a first-order estimate: average two
normalized real-time screens applied to the *undressed* commutator, over
all frequency scales between zero and one. -/
theorem modularTanh_realTime_commutator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (O : Matrix n n ℂ) :
    bohrMultiplier hQ (fun ω => (Real.tanh (ω/4):ℂ)) O =
      (1/4 : ℂ) • ∫ s : ℝ in (0:ℝ)..1, modularSechScreen Q (modularSechScreen Q (Q*O-O*Q) s) s := by
  let f (ω s : ℝ) : ℂ := ((ω:ℂ) / (Real.cosh ((ω/4)*s):ℂ)^2)
  let ω (i j : n) := hQ.eigenvalues i - hQ.eigenvalues j
  let e (i j : n) := bohrEntry hQ O i j
  have hf (w : ℝ) : Continuous (f w) := by
    exact continuous_const.div (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (by fun_prop)) |>.pow 2)
      (fun s => pow_ne_zero _ (by exact_mod_cast (Real.cosh_pos ((w/4)*s)).ne'))
  have hcoef (w : ℝ) : (1/4:ℂ)*(∫ s : ℝ in (0:ℝ)..1, f w s) = (Real.tanh (w/4):ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    have hh (s : ℝ) : (1/4:ℂ)*f w s = (((w/4)/(Real.cosh ((w/4)*s))^2 : ℝ):ℂ) := by
      dsimp only [f]; push_cast; ring
    simp_rw [hh]
    rw [intervalIntegral.integral_ofReal,t_scalar]
  have heq (s : ℝ) : modularSechScreen Q (modularSechScreen Q (Q*O-O*Q) s) s =
      ∑ i, ∑ j, f (ω i j) s • e i j := by
    rw [modularSechScreen_eq_bohr hQ,modularSechScreen_eq_bohr hQ,
      ← bohrMultiplier_frequency_eq_comm hQ O,bohrMultiplier_comp,bohrMultiplier_comp,bohrMultiplier_eq_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    congr 1
    dsimp only [f,ω]
    rw [show s*(hQ.eigenvalues i-hQ.eigenvalues j)/4 = ((hQ.eigenvalues i-hQ.eigenvalues j)/4)*s by ring]
    ring
  simp_rw [heq]
  rw [bohrMultiplier_eq_sum, intervalIntegral.integral_finsetSum]
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [intervalIntegral.integral_smul_const,smul_smul,hcoef]
    · intro j _; exact ((hf _).smul continuous_const).intervalIntegrable _ _
  · intro i _; exact (continuous_finsetSum _ (fun j _ => (hf _).smul continuous_const)).intervalIntegrable _ _

/-- Uniform dimension-free control of the tanh term by the first commutator.
No spectral gap, mixing assumption, or Gibbs condition number is involved. -/
theorem modularTanh_norm_le_commutator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (O : Matrix n n ℂ) :
    ‖bohrMultiplier hQ (fun ω => (Real.tanh (ω/4):ℂ)) O‖ ≤ ‖Q*O-O*Q‖/4 := by
  rw [modularTanh_realTime_commutator hQ,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (1:ℝ))
    (fun s _ => (modularSechScreen_contract hQ (modularSechScreen Q (Q*O-O*Q) s) s).trans
      (modularSechScreen_contract hQ _ _))
  norm_num at hh
  linarith

end TFIMCKG
