module

public import TFIMCKG.GaussianLocalParent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact scalar Bohr coefficients for the Gaussian parent of §4.1.
These are inputs to term-by-term comparison with the doubled generator. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Operator

/-- The real coefficient of one Bohr component in the unweighted jump. -/
def gaussianBohrCoefficient (ω z : ℝ) : ℝ :=
  gaussianNormalization * Real.sqrt Real.pi * Real.exp (-((ω - z)^2) / 4)

/-- Scalar frequency convolution that occurs on expanding a quadratic jump term. -/
def gaussianBohrPairWeight (ω ν : ℝ) : ℝ :=
  ∫ z : ℝ, gaussianWeight z * gaussianBohrCoefficient ω z * gaussianBohrCoefficient ν z

/-- Exact frequency integral of two jump coefficients and the prescribed
weight. In particular the degeneracy ω = ν is included. -/
theorem gaussianBohrPairWeight_eq (ω ν : ℝ) :
    gaussianBohrPairWeight ω ν =
      (gaussianNormalization * Real.sqrt Real.pi)^2 * Real.sqrt Real.pi *
        Real.exp (-((ω - ν)^2) / 8 - ((ω + ν + 2)^2) / 16) := by
  let m : ℝ := (ω + ν - 2) / 4
  let C : ℝ := (gaussianNormalization * Real.sqrt Real.pi)^2 *
    Real.exp (-((ω - ν)^2) / 8 - ((ω + ν + 2)^2) / 16)
  have hi (z : ℝ) : gaussianWeight z * gaussianBohrCoefficient ω z *
      gaussianBohrCoefficient ν z = C * Real.exp (-((z - m)^2)) := by
    unfold gaussianWeight gaussianBohrCoefficient
    dsimp only [C]
    rw [show Real.exp (-((z + 1)^2) / 2) * (gaussianNormalization * Real.sqrt Real.pi *
        Real.exp (-((ω - z)^2) / 4)) * (gaussianNormalization * Real.sqrt Real.pi *
          Real.exp (-((ν - z)^2) / 4)) =
        (gaussianNormalization * Real.sqrt Real.pi)^2 *
          (Real.exp (-((z + 1)^2) / 2) * Real.exp (-((ω - z)^2) / 4) *
            Real.exp (-((ν - z)^2) / 4)) by ring,
        ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [m]
    ring
  simp_rw [gaussianBohrPairWeight, hi, integral_const_mul]
  have hs : (∫ z : ℝ, Real.exp (-((z - m)^2))) = Real.sqrt Real.pi := by
    have h := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun z : ℝ => Real.exp (-z^2)) (-m)
    have hg : (∫ z : ℝ, Real.exp (-z^2)) = Real.sqrt Real.pi := by
      simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
    simpa only [sub_eq_add_neg, hg] using h
  rw [hs]
  dsimp only [C]
  ring

/-- Frequency reflection is the exact Gibbs modular factor of the pair weight. -/
theorem gaussianBohrPairWeight_reflect (ω ν : ℝ) :
    gaussianBohrPairWeight (-ω) (-ν) =
      Real.exp ((ω + ν) / 2) * gaussianBohrPairWeight ω ν := by
  rw [gaussianBohrPairWeight_eq, gaussianBohrPairWeight_eq]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem beta_half_fourier (ω : ℝ) :
    let a : ℂ := 1 / 2 + Complex.I * (ω : ℂ) / (4 * (Real.pi : ℂ))
    Complex.betaIntegral a (1 - a) = (Real.pi : ℂ) / (Real.cosh (ω / 4) : ℂ) := by
  let a : ℂ := 1 / 2 + Complex.I * (ω : ℂ) / (4 * (Real.pi : ℂ))
  have ha : a.re = 1 / 2 := by
    unfold a
    simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
  have ha' : 0 < (1 - a).re := by simp [ha]; norm_num
  change Complex.betaIntegral a (1 - a) = _
  rw [Complex.betaIntegral_eq_Gamma_mul_div a _ (by rw [ha]; norm_num) ha',
      show a + (1 - a) = (1 : ℂ) by ring, Complex.Gamma_one, div_one,
      Complex.Gamma_mul_Gamma_one_sub]
  congr 1
  have hp : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hid : (Real.pi : ℂ) * a = (Real.pi : ℂ) / 2 + ((ω / 4 : ℝ) : ℂ) * Complex.I := by
    unfold a
    push_cast
    field_simp
  rw [hid, add_comm, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]

/-- The frequency multiplier of the manuscript's real-time kernel, with
the positive-exponent Fourier convention used in the Bohr expansion. -/
def gaussianParentBohrTimeMultiplier (ω : ℝ) : ℂ :=
  ∫ v : ℝ, (gaussianParentTimeWeight v : ℂ) *
    Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ))

private def parentLogitTime (x : ℝ) : ℝ :=
  (Real.log x - Real.log (1 - x)) / (4 * Real.pi)

private theorem parentLogitTime_image :
    parentLogitTime '' Set.Ioo (0 : ℝ) 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  let a := Real.exp (4 * Real.pi * v)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < 1 + a := by positivity
  have hc : 1 - a / (1 + a) = 1 / (1 + a) := by
    field_simp
    ring
  refine ⟨a / (1 + a), ⟨by positivity, (div_lt_one hb).mpr (by linarith)⟩, ?_⟩
  unfold parentLogitTime
  rw [hc, Real.log_div ha.ne' hb.ne', Real.log_div one_ne_zero hb.ne',
    Real.log_one, zero_sub, sub_neg_eq_add, sub_add_cancel]
  dsimp only [a]
  rw [Real.log_exp, mul_div_cancel_left₀ _ (show 4 * Real.pi ≠ 0 by positivity)]

private theorem parentLogitTime_deriv {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt parentLogitTime (1 / (4 * Real.pi * x * (1 - x))) x := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hf : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    exact (hasDerivAt_id x).const_sub 1
  have hg := ((Real.hasDerivAt_log hx0.ne').sub ((Real.hasDerivAt_log hx1.ne').comp x hf)).div_const
      (4 * Real.pi)
  change HasDerivAt parentLogitTime ((x⁻¹ - (1-x)⁻¹ * -1) / (4 * Real.pi)) x at hg
  convert hg using 1
  field_simp [hx0.ne', hx1.ne', Real.pi_ne_zero]
  ring

private theorem parentLogitTime_injOn : Set.InjOn parentLogitTime (Set.Ioo (0 : ℝ) 1) := by
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun x hx => (parentLogitTime_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(parentLogitTime_deriv hx').deriv]
    have h1 : 0 < x := hx'.1
    have h2 : 0 < 1 - x := sub_pos.mpr hx'.2
    positivity

private theorem cosh_parentLogitTime {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.cosh (2 * Real.pi * parentLogitTime x) =
      Real.exp (-(Real.log x + Real.log (1-x)) / 2) / 2 := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hd : 2 * Real.pi * parentLogitTime x = (Real.log x - Real.log (1-x)) / 2 := by
    unfold parentLogitTime
    field_simp [Real.pi_ne_zero]
    ring
  let A := Real.log x
  let B := Real.log (1-x)
  have he₁ : Real.exp ((A-B)/2) = x * Real.exp (-(A+B)/2) := by
    calc
      _ = Real.exp (A + (-(A+B)/2)) := by congr 1; ring
      _ = _ := by rw [Real.exp_add]; dsimp only [A]; rw [Real.exp_log hx0]
  have he₂ : Real.exp (-((A-B)/2)) = (1-x) * Real.exp (-(A+B)/2) := by
    calc
      _ = Real.exp (B + (-(A+B)/2)) := by congr 1; ring
      _ = _ := by rw [Real.exp_add]; dsimp only [B]; rw [Real.exp_log hx1]
  rw [hd, Real.cosh_eq]
  change (Real.exp ((A-B)/2) + Real.exp (-((A-B)/2))) / 2 = _
  rw [he₁, he₂]
  change (x * _ + (1-x) * _) / 2 = Real.exp (-(A+B)/2) / 2
  ring

private theorem gaussianParentBohrTimeMultiplier_eq_beta (ω : ℝ) :
    let a : ℂ := 1 / 2 + Complex.I * (ω : ℂ) / (4 * (Real.pi : ℂ))
    gaussianParentBohrTimeMultiplier ω = (2 * (Real.pi : ℂ))⁻¹ * Complex.betaIntegral a (1-a) := by
  let a : ℂ := 1 / 2 + Complex.I * (ω : ℂ) / (4 * (Real.pi : ℂ))
  change gaussianParentBohrTimeMultiplier ω = (2 * (Real.pi : ℂ))⁻¹ *
    Complex.betaIntegral a (1-a)
  let F (v : ℝ) : ℂ := (gaussianParentTimeWeight v : ℂ) *
    Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ))
  have h := integral_image_eq_integral_abs_deriv_smul (f := parentLogitTime)
    (f' := fun x => 1 / (4 * Real.pi * x * (1 - x))) measurableSet_Ioo
    (fun x hx => (parentLogitTime_deriv hx).hasDerivWithinAt) parentLogitTime_injOn F
  rw [parentLogitTime_image, Measure.restrict_univ] at h
  unfold gaussianParentBohrTimeMultiplier Complex.betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_const_mul,
    integral_Ioc_eq_integral_Ioo]
  change (∫ v : ℝ, F v) = _
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1-x := sub_pos.mpr hx.2
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hyC : 1 - (x : ℂ) ≠ 0 := by exact_mod_cast hx1.ne'
  have hd : 0 < 1 / (4 * Real.pi * x * (1-x)) := by positivity
  dsimp only
  rw [abs_of_pos hd]
  let A := Real.log x
  let B := Real.log (1-x)
  let P := Real.exp (-(A+B) / 2)
  have hP : 0 < P := Real.exp_pos _
  have hP2 : x * (1-x) * P^2 = 1 := by
    have hx' : x = Real.exp A := (Real.exp_log hx0).symm
    have hy' : 1-x = Real.exp B := (Real.exp_log hx1).symm
    conv_lhs => rw [hy', hx']
    dsimp only [P]
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    rw [show A + B + (-(A+B) / 2 + -(A+B) / 2) = 0 by ring, Real.exp_zero]
  unfold F gaussianParentTimeWeight
  rw [cosh_parentLogitTime hx, Complex.real_smul]
  have hnorm : ((1 / (4 * Real.pi * x * (1-x))) * (P / 2)⁻¹ : ℝ) =
      (2 * Real.pi)⁻¹ * P := by
    field_simp [Real.pi_ne_zero, hx0.ne', hx1.ne', hP.ne']
    nlinarith only [hP2]
  change (((1 / (4 * Real.pi * x * (1-x))) : ℝ) : ℂ) *
    ((((P / 2)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (ω : ℂ) * (parentLogitTime x : ℂ))) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, hnorm]
  push_cast
  rw [Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hyC, ← Complex.exp_add]
  rw [← Complex.ofReal_log hx0.le,
    show 1 - (x : ℂ) = ((1-x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log hx1.le]
  change ((2 * (Real.pi : ℂ))⁻¹ * (P : ℂ)) *
    Complex.exp (Complex.I * (ω : ℂ) * (((A-B)/(4*Real.pi) : ℝ) : ℂ)) =
    (2 * (Real.pi : ℂ))⁻¹ * Complex.exp ((A : ℂ) * (a-1) + (B : ℂ) * ((1-a)-1))
  dsimp only [P]
  rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  unfold a
  push_cast
  ring

/-- Exact transform of the time weight from §4.1. In particular its mass is
one half, the factor needed when the two Hilbert--Schmidt cross terms are combined. -/
theorem gaussianParentBohrTimeMultiplier_eq (ω : ℝ) :
    gaussianParentBohrTimeMultiplier ω = (2 * (Real.cosh (ω / 4) : ℂ))⁻¹ := by
  rw [gaussianParentBohrTimeMultiplier_eq_beta, beta_half_fourier]
  have hp : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : ((Real.cosh (ω / 4) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  field_simp

/-- The two squared-gradient cross terms have exactly the KMS gain coefficient.
The second summand before combining is the contribution after frequency
reflection and modular conjugation of the right endpoint. -/
theorem gaussianParent_gain_coefficient (ω ν : ℝ) :
    gaussianParentBohrTimeMultiplier (ν - ω) *
      ((Real.exp (ν/2) : ℂ) * (gaussianBohrPairWeight ω ν : ℂ) +
        (Real.exp (-ν/2) : ℂ) * (gaussianBohrPairWeight (-ω) (-ν) : ℂ)) =
      (Real.exp ((ω+ν)/4) : ℂ) * (gaussianBohrPairWeight ω ν : ℂ) := by
  rw [gaussianParentBohrTimeMultiplier_eq, gaussianBohrPairWeight_reflect]
  have hs : Real.exp (-ν/2) * Real.exp ((ω+ν)/2) = Real.exp (ω/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : (2 * Real.cosh ((ν-ω)/4)) * Real.exp ((ω+ν)/4) =
      Real.exp (ν/2) + Real.exp (ω/2) := by
    rw [Real.cosh_eq]
    rw [show 2 * ((Real.exp ((ν-ω)/4) + Real.exp (-( (ν-ω)/4))) / 2) *
        Real.exp ((ω+ν)/4) =
      Real.exp ((ν-ω)/4) * Real.exp ((ω+ν)/4) +
        Real.exp (-((ν-ω)/4)) * Real.exp ((ω+ν)/4) by ring]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1 <;> (congr 1; ring)
  have hnonzero : (2 * Real.cosh ((ν-ω)/4)) ≠ 0 := by positivity
  have hr :
      (2 * Real.cosh ((ν-ω)/4))⁻¹ *
        (Real.exp (ν/2) * gaussianBohrPairWeight ω ν +
          Real.exp (-ν/2) * (Real.exp ((ω+ν)/2) * gaussianBohrPairWeight ω ν)) =
        Real.exp ((ω+ν)/4) * gaussianBohrPairWeight ω ν := by
    rw [← mul_assoc (Real.exp (-ν/2)), hs, ← add_mul, ← hc]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]
  exact_mod_cast hr

/-- Coherent and anticommutator terms combine into the same symmetric time
multiplier on the KMS left and right loss factors. -/
theorem gaussianParent_loss_coefficients (ω : ℝ) :
    (Real.exp (-ω/4) : ℂ) * (1 + (Real.tanh (ω/4) : ℂ)) / 2 =
        gaussianParentBohrTimeMultiplier ω ∧
      (Real.exp (ω/4) : ℂ) * (1 - (Real.tanh (ω/4) : ℂ)) / 2 =
        gaussianParentBohrTimeMultiplier ω := by
  rw [gaussianParentBohrTimeMultiplier_eq]
  have hn : 0 < Real.exp (ω/4) + Real.exp (-(ω/4)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hunit : Real.exp (-(ω/4)) * Real.exp (ω/4) = 1 := by
    rw [← Real.exp_add]
    rw [show -(ω/4) + ω/4 = 0 by ring, Real.exp_zero]
  have hleft : Real.exp (-ω/4) * (1 + Real.tanh (ω/4)) / 2 =
      (2 * Real.cosh (ω/4))⁻¹ := by
    rw [Real.tanh_eq, Real.cosh_eq]
    field_simp [hn.ne']
    nlinarith only [hunit]
  have hright : Real.exp (ω/4) * (1 - Real.tanh (ω/4)) / 2 =
      (2 * Real.cosh (ω/4))⁻¹ := by
    rw [Real.tanh_eq, Real.cosh_eq]
    field_simp [hn.ne']
    nlinarith only [hunit]
  exact ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The normalized right endpoint is the adjoint of the left endpoint at
the reflected frequency. This is an operator identity for the literal jumps. -/
theorem gaussianWeightedRightEndpoint_eq_reflect_adjoint
    {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian) (hS : S.IsHermitian) (z : ℝ) :
    Real.sqrt (gaussianWeight z) • gaussianRightEndpoint Q S z =
      (gaussianWeightedJump Q S (-z-1))ᴴ := by
  rw [gaussianRightEndpoint_eq_shift hQ, smul_smul, gaussianWeight_sqrt_reflection,
    gaussianWeightedJump, Matrix.conjTranspose_smul, star_trivial, gaussianJump_conjTranspose hQ,
    hS.eq, show -(-z-1) = z+1 by ring]

/-- Before real-time averaging, the two quadratic loss ENDPOINTS have equal
weighted integrals; the equality is not a pointwise equality at the same
frequency. -/
theorem integral_gaussianRightEndpoint_loss_eq_left
    {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian) (hS : S.IsHermitian) :
    (∫ z : ℝ, gaussianWeight z •
      (gaussianRightEndpoint Q S z * (gaussianRightEndpoint Q S z)ᴴ)) =
      ∫ z : ℝ, gaussianWeight z •
        ((gaussianJump Q S z)ᴴ * gaussianJump Q S z) := by
  let F (z : ℝ) := (gaussianWeightedJump Q S z)ᴴ * gaussianWeightedJump Q S z
  have hR (z : ℝ) : gaussianWeight z •
      (gaussianRightEndpoint Q S z * (gaussianRightEndpoint Q S z)ᴴ) = F (-z-1) := by
    have hh := gaussianWeightedRightEndpoint_eq_reflect_adjoint hQ hS z
    have hm := congrArg (fun M : Matrix n n ℂ => M * Mᴴ) hh
    simpa only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← pow_two,
      Real.sq_sqrt (gaussianWeight_pos z).le,
      Matrix.conjTranspose_conjTranspose, F] using hm
  have hL (z : ℝ) : gaussianWeight z • ((gaussianJump Q S z)ᴴ * gaussianJump Q S z) = F z := by
    simp only [F, gaussianWeightedJump, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two,
      Real.sq_sqrt (gaussianWeight_pos z).le]
  simp_rw [hR, hL]
  simpa only [sub_eq_add_neg] using
    (integral_neg_eq_self (fun z : ℝ => F (z + -1)) volume).trans
      (integral_add_right_eq_self F (-1))

private theorem integrable_gaussianParentBohrPhase (ω : ℝ) :
    Integrable (fun v : ℝ => (gaussianParentTimeWeight v : ℂ) *
      Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ))) := by
  let p (v : ℝ) := Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ))
  have hp : Continuous p := by dsimp only [p]; fun_prop
  apply integrable_gaussianParentTimeWeight.smul_bdd 1 hp.aestronglyMeasurable
  apply ae_of_all
  intro v
  simp only [p, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, Real.exp_zero, le_refl]

omit [DecidableEq n] in
private theorem gaussianForm_integral_expansion {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (E : n → n → V)
    (f : n → n → ℝ → ℂ) (hf : ∀ i j, Integrable (f i j)) :
    ∫ t : ℝ, ∑ i, ∑ j, f i j t • E i j =
      ∑ i, ∑ j, (∫ t : ℝ, f i j t) • E i j := by
  have he (i j : n) : Integrable (fun t => f i j t • E i j) :=
    (hf i j).smul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => he i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => he i j)]
  simp_rw [integral_smul_const]

/-- The actual time average of the left loss operator is its finite Bohr
multiplier. Applied to the Gaussian rate operator this supplies the matrix
average for both losses, before the coherent coefficients are matched. -/
theorem integral_gaussianParentTimeWeight_heisenbergTime
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) :
    (∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q A v) =
      bohrMultiplier hQ gaussianParentBohrTimeMultiplier A := by
  let ω (i j : n) := hQ.eigenvalues i - hQ.eigenvalues j
  let e (i j : n) : Matrix n n ℂ := bohrEntry hQ A i j
  let f (i j : n) (v : ℝ) :=
    (gaussianParentTimeWeight v : ℂ) * Complex.exp (Complex.I * (ω i j : ℂ) * (v : ℂ))
  have heq (v : ℝ) : gaussianParentTimeWeight v • heisenbergTime Q A v =
      ∑ i, ∑ j, f i j v • e i j := by
    rw [heisenbergTime_eq_bohrMultiplier hQ, bohrMultiplier_eq_sum]
    simp only [Finset.smul_sum, ← Complex.coe_smul, smul_smul, f, ω, e]
  simp_rw [heq]
  rw [gaussianForm_integral_expansion e f (fun i j => integrable_gaussianParentBohrPhase (ω i j)),
    bohrMultiplier_eq_sum]
  rfl

end TFIMCKG
