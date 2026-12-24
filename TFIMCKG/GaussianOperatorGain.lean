module

public import TFIMCKG.GaussianOperatorIdentity

/-! The mixed terms of the Gaussian CKG parent. The weighted frequency
reflection lets the time comparison be made before the frequency integral. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Gibbs modular conjugation, at an arbitrary real modular exponent. -/
def gaussianModularAt (Q T : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((s : ℂ) • Q) * T * NormedSpace.exp ((↑(-s) : ℂ) • Q)

private theorem gaussianModularAt_eq_bohr {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ) (s : ℝ) :
    gaussianModularAt Q T s =
      bohrMultiplier hQ (fun ω => (Real.exp (s * ω) : ℂ)) T := by
  conv_lhs => rw [← bohrMultiplier_one hQ T]
  simp only [gaussianModularAt, exp_mul_bohrMultiplier_mul_exp hQ, mul_one]

private theorem gaussianModularTime_eq_bohr {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ) (s v : ℝ) :
    heisenbergTime Q (gaussianModularAt Q T s) v =
      bohrMultiplier hQ (fun ω => Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ)) *
        (Real.exp (s * ω) : ℂ)) T := by
  rw [heisenbergTime_eq_bohrMultiplier hQ, gaussianModularAt_eq_bohr hQ, bohrMultiplier_comp]

private theorem integrable_gaussianMixedPhase (ω : ℝ) :
    Integrable (fun v : ℝ => (gaussianParentTimeWeight v : ℂ) *
      Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ))) := by
  let p (v : ℝ) := Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ))
  have hp : Continuous p := by dsimp only [p]; fun_prop
  apply integrable_gaussianParentTimeWeight.smul_bdd 1 hp.aestronglyMeasurable
  apply ae_of_all
  intro v
  simp only [p, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, Real.exp_zero, le_refl]

private theorem mixed_expansion {V k : Type*} [Fintype k] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (E : k → k → V)
    (f : k → k → ℝ → ℂ) (hf : ∀ i j, Integrable (f i j)) :
    (∫ t : ℝ, ∑ i, ∑ j, f i j t • E i j) =
      ∑ i, ∑ j, (∫ t : ℝ, f i j t) • E i j := by
  have he (i j : k) : Integrable (fun t => f i j t • E i j) :=
    (hf i j).smul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => he i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => he i j)]
  simp_rw [integral_smul_const]

def bohrDifference {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (i : n × n) : ℝ :=
  hQ.eigenvalues i.1 - hQ.eigenvalues i.2

private theorem bohrMultiplier_eq_prodSum {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (f : ℝ → ℂ) (T : Matrix n n ℂ) :
    bohrMultiplier hQ f T =
      ∑ i : n × n, f (bohrDifference hQ i) • bohrEntry hQ T i.1 i.2 := by
  rw [Fintype.sum_prod_type]
  exact bohrMultiplier_eq_sum hQ f T

/-- Actual time integral for a product with two independently modulated
endpoints and an arbitrary matrix in the middle. -/
theorem gaussianMixed_integral_time {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (P Y T : Matrix n n ℂ) (a b : ℝ) :
    (∫ v : ℝ, gaussianParentTimeWeight v •
      (heisenbergTime Q (gaussianModularAt Q P a) v * Y *
        heisenbergTime Q (gaussianModularAt Q T b) v)) =
      ∑ i : n × n, ∑ j : n × n,
        ((Real.exp (a * bohrDifference hQ i + b * bohrDifference hQ j) : ℂ) *
          gaussianParentBohrTimeMultiplier (bohrDifference hQ i + bohrDifference hQ j)) •
        (bohrEntry hQ P i.1 i.2 * Y * bohrEntry hQ T j.1 j.2) := by
  let f (i j : n × n) (v : ℝ) : ℂ :=
    (Real.exp (a * bohrDifference hQ i + b * bohrDifference hQ j) : ℂ) *
      ((gaussianParentTimeWeight v : ℂ) * Complex.exp
        (Complex.I * ((bohrDifference hQ i + bohrDifference hQ j : ℝ) : ℂ) * (v : ℂ)))
  have hi (v : ℝ) : gaussianParentTimeWeight v •
      (heisenbergTime Q (gaussianModularAt Q P a) v * Y *
        heisenbergTime Q (gaussianModularAt Q T b) v) =
      ∑ i : n × n, ∑ j : n × n, f i j v •
        (bohrEntry hQ P i.1 i.2 * Y * bohrEntry hQ T j.1 j.2) := by
    simp only [gaussianModularTime_eq_bohr hQ, bohrMultiplier_eq_prodSum hQ,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, ← Complex.coe_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    congr 1
    unfold f
    rw [Real.exp_add, Complex.ofReal_mul, Complex.ofReal_add, mul_add Complex.I, add_mul,
      Complex.exp_add]
    ring
  simp_rw [hi]
  rw [mixed_expansion _ f (fun i j =>
    (integrable_gaussianMixedPhase (bohrDifference hQ i + bohrDifference hQ j)).const_mul _)]
  simp_rw [f, integral_const_mul, gaussianParentBohrTimeMultiplier]

/-- After reflection of the second mixed frequency term, its time
coefficient exactly cancels the denominator in the sech multiplier. -/
theorem gaussianMixed_modular_coefficient (x y : ℝ) :
    ((Real.exp (y/2) : ℂ) + (Real.exp (-x/2) : ℂ)) *
      gaussianParentBohrTimeMultiplier (x+y) = (Real.exp ((y-x)/4) : ℂ) := by
  rw [gaussianParentBohrTimeMultiplier_eq]
  have he : Real.exp (y/2) + Real.exp (-x/2) =
      Real.exp ((y-x)/4) * (2 * Real.cosh ((x+y)/4)) := by
    rw [Real.cosh_eq]
    rw [show Real.exp ((y-x)/4) * (2 * ((Real.exp ((x+y)/4) +
        Real.exp (-((x+y)/4))) / 2)) =
        Real.exp ((y-x)/4) * Real.exp ((x+y)/4) +
        Real.exp ((y-x)/4) * Real.exp (-((x+y)/4)) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> (congr 1; ring)
  have hn : 2 * Real.cosh ((x+y)/4) ≠ 0 := by positivity
  have hr : (Real.exp (y/2) + Real.exp (-x/2)) *
      (2 * Real.cosh ((x+y)/4))⁻¹ = Real.exp ((y-x)/4) := by
    rw [he, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  exact_mod_cast hr

private theorem bohr_bilinear_product {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (P Y T : Matrix n n ℂ) (a b : ℝ → ℂ) (c : ℂ) :
    c • (bohrMultiplier hQ a P * Y * bohrMultiplier hQ b T) =
      ∑ i : n × n, ∑ j : n × n,
        (c * (a (bohrDifference hQ i) * b (bohrDifference hQ j))) •
        (bohrEntry hQ P i.1 i.2 * Y * bohrEntry hQ T j.1 j.2) := by
  simp only [bohrMultiplier_eq_prodSum hQ, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [mul_comm (a _) (b _)]

/-- Real-time recombination for arbitrary endpoint matrices. This is exact
before frequency integration once the weighted Gaussian reflection has been
used. -/
theorem gaussianMixed_integral_time_recombine {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (P Y T : Matrix n n ℂ) :
    (∫ v : ℝ, gaussianParentTimeWeight v •
      (heisenbergTime Q (gaussianModularAt Q P 0) v * Y *
        heisenbergTime Q (gaussianModularAt Q T (1/2)) v)) +
    (∫ v : ℝ, gaussianParentTimeWeight v •
      (heisenbergTime Q (gaussianModularAt Q P (-1/2)) v * Y *
        heisenbergTime Q (gaussianModularAt Q T 0) v)) =
      gaussianModularAt Q P (-1/4) * Y * gaussianModularAt Q T (1/4) := by
  rw [gaussianMixed_integral_time hQ, gaussianMixed_integral_time hQ]
  simp only [gaussianModularAt_eq_bohr hQ]
  conv_rhs => rw [← one_smul ℂ (_ * _ * _)]
  rw [bohr_bilinear_product hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← add_smul, one_mul]
  congr 1
  let x := bohrDifference hQ i
  let y := bohrDifference hQ j
  change
    (Real.exp (0*x+(1/2)*y) : ℂ) * gaussianParentBohrTimeMultiplier (x+y) +
      (Real.exp ((-1/2)*x+0*y) : ℂ) * gaussianParentBohrTimeMultiplier (x+y) =
        (Real.exp ((-1/4)*x) : ℂ) * (Real.exp ((1/4)*y) : ℂ)
  rw [← add_mul, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show 0*x+(1/2)*y = y/2 by ring, show (-1/2)*x+0*y = -x/2 by ring,
    show (-1/4)*x+(1/4)*y = (y-x)/4 by ring]
  exact gaussianMixed_modular_coefficient x y

private theorem gaussianModularAt_zero (Q T : Matrix n n ℂ) :
    gaussianModularAt Q T 0 = T := by
  simp [gaussianModularAt]

private theorem gaussianModularAt_half (Q T : Matrix n n ℂ) :
    gaussianModularAt Q T (1/2) =
      NormedSpace.exp ((1/2 : ℂ) • Q) * T * NormedSpace.exp ((-1/2 : ℂ) • Q) := by
  unfold gaussianModularAt
  congr 2 <;> norm_num

private theorem gaussianModularAt_adj {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ) (s : ℝ) :
    (gaussianModularAt Q T s)ᴴ = gaussianModularAt Q Tᴴ (-s) := by
  simp [gaussianModularAt, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hQ.eq, mul_assoc]

/-- The second mixed term agrees with the reflected term whose left jump
carries the modular weight, not the unweighted left jump. -/
theorem gaussianMixed_frequency_reflection
    {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian) (hS : S.IsHermitian)
    (Y : Matrix n n ℂ) (v : ℝ) :
    (∫ z : ℝ, gaussianWeight z •
      (heisenbergTime Q (gaussianJump Q S z) v * Y *
        (heisenbergTime Q (gaussianRightEndpoint Q S z) v)ᴴ)) =
    (∫ z : ℝ, gaussianWeight z •
      ((heisenbergTime Q (gaussianRightEndpoint Q S z) v)ᴴ * Y *
        heisenbergTime Q (gaussianJump Q S z) v)) := by
  let L (z : ℝ) := gaussianWeightedJump Q S z
  let R (z : ℝ) := Real.sqrt (gaussianWeight z) • gaussianRightEndpoint Q S z
  let F (z : ℝ) := (heisenbergTime Q (R z) v)ᴴ * Y * heisenbergTime Q (L z) v
  have hR (z : ℝ) : R z = (L (-z-1))ᴴ :=
    gaussianWeightedRightEndpoint_eq_reflect_adjoint hQ hS z
  have hL (z : ℝ) : L z = (R (-z-1))ᴴ := by
    rw [hR, show -(-z-1)-1 = z by ring, Matrix.conjTranspose_conjTranspose]
  have hpoint (z : ℝ) : heisenbergTime Q (L z) v * Y * (heisenbergTime Q (R z) v)ᴴ =
      F (-z-1) := by
    change _ = (heisenbergTime Q (R (-z-1)) v)ᴴ * Y * heisenbergTime Q (L (-z-1)) v
    rw [hR (-z-1), show -(-z-1)-1 = z by ring,
      ← heisenbergTime_conjTranspose hQ, Matrix.conjTranspose_conjTranspose, hR z,
      ← heisenbergTime_conjTranspose hQ, Matrix.conjTranspose_conjTranspose]
  have hsmul (z : ℝ) (T : Matrix n n ℂ) :
      heisenbergTime Q (Real.sqrt (gaussianWeight z) • T) v =
        Real.sqrt (gaussianWeight z) • heisenbergTime Q T v := by
    simp [heisenbergTime]
  have h₁ (z : ℝ) : gaussianWeight z • (heisenbergTime Q (gaussianJump Q S z) v * Y *
        (heisenbergTime Q (gaussianRightEndpoint Q S z) v)ᴴ) = F (-z-1) := by
    rw [← hpoint]
    simp only [L, R, gaussianWeightedJump, hsmul, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, Real.sq_sqrt (gaussianWeight_pos z).le]
  have h₂ (z : ℝ) : gaussianWeight z • ((heisenbergTime Q (gaussianRightEndpoint Q S z) v)ᴴ *
        Y * heisenbergTime Q (gaussianJump Q S z) v) = F z := by
    simp only [F, L, R, gaussianWeightedJump, hsmul, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, Real.sq_sqrt (gaussianWeight_pos z).le]
  simp_rw [h₁, h₂]
  simpa only [sub_eq_add_neg] using
    (integral_neg_eq_self (fun z : ℝ => F (z + -1)) volume).trans
      (integral_add_right_eq_self F (-1))

private theorem mixed_swap_separated {V k : Type*} [Fintype k] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (E : k → k → V)
    (f g : k → k → ℝ → ℂ)
    (hf : ∀ i j, Integrable (f i j)) (hg : ∀ i j, Integrable (g i j)) :
    (∫ v : ℝ, ∫ z : ℝ, ∑ i, ∑ j, (f i j v * g i j z) • E i j) =
    (∫ z : ℝ, ∫ v : ℝ, ∑ i, ∑ j, (f i j v * g i j z) • E i j) := by
  have h₁ (v : ℝ) : (∫ z : ℝ, ∑ i, ∑ j, (f i j v * g i j z) • E i j) =
      ∑ i, ∑ j, (f i j v * ∫ z : ℝ, g i j z) • E i j := by
    rw [mixed_expansion _ _ (fun i j => (hg i j).const_mul _)]
    simp_rw [integral_const_mul]
  have h₂ (z : ℝ) : (∫ v : ℝ, ∑ i, ∑ j, (f i j v * g i j z) • E i j) =
      ∑ i, ∑ j, ((∫ v : ℝ, f i j v) * g i j z) • E i j := by
    rw [mixed_expansion _ _ (fun i j => (hf i j).mul_const _)]
    simp_rw [integral_mul_const]
  simp_rw [h₁, h₂]
  rw [mixed_expansion _ _ (fun i j => (hf i j).mul_const _),
    mixed_expansion _ _ (fun i j => (hg i j).const_mul _)]
  simp_rw [integral_mul_const, integral_const_mul]

/-- Integrability measured with the norm supplied by the normed additive group. -/
def gaussianBochnerIntegrable {V : Type*} [NormedAddCommGroup V] (F : ℝ → V) : Prop :=
  Integrable F

private theorem mixed_integrable_separated {V k : Type*} [Fintype k] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (E : k → k → V)
    (f g : k → k → ℝ → ℂ)
    (hf : ∀ i j, Integrable (f i j)) (hg : ∀ i j, Integrable (g i j)) :
    Integrable (fun z : ℝ => ∫ v : ℝ, ∑ i, ∑ j, (f i j v * g i j z) • E i j) := by
  have h (z : ℝ) : (∫ v : ℝ, ∑ i, ∑ j, (f i j v * g i j z) • E i j) =
      ∑ i, ∑ j, ((∫ v : ℝ, f i j v) * g i j z) • E i j := by
    rw [mixed_expansion _ _ (fun i j => (hf i j).mul_const _)]
    simp_rw [integral_mul_const]
  simp_rw [h]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    ((hg i j).const_mul _).smul_const _))

private theorem integrable_gaussianMixedCoefficient (x y : ℝ) :
    Integrable (fun z : ℝ => (↑(gaussianWeight z * gaussianBohrCoefficient x z *
      gaussianBohrCoefficient y z) : ℂ)) := by
  let C := gaussianNormalization * Real.sqrt Real.pi
  have hb (w z : ℝ) : ‖gaussianBohrCoefficient w z‖ ≤ |C| := by
    rw [show gaussianBohrCoefficient w z = C * Real.exp (-((w-z)^2)/4) by rfl,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  have hcont : Continuous (fun z : ℝ =>
      (gaussianBohrCoefficient x z : ℂ) * (gaussianBohrCoefficient y z : ℂ)) := by
    unfold gaussianBohrCoefficient
    fun_prop
  push_cast
  simp_rw [mul_assoc]
  change Integrable (gaussianWeight • (fun z => (gaussianBohrCoefficient x z : ℂ) *
    (gaussianBohrCoefficient y z : ℂ)))
  apply integrable_gaussianWeight.smul_bdd (|C| * |C|) hcont.aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  exact mul_le_mul (hb x z) (hb y z) (norm_nonneg _) (abs_nonneg _)

private def gaussianDressedFilter (s : ℝ) (ε : ℝ → ℝ) (z : ℝ) (ω : ℝ) : ℂ :=
  (Real.exp (s * ω) : ℂ) * (gaussianBohrCoefficient (ε ω) z : ℂ)

private theorem gaussianDressedTime_eq_bohr {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (s : ℝ) (ε : ℝ → ℝ) (v z : ℝ) :
    heisenbergTime Q
      (gaussianModularAt Q (bohrMultiplier hQ
        (fun ω => (gaussianBohrCoefficient (ε ω) z : ℂ)) S) s) v =
    bohrMultiplier hQ (fun ω => Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ)) *
      gaussianDressedFilter s ε z ω) S := by
  rw [gaussianModularTime_eq_bohr hQ, bohrMultiplier_comp]
  simp only [gaussianDressedFilter, mul_assoc]

/-- For the actual two Gaussian endpoint factors, the two scalar kernels
separate in the finite Bohr expansion, permitting an exact exchange of
the time and frequency integrations without an unproved joint domination. -/
private theorem gaussianMixed_swap_filtered
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S Y : Matrix n n ℂ) (a b : ℝ)
    (ε η : ℝ → ℝ) :
    let P (v z : ℝ) := heisenbergTime Q (gaussianModularAt Q
        (bohrMultiplier hQ (fun ω => (gaussianBohrCoefficient (ε ω) z : ℂ)) S) a) v
    let T (v z : ℝ) := heisenbergTime Q (gaussianModularAt Q
        (bohrMultiplier hQ (fun ω => (gaussianBohrCoefficient (η ω) z : ℂ)) S) b) v
    let F (v z : ℝ) := gaussianParentTimeWeight v •
        (gaussianWeight z • (P v z * Y * T v z))
    ((∫ v : ℝ, ∫ z : ℝ, F v z) = ∫ z : ℝ, ∫ v : ℝ, F v z) ∧
    gaussianBochnerIntegrable (fun z : ℝ => ∫ v : ℝ, F v z) ∧
    gaussianBochnerIntegrable (fun v : ℝ => ∫ z : ℝ, F v z) := by
  intro P T F
  let f (i j : n × n) (v : ℝ) : ℂ :=
    (Real.exp (a * bohrDifference hQ i + b * bohrDifference hQ j) : ℂ) *
    ((gaussianParentTimeWeight v : ℂ) *
      Complex.exp (Complex.I * (↑(bohrDifference hQ i + bohrDifference hQ j) : ℂ) * (v : ℂ)))
  let g (i j : n × n) (z : ℝ) : ℂ := ↑(gaussianWeight z *
      gaussianBohrCoefficient (ε (bohrDifference hQ i)) z *
      gaussianBohrCoefficient (η (bohrDifference hQ j)) z)
  let E (i j : n × n) := bohrEntry hQ S i.1 i.2 * Y * bohrEntry hQ S j.1 j.2
  have hF (v z : ℝ) : F v z = ∑ i, ∑ j, (f i j v * g i j z) • E i j := by
    dsimp only [F, P, T]
    simp only [gaussianDressedTime_eq_bohr hQ, ← Complex.coe_smul, smul_smul]
    rw [bohr_bilinear_product hQ]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    congr 1
    unfold f g gaussianDressedFilter
    rw [Real.exp_add]
    push_cast
    rw [mul_add Complex.I, add_mul, Complex.exp_add]
    ring
  simp_rw [hF]
  have hf (i j : n × n) : Integrable (f i j) :=
    (integrable_gaussianMixedPhase _).const_mul _
  have hg (i j : n × n) : Integrable (g i j) := integrable_gaussianMixedCoefficient _ _
  refine ⟨mixed_swap_separated E f g hf hg, mixed_integrable_separated E f g hf hg, ?_⟩
  simp_rw [mul_comm (f _ _ _) (g _ _ _)]
  exact mixed_integrable_separated E g f hg hf

private theorem gaussianJump_eq_coeff {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (z : ℝ) :
    gaussianJump Q S z =
    bohrMultiplier hQ (fun ω => (gaussianBohrCoefficient ω z : ℂ)) S := by
  simpa only [gaussianBohrCoefficient, Complex.ofReal_mul] using gaussianJump_eq_bohrMultiplier hQ S z

private theorem gaussianJump_adjoint_eq_coeff {Q S : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hS : S.IsHermitian) (z : ℝ) :
    (gaussianJump Q S z)ᴴ =
    bohrMultiplier hQ (fun ω => (gaussianBohrCoefficient (-ω) z : ℂ)) S := by
  rw [gaussianJump_eq_coeff hQ, bohrMultiplier_conjTranspose, hS.eq]
  simp only [Complex.star_def, Complex.conj_ofReal]

/-- The time/frequency exchange for both reflected mixed terms, with the
literal Gaussian jump as the pair of frequency-dependent endpoints. -/
theorem gaussianMixed_swap_jump {Q S : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hS : S.IsHermitian) (Y : Matrix n n ℂ) (a b : ℝ) :
    let F (v z : ℝ) := gaussianParentTimeWeight v • (gaussianWeight z •
      (heisenbergTime Q (gaussianModularAt Q (gaussianJump Q S z)ᴴ a) v * Y *
        heisenbergTime Q (gaussianModularAt Q (gaussianJump Q S z) b) v))
    ((∫ v : ℝ, ∫ z : ℝ, F v z) = ∫ z : ℝ, ∫ v : ℝ, F v z) ∧
    gaussianBochnerIntegrable (fun z : ℝ => ∫ v : ℝ, F v z) ∧
    gaussianBochnerIntegrable (fun v : ℝ => ∫ z : ℝ, F v z) := by
  intro F
  let G (v z : ℝ) := gaussianParentTimeWeight v • (gaussianWeight z •
      (heisenbergTime Q (gaussianModularAt Q (bohrMultiplier hQ
        (fun ω => (gaussianBohrCoefficient (-ω) z : ℂ)) S) a) v * Y *
       heisenbergTime Q (gaussianModularAt Q (bohrMultiplier hQ
        (fun ω => (gaussianBohrCoefficient ω z : ℂ)) S) b) v))
  have hF (v z : ℝ) : F v z = G v z := by
    dsimp only [F, G]
    rw [gaussianJump_adjoint_eq_coeff hQ hS, gaussianJump_eq_coeff hQ]
  simp_rw [hF]
  exact gaussianMixed_swap_filtered hQ S Y a b Neg.neg id

private theorem gaussianMixed_kms_point [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (P A T : Matrix n n ℂ) :
    gaussianModularAt Q P (-1/4) * kmsSandwich Q hQ A *
      gaussianModularAt Q T (1/4) = kmsSandwich Q hQ (P * A * T) := by
  let X : Matrix n n ℂ := (1/4 : ℂ) • Q
  let E := NormedSpace.exp (-X)
  let W := NormedSpace.exp X
  let c := (Real.sqrt (Real.sqrt (partitionFunction Q)))⁻¹
  have hWE : W * E = 1 := by
    dsimp only [W, E]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hEW : E * W = 1 := by
    dsimp only [W, E]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hR : gibbsFourthRoot Q hQ = c • E := by
    unfold gibbsFourthRoot gibbsWeight E X c
    rw [← Complex.coe_smul (1/4 : ℝ) Q]
    norm_num
  have hp : gaussianModularAt Q P (-1/4) = E * P * W := by
    unfold gaussianModularAt E W X
    norm_num [neg_smul]
  have ht : gaussianModularAt Q T (1/4) = W * T * E := by
    unfold gaussianModularAt E W X
    norm_num [neg_smul]
  rw [hp, ht]
  simp only [kmsSandwich, hR, Matrix.smul_mul, Matrix.mul_smul]
  apply congrArg (fun M : Matrix n n ℂ => c • (c • M))
  calc
    _ = E * P * (W * E) * A * (E * W) * T * E := by simp only [mul_assoc]
    _ = _ := by rw [hWE, hEW, mul_one, mul_one]; simp only [mul_assoc]

/-- Exact mixed part of the Gaussian parent's two-ended commutator form.
The two time-frequency integrals equal the KMS sandwich of the original
single-proposal gain; no sampling or comparison approximation is used. -/
theorem gaussianParent_integrated_mixed_gain [Nonempty n]
    {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian) (hS : S.IsHermitian)
    (A : Matrix n n ℂ) :
    let Y := kmsSandwich Q hQ A
    let L (v z : ℝ) := heisenbergTime Q (gaussianJump Q S z) v
    let R (v z : ℝ) := heisenbergTime Q (gaussianRightEndpoint Q S z) v
    (∫ v : ℝ, gaussianParentTimeWeight v •
      (∫ z : ℝ, gaussianWeight z • ((L v z)ᴴ * Y * R v z))) +
    (∫ v : ℝ, gaussianParentTimeWeight v •
      (∫ z : ℝ, gaussianWeight z • (L v z * Y * (R v z)ᴴ))) =
    kmsSandwich Q hQ (∫ z : ℝ,
      gaussianWeight z • ((gaussianJump Q S z)ᴴ * A * gaussianJump Q S z)) := by
  intro Y L R
  let J (z : ℝ) := gaussianJump Q S z
  have hJ (z : ℝ) : gaussianRightEndpoint Q S z = gaussianModularAt Q (J z) (1/2) :=
    (gaussianModularAt_half Q (J z)).symm
  have h₀ (v : ℝ) :
      (∫ z : ℝ, gaussianWeight z • ((L v z)ᴴ * Y * R v z)) =
        ∫ z : ℝ, gaussianWeight z •
          (heisenbergTime Q (gaussianModularAt Q (J z)ᴴ 0) v * Y *
            heisenbergTime Q (gaussianModularAt Q (J z) (1/2)) v) := by
    apply integral_congr_ae
    filter_upwards with z
    simp only [L, R, hJ, heisenbergTime_conjTranspose hQ, gaussianModularAt_zero, J]
  have h₁ (v : ℝ) :
      (∫ z : ℝ, gaussianWeight z • (L v z * Y * (R v z)ᴴ)) =
        ∫ z : ℝ, gaussianWeight z •
          (heisenbergTime Q (gaussianModularAt Q (J z)ᴴ (-1/2)) v * Y *
            heisenbergTime Q (gaussianModularAt Q (J z) 0) v) := by
    rw [show _ = _ from gaussianMixed_frequency_reflection hQ hS Y v]
    apply integral_congr_ae
    filter_upwards with z
    rw [← show (-(1/2 : ℝ)) = -1/2 by ring]
    simp only [hJ, heisenbergTime_conjTranspose hQ, gaussianModularAt_adj hQ,
      gaussianModularAt_zero, J]
  simp_rw [h₀, h₁, ← integral_smul]
  let F (v z : ℝ) := gaussianParentTimeWeight v • (gaussianWeight z •
      (heisenbergTime Q (gaussianModularAt Q (J z)ᴴ 0) v * Y *
        heisenbergTime Q (gaussianModularAt Q (J z) (1/2)) v))
  let G (v z : ℝ) := gaussianParentTimeWeight v • (gaussianWeight z •
      (heisenbergTime Q (gaussianModularAt Q (J z)ᴴ (-1/2)) v * Y *
        heisenbergTime Q (gaussianModularAt Q (J z) 0) v))
  change (∫ v : ℝ, ∫ z : ℝ, F v z) + (∫ v : ℝ, ∫ z : ℝ, G v z) = _
  have hF := gaussianMixed_swap_jump hQ hS Y 0 (1/2)
  have hG := gaussianMixed_swap_jump hQ hS Y (-1/2) 0
  change ((∫ v : ℝ, ∫ z : ℝ, F v z) = ∫ z : ℝ, ∫ v : ℝ, F v z) ∧ _ at hF
  change ((∫ v : ℝ, ∫ z : ℝ, G v z) = ∫ z : ℝ, ∫ v : ℝ, G v z) ∧ _ at hG
  rw [hF.1, hG.1, ← integral_add hF.2.1 hG.2.1]
  let K : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (LinearMap.mulLeftRight ℝ (gibbsFourthRoot Q hQ, gibbsFourthRoot Q hQ)).toContinuousLinearMap
  let H (z : ℝ) := gaussianWeight z • ((J z)ᴴ * A * J z)
  have hI : gaussianBochnerIntegrable H :=
    integrable_weighted_gaussianJump hQ S (fun T => Tᴴ * A * T) (by fun_prop)
  change _ = K (∫ z : ℝ, H z)
  have hcomm : (∫ z : ℝ, K (H z)) = K (∫ z : ℝ, H z) :=
    K.integral_comp_comm (φ := H) hI
  rw [← hcomm]
  apply integral_congr_ae
  filter_upwards with z
  simp only [smul_comm (gaussianParentTimeWeight _) (gaussianWeight _), integral_smul, ← smul_add]
  rw [gaussianMixed_integral_time_recombine hQ, gaussianMixed_kms_point hQ]
  exact (map_smul K _ _).symm

/-- Both original mixed terms are frequency integrable pointwise and are
also real-time integrable after the frequency integral. -/
theorem gaussianParent_mixed_integrable
    {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian) (hS : S.IsHermitian)
    (Y : Matrix n n ℂ) :
    let L (v z : ℝ) := heisenbergTime Q (gaussianJump Q S z) v
    let R (v z : ℝ) := heisenbergTime Q (gaussianRightEndpoint Q S z) v
    let F (v z : ℝ) := gaussianWeight z • ((L v z)ᴴ * Y * R v z)
    let G (v z : ℝ) := gaussianWeight z • (L v z * Y * (R v z)ᴴ)
    (∀ v : ℝ, gaussianBochnerIntegrable (F v)) ∧
    (∀ v : ℝ, gaussianBochnerIntegrable (G v)) ∧
    gaussianBochnerIntegrable (fun v : ℝ => gaussianParentTimeWeight v • ∫ z : ℝ, F v z) ∧
    gaussianBochnerIntegrable (fun v : ℝ => gaussianParentTimeWeight v • ∫ z : ℝ, G v z) := by
  intro L R F G
  let J (z : ℝ) := gaussianJump Q S z
  have hJ (z : ℝ) : gaussianRightEndpoint Q S z = gaussianModularAt Q (J z) (1/2) :=
    (gaussianModularAt_half Q (J z)).symm
  have h₀ (v : ℝ) :
      (∫ z : ℝ, F v z) =
        ∫ z : ℝ, gaussianWeight z •
          (heisenbergTime Q (gaussianModularAt Q (J z)ᴴ 0) v * Y *
            heisenbergTime Q (gaussianModularAt Q (J z) (1/2)) v) := by
    apply integral_congr_ae
    filter_upwards with z
    simp only [F, L, R, hJ, heisenbergTime_conjTranspose hQ, gaussianModularAt_zero, J]
  have h₁ (v : ℝ) :
      (∫ z : ℝ, G v z) =
        ∫ z : ℝ, gaussianWeight z •
          (heisenbergTime Q (gaussianModularAt Q (J z)ᴴ (-1/2)) v * Y *
            heisenbergTime Q (gaussianModularAt Q (J z) 0) v) := by
    change (∫ z : ℝ, gaussianWeight z • (L v z * Y * (R v z)ᴴ)) = _
    rw [show _ = _ from gaussianMixed_frequency_reflection hQ hS Y v]
    apply integral_congr_ae
    filter_upwards with z
    rw [← show (-(1/2 : ℝ)) = -1/2 by ring]
    simp only [hJ, heisenbergTime_conjTranspose hQ, gaussianModularAt_adj hQ,
      gaussianModularAt_zero, J]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    change gaussianBochnerIntegrable (fun z => gaussianWeight z • ((L v z)ᴴ * Y * R v z))
    simp only [R, L, hJ, J]
    exact integrable_weighted_gaussianJump hQ S
      (fun M => (heisenbergTime Q M v)ᴴ * Y *
        heisenbergTime Q (gaussianModularAt Q M (1/2)) v) (by
          unfold gaussianModularAt heisenbergTime
          fun_prop)
  · intro v
    change gaussianBochnerIntegrable (fun z => gaussianWeight z • (L v z * Y * (R v z)ᴴ))
    simp only [R, L, hJ, J]
    exact integrable_weighted_gaussianJump hQ S
      (fun M => heisenbergTime Q M v * Y *
        (heisenbergTime Q (gaussianModularAt Q M (1/2)) v)ᴴ) (by
          unfold gaussianModularAt heisenbergTime
          fun_prop)
  · simp_rw [h₀, ← integral_smul]
    exact (gaussianMixed_swap_jump hQ hS Y 0 (1/2)).2.2
  · simp_rw [h₁, ← integral_smul]
    exact (gaussianMixed_swap_jump hQ hS Y (-1/2) 0).2.2

end TFIMCKG
