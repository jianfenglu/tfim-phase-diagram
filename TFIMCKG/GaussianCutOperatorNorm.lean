module

public import TFIMCKG.SpinCutGaussian
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! The exact quadratic-form cut estimate controls operator norm on the
doubled Hilbert space, without any volume factor. -/

@[expose] public noncomputable section

namespace TFIMCKG
open MeasureTheory
open scoped Matrix InnerProductSpace ComplexOrder BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {ι : Type*} [Fintype ι]

omit [DecidableEq n] [Nonempty n] in
theorem gaussianVectorize_norm_sq (Y : Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n Y‖^2 = gaussianHSNormSq Y := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), gaussianVectorize_inner, gaussianHSPairing,
      trace_conjTranspose_mul_eq_gaussianHSNormSq]
  rfl

theorem cut_norm_le_of_abs_form
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V →L[ℂ] V) (hA : A.IsSymmetric) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, |(inner ℂ x (A x)).re| ≤ c * ‖x‖^2) : ‖A‖ ≤ c := by
  rw [A.norm_eq_iSup_rayleighQuotient hA]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx, ContinuousLinearMap.rayleighQuotient, hc]
  have hx' : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) _
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div, abs_of_pos hx', div_le_iff₀ hx']
  change |(inner ℂ (A x) x).re| ≤ c * ‖x‖^2
  have hr : (inner ℂ (A x) x).re = (inner ℂ x (A x)).re :=
    inner_re_symm (𝕜 := ℂ) (A x) x
  rw [hr]
  exact h x

/-- Quadratic-form estimates can be read in the exact doubled operator norm.
Both terms use their respective Gibbs reference; neither Gibbs condition
number enters this transfer. -/
theorem gaussianVectorGenerator_norm_sub_of_parent
    {Q K : Matrix n n ℂ} (hQ : Q.IsHermitian) (hK : K.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ i, (p i).IsHermitian)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Y, |gaussianParentForm Q p Y - gaussianParentForm K p Y| ≤
      c * gaussianHSNormSq Y) :
    ‖(gaussianVectorGenerator hQ p - gaussianVectorGenerator hK p).toContinuousLinearMap‖ ≤ c := by
  let A := (gaussianVectorGenerator hQ p - gaussianVectorGenerator hK p).toContinuousLinearMap
  apply cut_norm_le_of_abs_form A
  · intro x y
    change inner ℂ (gaussianVectorGenerator hQ p x - gaussianVectorGenerator hK p x) y =
      inner ℂ x (gaussianVectorGenerator hQ p y - gaussianVectorGenerator hK p y)
    rw [inner_sub_left, inner_sub_right, gaussianVectorGenerator_isSymmetric hQ p hp x y,
      gaussianVectorGenerator_isSymmetric hK p hp x y]
  · exact hc
  · intro x
    obtain ⟨Y, rfl⟩ := (gaussianVectorizeEquiv n).surjective x
    have hh := h Y
    rw [gaussianParentForm_eq_neg_doubledGenerator hQ p hp,
      gaussianParentForm_eq_neg_doubledGenerator hK p hp] at hh
    change |(inner ℂ (gaussianVectorizeEquiv n Y)
      (gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n Y) -
       gaussianVectorGenerator hK p (gaussianVectorizeEquiv n Y))).re| ≤ _
    rw [inner_sub_right, gaussianVectorGenerator_vec, gaussianVectorGenerator_vec,
      gaussianVectorize_inner, gaussianVectorize_inner, gaussianVectorize_norm_sq]
    simp only [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, neg_sub_neg] at hh
    simp only [gaussianHSPairing, Complex.sub_re]
    rwa [abs_sub_comm]


open scoped Matrix.Norms.L2Operator in
/-- Size and positivity of a parent with proposals of spectral norm at most
one; the bound scales only with their count, not the ambient volume. -/
theorem gaussianParentOperator_norm_and_pos
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ)
    (hp : ∀ i, (p i).IsHermitian) (hu : ∀ i, ‖p i‖ ≤ 1) :
    let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
    let F := ∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2
    let T := ∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi) * |v|)
    let A := (-gaussianVectorGenerator hQ p).toContinuousLinearMap
    ‖A‖ ≤ (Fintype.card ι : ℝ) * B^2 * F * T ∧
      ∀ x, 0 ≤ (inner ℂ x (A x)).re := by
  intro B F T A
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hF : 0 ≤ F := integral_nonneg fun _ => mul_nonneg (gaussianWeight_pos _).le (sq_nonneg _)
  have hT : 0 ≤ T := integral_nonneg fun _ => by positivity
  have hf (i : ι) (Y : Matrix n n ℂ) :
      gaussianParentProposalForm Q (p i) Y ≤
        B^2 * F * T * gaussianHSNormSq Y := by
    obtain ⟨_, _, hN, _, _⟩ := gaussianFiltered_cut_bounds hQ hQ (p i)
      (D := 0) (x := 0) (ν := 0) le_rfl le_rfl (by simp)
    have hb (v z : ℝ) : ‖heisenbergTime Q (gaussianJump Q (p i) z) v‖ ≤ B :=
      (hN v z).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hu i))
        (integral_nonneg fun _ => (Real.exp_pos _).le))
    have hh := gaussianCut_integrated_bound
      (fun v z => gaussianHSNormSq (gaussianParentGradient Q (p i) v z Y))
      (fun _ _ => (0:ℝ))
      (A := B^2 * gaussianHSNormSq Y) (x := 0) (ν := 0) (θ := 0)
      (mul_nonneg (sq_nonneg _) (gaussianHSNormSq_nonneg Y)) le_rfl zero_le_one
      (by simpa using Real.pi_pos)
      (fun v => integrable_gaussianParentGradientDensity hQ (p i) Y v)
      (by intro v; simp)
      (integrable_gaussianParentProposalTimeIntegrand hQ (p i) Y)
      (by simp) (fun v z => by
        simp only [sub_zero, zero_mul, neg_zero, add_zero, Real.exp_zero, min_self,
          mul_one, abs_of_nonneg (gaussianHSNormSq_nonneg _)]
        have h := pow_le_pow_left₀ (cutHSNorm_nonneg _) (cutHSNorm_gradient_bound hQ (p i) Y hb v z) 2
        rw [cutHSNorm_sq] at h
        convert h using 1
        rw [mul_pow, mul_pow, cutHSNorm_sq]
        ring)
    have hnonneg := gaussianParentProposalForm_nonneg Q (p i) Y
    simp only [mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one, integral_zero] at hh
    change |gaussianParentProposalForm Q (p i) Y| ≤ (B^2 * gaussianHSNormSq Y) * F * T at hh
    rw [abs_of_nonneg hnonneg] at hh
    exact hh.trans_eq (by ring)
  have hpos (x : EuclideanSpace ℂ (n × n)) : 0 ≤ (inner ℂ x (A x)).re := by
    obtain ⟨Y, rfl⟩ := (gaussianVectorizeEquiv n).surjective x
    change 0 ≤ (inner ℂ (gaussianVectorizeEquiv n Y)
      (-(gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n Y)))).re
    rw [gaussianVectorGenerator_vec, ← map_neg, gaussianVectorize_inner, gaussianHSPairing,
      ← gaussianParentForm_eq_neg_doubledGenerator hQ p hp]
    exact gaussianParentForm_nonneg Q p Y
  refine ⟨cut_norm_le_of_abs_form A ?_ (by positivity) ?_, hpos⟩
  · intro x y
    change inner ℂ (-(gaussianVectorGenerator hQ p x)) y =
      inner ℂ x (-(gaussianVectorGenerator hQ p y))
    rw [inner_neg_left, inner_neg_right, gaussianVectorGenerator_isSymmetric hQ p hp x y]
  · intro x
    rw [abs_of_nonneg (hpos x)]
    obtain ⟨Y, rfl⟩ := (gaussianVectorizeEquiv n).surjective x
    change (inner ℂ (gaussianVectorizeEquiv n Y)
      (-(gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n Y)))).re ≤ _
    rw [gaussianVectorGenerator_vec, ← map_neg, gaussianVectorize_inner, gaussianHSPairing,
      ← gaussianParentForm_eq_neg_doubledGenerator hQ p hp, gaussianVectorize_norm_sq]
    unfold gaussianParentForm
    calc
      _ ≤ ∑ _ : ι, B^2 * F * T * gaussianHSNormSq Y := Finset.sum_le_sum fun i _ => hf i Y
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end TFIMCKG
