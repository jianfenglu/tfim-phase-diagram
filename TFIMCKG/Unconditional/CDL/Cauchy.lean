module
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! # Weighted strip estimates for the entropy kernel

For one frequency at a time, divide a bounded holomorphic function by the
quadratic filter weight. The Cauchy estimates give integrable derivatives on
the real axis with uniform bounds. Rescaling the frequency accommodates
Mathlib's Fourier convention. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open MeasureTheory Metric Real
open scoped FourierTransform

def strip (r : ℝ) : Set ℂ := {z | |z.im| < r}

theorem strip_open (r : ℝ) : IsOpen (strip r) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

theorem mem_strip_real (x : ℝ) : (x : ℂ) ∈ strip 1 := by
  simp [strip]

/-- The same bound is used on the whole open strip. -/
structure BoundedStrip (f : ℂ → ℂ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  diff : DifferentiableOn ℂ f (strip 1)
  bound : ∀ z ∈ strip 1, ‖f z‖ ≤ M

/-- The rational denominator has no zero on this strip. -/
theorem one_add_sq_ne {z : ℂ} (hz : z ∈ strip 1) : 1 + z^2 ≠ 0 := by
  have hu : |z.im| < 1 := hz
  have hv : z.im ^ 2 < 1 := by
    nlinarith only [sq_lt_sq.mpr (show |z.im| < |(1:ℝ)| by simpa using hu)]
  have h : 0 < (1 + z^2).re := by
    simp only [Complex.add_re, Complex.one_re, pow_two, Complex.mul_re]
    nlinarith only [hv, sq_nonneg z.re]
  exact fun he => by rw [he, Complex.zero_re] at h; exact lt_irrefl _ h

private theorem near_real {x : ℝ} {z : ℂ} (hz : ‖z - x‖ ≤ 1/2) :
    z ∈ strip 1 ∧ 1 + x^2 ≤ 4 * ‖1 + z^2‖ := by
  constructor
  · have h := (Complex.abs_im_le_norm (z-x)).trans hz
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact h.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have h' := Complex.re_le_norm (1+z^2)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_im, Complex.ofReal_im,
    sub_zero, Complex.sub_re, Complex.ofReal_re] at h
  rw [pow_two, Complex.add_re, Complex.one_re, Complex.mul_re] at h'
  rw [pow_two z]
  linarith only [h, h', sq_nonneg (2*z.re-x), sq_nonneg z.re, sq_nonneg (z.re-x)]

/-- Frequency rescaling for the Fourier integral with the `2π` convention. -/
def profile (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (↑(2*π : ℝ) * z) / (1 + (↑(2*π : ℝ) * z)^2)

private def rad : ℝ := (1/2) / (2*π)

private theorem rad_pos : 0 < rad := by unfold rad; positivity

private theorem in_disk {x : ℝ} {z : ℂ} (hz : z ∈ closedBall (x : ℂ) rad) :
    (↑(2*π : ℝ) * z) ∈ strip 1 ∧ 1 + x^2 ≤ 4 * ‖1 + (↑(2*π : ℝ) * z)^2‖ := by
  have h : ‖↑(2*π : ℝ) * z - ↑(2*π*x : ℝ)‖ ≤ 1/2 := by
    rw [Complex.ofReal_mul (2*π) x, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*π), ← dist_eq_norm_sub, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*π)).mp hz
  have hh : x^2 ≤ (2*π*x)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg x) (one_le_pow₀ (by linarith [Real.two_le_pi]))
  exact ⟨(near_real h).1, (add_le_add_right hh 1).trans (near_real h).2⟩

namespace BoundedStrip
variable {f : ℂ → ℂ} {M : ℝ} (hf : BoundedStrip f M)
include hf

private theorem profile_diff :
    DifferentiableOn ℂ (profile f) {z : ℂ | ↑(2*π : ℝ) * z ∈ strip 1} := by
  let g : ℂ → ℂ := fun z => ↑(2*π : ℝ) * z
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  exact (hf.diff.comp hg.differentiableOn (fun _ h => h)).div
    ((differentiable_const _).add (hg.pow 2)).differentiableOn (fun _ h => one_add_sq_ne h)

private theorem profile_analytic (x : ℝ) : AnalyticAt ℂ (profile f) x :=
  hf.profile_diff.analyticAt <| Filter.mem_of_superset (closedBall_mem_nhds _ rad_pos)
    (fun _ hz => (in_disk hz).1)

private theorem profile_deriv (k : ℕ) (x : ℝ) :
    AnalyticAt ℂ (iteratedDeriv k (profile f)) x := by
  induction k with
  | zero => simpa using hf.profile_analytic x
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem real_deriv (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => profile f t) = fun t : ℝ => iteratedDeriv k (profile f) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact funext fun x => (hf.profile_deriv k x).differentiableAt.hasDerivAt.comp_ofReal.deriv

private theorem differentiable (k : ℕ) :
    Differentiable ℝ (iteratedDeriv k (fun t : ℝ => profile f t)) := by
  rw [hf.real_deriv]
  exact fun x => (hf.profile_deriv k x).differentiableAt.hasDerivAt.comp_ofReal.differentiableAt

theorem profile_smooth (k : ℕ) : ContDiff ℝ k (fun t : ℝ => profile f t) :=
  contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun j _ => (hf.differentiable j).continuous, fun j _ => hf.differentiable j⟩

private theorem profile_norm (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ => profile f t) x‖ ≤
      (k.factorial * 4 / rad^k * M) * (1+x^2)⁻¹ := by
  have hB (z : ℂ) (hz : z ∈ sphere (x : ℂ) rad) :
      ‖profile f z‖ ≤ 4 * M / (1+x^2) := by
    obtain ⟨hin, hw⟩ := in_disk (sphere_subset_closedBall hz)
    rw [profile, norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (one_add_sq_ne hin)) (by positivity)]
    calc
      _ ≤ M * (4 * ‖1 + (↑(2*π : ℝ) * z)^2‖) :=
        mul_le_mul (hf.bound _ hin) hw (by positivity) hf.nonneg
      _ = _ := by ring
  rw [hf.real_deriv]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k rad_pos
    (hf.profile_diff.diffContOnCl_ball fun _ hz => (in_disk hz).1) hB).trans_eq ?_
  ring

theorem profile_integrable (k : ℕ) :
    Integrable (iteratedDeriv k (fun t : ℝ => profile f t)) :=
  (integrable_inv_one_add_sq.const_mul (k.factorial * 4 / rad^k * M)).mono'
    (hf.differentiable k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (hf.profile_norm k))

private theorem integral_deriv (k : ℕ) :
    (∫ x, ‖iteratedDeriv k (fun t : ℝ => profile f t) x‖) ≤ (k.factorial * 4 / rad^k * M) * π := by
  refine (integral_mono (hf.profile_integrable k).norm
    (integrable_inv_one_add_sq.const_mul _) (hf.profile_norm k)).trans_eq ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

end BoundedStrip

/-- A uniform Fourier decay estimate with the ten derivatives used for the
pair estimate. -/
theorem fourier_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : ℂ → ℂ} {M : ℝ}, BoundedStrip f M → ∀ t : ℝ,
      (1 + |t|^10) * ‖𝓕 (fun x : ℝ => profile f x) t‖ ≤ B * M := by
  refine ⟨4*π + ((2*π)^10)⁻¹ * ((10:ℕ).factorial * 4 / rad^10 * π), ?_, ?_⟩
  · have := rad_pos
    positivity
  intro f M hf t
  have h₀ := hf.integral_deriv 0
  rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, div_one] at h₀
  refine (Real.one_add_pow_mul_norm_fourier_le (hf.profile_smooth 10)
    (fun k _ => hf.profile_integrable k) t).trans ?_
  refine (add_le_add h₀ (mul_le_mul_of_nonneg_left (hf.integral_deriv 10)
    (by positivity : 0 ≤ ((2*π)^10)⁻¹))).trans_eq ?_
  ring

end TFIMCKG.CDL
