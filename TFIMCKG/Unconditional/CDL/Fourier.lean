module
public import TFIMCKG.Unconditional.CDL.Cauchy
public import TFIMCKG.EntropyPairSummation
public import TFIMCKG.ExteriorClockFiniteModes
public import Mathlib.Analysis.Fourier.Inversion

/-! # Filtered finite sums

The one-dimensional Fourier estimate can be applied successively to the
two scalar arguments. Only finite sums and ordinary one-variable integrals
occur in the resulting bound. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open MeasureTheory Real
open scoped FourierTransform

theorem weight_nonneg (t : ℝ) : 0 ≤ entropyPairWeight 4 t := by
  unfold entropyPairWeight
  positivity

theorem weight_integrable : Integrable (entropyPairWeight 4) := by
  have h : Continuous (entropyPairWeight 4) := by
    unfold entropyPairWeight
    fun_prop (disch := first | positivity | (intro x; positivity))
  refine integrable_inv_one_add_sq.mono' h.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (weight_nonneg t), entropyPairWeight]
  exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by simp [sq_nonneg])) (by decide)

private theorem weight_decay (t : ℝ) :
    (1+t^2)^5 ≤ 32 * (1+|t|^10) := by
  rcases le_total (t^2) 1 with h | h
  · have hh : 1+t^2 ≤ 2 := by linarith
    linarith only [pow_le_pow_left₀ (by positivity) hh 5, pow_nonneg (abs_nonneg t) 10]
  · have hh : 1+t^2 ≤ 2 * t^2 := by linarith
    rw [show |t|^10 = (t^2)^5 by rw [← sq_abs t, ← pow_mul]]
    have hh' := pow_le_pow_left₀ (by positivity) hh 5
    rw [mul_pow] at hh'
    linarith only [hh']

/-- The frequency multiplier for one modularly filtered endpoint. -/
def clockFactor (a t : ℝ) : ℂ := (1 + (a:ℂ)^2) * exteriorClockMode a t

theorem clockFactor_continuous (a : ℝ) : Continuous (clockFactor a) := by
  unfold clockFactor exteriorClockMode
  fun_prop

theorem norm_clockFactor (a t : ℝ) : ‖clockFactor a t‖ = ‖1 + (a:ℂ)^2‖ := by
  rw [clockFactor, norm_mul, exterior_clock_mode_norm, mul_one]

private theorem inversion {f : ℂ → ℂ} {M : ℝ} (hf : BoundedStrip f M)
    (hk : Integrable (𝓕 (fun x : ℝ => profile f x))) (a : ℝ) :
    ∫ t, 𝓕 (fun x : ℝ => profile f x) t * clockFactor a t = f a := by
  let g := fun x : ℝ => profile f x
  have hg : Integrable g := by simpa [g] using hf.profile_integrable 0
  have hc : Continuous g := (hf.profile_smooth 0).continuous
  have hi := hg.fourierInv_fourier_eq hk (hc.continuousAt (x := a / (2*π)))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hi
  have hscale : ↑(2*π : ℝ) * (↑(a / (2*π) : ℝ) : ℂ) = ↑a := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
  have ha : g (a / (2*π)) = f a / (1 + (a:ℂ)^2) := by
    unfold g profile
    rw [hscale]
  have he (t : ℝ) :
      Complex.exp (↑(-2*π*t * -(a / (2*π))) * Complex.I) = exteriorClockMode a t := by
    rw [show -2*π*t * -(a / (2*π)) = t*a by field_simp]
    unfold exteriorClockMode
    rw [Complex.ofReal_mul]
    congr 1
    ring
  simp only [ha, he, smul_eq_mul] at hi
  calc
    _ = (1 + (a:ℂ)^2) * ∫ t, exteriorClockMode a t * 𝓕 g t := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by unfold clockFactor g; ring
    _ = _ := by rw [hi, mul_div_cancel₀ _ (one_add_sq_ne (mem_strip_real a))]

private theorem fourier_representation :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : ℂ → ℂ} {M : ℝ}, BoundedStrip f M →
      ∃ k : ℝ → ℂ, Continuous k ∧ Integrable k ∧
      (∀ t, ‖k t‖ ≤ B * M * entropyPairWeight 4 t) ∧
      ∀ a : ℝ, (∫ t, k t * clockFactor a t) = f a := by
  obtain ⟨C, hC, h⟩ := fourier_bound
  refine ⟨32*C, by positivity, ?_⟩
  intro f M hf
  let g := fun x : ℝ => profile f x
  have hg : Integrable g := by simpa [g] using hf.profile_integrable 0
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hb (t : ℝ) : ‖𝓕 g t‖ ≤ 32*C * M * entropyPairWeight 4 t := by
    unfold entropyPairWeight
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    change ‖𝓕 g t‖ * (1+t^2)^5 ≤ _
    calc
      _ ≤ ‖𝓕 g t‖ * (32 * (1+|t|^10)) :=
        mul_le_mul_of_nonneg_left (weight_decay t) (norm_nonneg _)
      _ = 32 * ((1+|t|^10) * ‖𝓕 g t‖) := by ring
      _ ≤ 32 * (C*M) := mul_le_mul_of_nonneg_left (h hf t) (by norm_num)
      _ = _ := by ring
  have hk : Integrable (𝓕 g) :=
    (weight_integrable.const_mul _).mono' hc.aestronglyMeasurable (ae_of_all _ hb)
  exact ⟨_, hc, hk, hb, inversion hf hk⟩

variable {ι : Type} [Fintype ι]

/-- Scalar coordinate of a filtered sum in an arbitrary fixed basis. -/
def clockSum (ω : ι → ℝ) (b : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i, clockFactor (ω i) t * b i

theorem clockSum_continuous (ω : ι → ℝ) (b : ι → ℂ) : Continuous (clockSum ω b) :=
  continuous_finsetSum _ fun _ _ => (clockFactor_continuous _).mul continuous_const

theorem norm_clockSum_le (ω : ι → ℝ) (b : ι → ℂ) (t : ℝ) :
    ‖clockSum ω b t‖ ≤ ∑ i, ‖1 + (ω i:ℂ)^2‖ * ‖b i‖ := by
  apply (norm_sum_le _ _).trans_eq
  simp only [norm_mul, norm_clockFactor]

theorem clockSum_integrable (ω : ι → ℝ) (b : ι → ℂ) :
    Integrable (fun t => entropyPairWeight 4 t * ‖clockSum ω b t‖) := by
  have h := (clockSum_continuous ω b).norm.aestronglyMeasurable (μ := volume)
  refine (weight_integrable.mul_const (∑ i, ‖1 + (ω i:ℂ)^2‖ * ‖b i‖)).mono'
    (weight_integrable.aestronglyMeasurable.mul h) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg t) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_clockSum_le ω b t) (weight_nonneg t)

def clockIntegral (ω : ι → ℝ) (b : ι → ℂ) : ℝ :=
  ∫ t, entropyPairWeight 4 t * ‖clockSum ω b t‖

theorem clockIntegral_nonneg (ω : ι → ℝ) (b : ι → ℂ) : 0 ≤ clockIntegral ω b :=
  integral_nonneg fun t => mul_nonneg (weight_nonneg t) (norm_nonneg _)

private theorem sum_integral {k : ℝ → ℂ} (hc : Continuous k) (hk : Integrable k)
    (ω : ι → ℝ) (b : ι → ℂ) :
    (∑ i, (∫ t, k t * clockFactor (ω i) t) * b i) = ∫ t, k t * clockSum ω b t := by
  have hi (i : ι) : Integrable (fun t => k t * clockFactor (ω i) t) := by
    apply (hk.norm.mul_const ‖1 + (ω i:ℂ)^2‖).mono'
      (hc.mul (clockFactor_continuous _)).aestronglyMeasurable
    exact ae_of_all _ fun t => by rw [Pi.mul_apply, norm_mul, norm_clockFactor]
  simp only [clockSum, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).mul_const (b i))]
  simp only [integral_mul_const]

private theorem strip_sum_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : ℂ → ℂ} {M : ℝ}, BoundedStrip f M →
      ∀ {ι : Type} [Fintype ι] (ω : ι → ℝ) (b : ι → ℂ),
        ‖∑ i, f (ω i) * b i‖ ≤ B * M * clockIntegral ω b := by
  obtain ⟨B, hB, hb⟩ := fourier_representation
  refine ⟨B, hB, ?_⟩
  intro f M hf ι _ ω b
  obtain ⟨k, hc, hk, hnorm, hrec⟩ := hb hf
  simp_rw [← hrec]
  rw [sum_integral hc hk, clockIntegral, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((clockSum_integrable ω b).const_mul _)
  refine ae_of_all _ fun t => ?_
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hnorm t) (norm_nonneg _)

/-- Two bounded analytic frequency variables give a product of the scalar
endpoint integrals with a uniform constant. -/
theorem strip_pair_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {F : ℂ → ℂ → ℂ} {M : ℝ},
      (∀ z ∈ strip 1, BoundedStrip (F z) M) →
      (∀ w ∈ strip 1, BoundedStrip (fun z => F z w) M) →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (ω : ι → ℝ) (ν : κ → ℝ)
        (b : ι → ℂ) (c : κ → ℂ),
      ‖∑ i, ∑ j, F (ω i) (ν j) * b i * c j‖ ≤ B * M * clockIntegral ω b * clockIntegral ν c := by
  obtain ⟨B, hB, h⟩ := strip_sum_bound
  refine ⟨B*B, by positivity, ?_⟩
  intro F M hf hg ι κ _ _ ω ν b c
  let g (z : ℂ) := ∑ j, F z (ν j) * c j
  have hg' : BoundedStrip g (B * M * clockIntegral ν c) := by
    refine ⟨mul_nonneg (mul_nonneg hB (hf 0 (by simp [strip])).nonneg)
      (clockIntegral_nonneg ν c), ?_, fun z hz => h (hf z hz) ν c⟩
    exact DifferentiableOn.fun_sum (fun j _ =>
      (hg (ν j) (mem_strip_real _)).diff.mul_const (c j))
  refine le_trans (le_of_eq ?_) ((h hg' ω b).trans_eq (by ring))
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end TFIMCKG.CDL
