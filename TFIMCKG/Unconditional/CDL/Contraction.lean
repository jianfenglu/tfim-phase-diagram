module
public import TFIMCKG.Unconditional.CDL.Kernel

/-! # Dimension-free contraction of the two spectral sums

Apply the scalar Fourier estimate to each pair of trial eigenvalues. Then
sum the paired products by Cauchy–Schwarz at fixed clocks, before integrating.
In particular the size of the index set never enters the constant. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open MeasureTheory

variable {I J : Type} [Fintype I] [Fintype J]

/-- Euclidean norm of a family of coordinates, filtered in the frequency
index with the same clock. -/
def signalNorm (ω : J → ℝ) (b : I → J → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt (∑ i, ‖clockSum ω (b i) t‖^2)

def signalIntegral (ω : J → ℝ) (b : I → J → ℂ) : ℝ :=
  ∫ t, entropyPairWeight 4 t * signalNorm ω b t

private theorem signal_integrable (ω : J → ℝ) (b : I → J → ℂ) :
    Integrable (fun t => entropyPairWeight 4 t * signalNorm ω b t) := by
  have hc : Continuous (signalNorm ω b) :=
    (continuous_finsetSum _ fun i _ => (clockSum_continuous ω (b i)).norm.pow 2).sqrt
  let R := Real.sqrt (∑ i, (∑ j, ‖1+(ω j:ℂ)^2‖ * ‖b i j‖)^2)
  have hB (t) : signalNorm ω b t ≤ R :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_clockSum_le ω (b i) t) 2)
  refine (weight_integrable.mul_const R).mono'
    (weight_integrable.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg t)
    (show 0 ≤ signalNorm ω b t from Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hB t) (weight_nonneg t)

theorem paired_integral_le (ω : J → ℝ) (b c : I → J → ℂ) :
    ∑ i, clockIntegral ω (b i) * clockIntegral ω (c i) ≤
      signalIntegral ω b * signalIntegral ω c := by
  refine entropy_integrated_pair_bound
    (fun i t => entropyPairWeight 4 t * ‖clockSum ω (b i) t‖)
    (fun i t => entropyPairWeight 4 t * ‖clockSum ω (c i) t‖)
    _ _ (fun _ => clockSum_integrable ..) (fun _ => clockSum_integrable ..)
    (signal_integrable ω b) (signal_integrable ω c) ?_
  intro t u
  calc
    _ = (entropyPairWeight 4 t * entropyPairWeight 4 u) *
        ∑ i, ‖clockSum ω (b i) t‖ * ‖clockSum ω (c i) u‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (entropyPairWeight 4 t * entropyPairWeight 4 u) *
        (signalNorm ω b t * signalNorm ω c u) := by
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
        (mul_nonneg (weight_nonneg t) (weight_nonneg u))
    _ = _ := by ring

/-- Multiply a trial-basis coefficient by its weighted commutator factor. -/
def gradientCoeffs (ω : J → ℝ) (x y : I → ℝ) (b : I → J → ℂ) (i : I) (p : J) :=
  gradient (ω p) (x i) (y i) * b i p

/-- The scalar content of the one-pair estimate. Both frequency sums range
over the same arbitrary finite set, with repetitions of frequencies allowed. -/
theorem contraction :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {I J : Type} [Fintype I] [Fintype J]
      (ω : J → ℝ) (x y : I → ℝ) (b c : I → J → ℂ),
      ‖∑ i, ∑ p, ∑ q, logKernel (Real.log (x i) - Real.log (y i)) (x i) (y i)
          (ω p) (ω q) * b i p * c i q‖ ≤
        K * signalIntegral ω (gradientCoeffs ω x y b) * signalIntegral ω (gradientCoeffs ω y x c) := by
  obtain ⟨B,hB,h⟩ := strip_pair_bound
  obtain ⟨M,hM,hf⟩ := kernel_factorization
  refine ⟨B*M, mul_nonneg hB hM, ?_⟩
  intro I J _ _ ω x y b c
  let u := gradientCoeffs ω x y b
  let v := gradientCoeffs ω y x c
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc (B*M)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (paired_integral_le ω u v) (mul_nonneg hB hM))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨F, h₁, h₂, he⟩ := hf (x i) (y i)
  rw [← mul_assoc]
  refine le_trans (le_of_eq ?_) (h h₁ h₂ ω ω (u i) (v i))
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [he]
  unfold u v gradientCoeffs
  ring

end TFIMCKG.CDL
