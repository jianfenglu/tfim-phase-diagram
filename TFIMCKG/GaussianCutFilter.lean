module
public import TFIMCKG.GaussianCutHS
public import TFIMCKG.GaussianOperatorGain
public import TFIMCKG.RealTimeCut

/-! Transfer from real-time cut locality to the actual Gaussian Fourier jumps. -/

@[expose] public noncomputable section

namespace TFIMCKG
open MeasureTheory
open scoped Matrix BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

section
open scoped Matrix.Norms.Operator

/-- Use the spectral norm on the integral in the project's original Bochner
model, by passing through the Euclidean-space operator representation. -/
private def cutSpectralEmbedding :
    Matrix n n ℂ →L[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  Matrix.toEuclideanCLM.toAlgEquiv.toLinearMap.toContinuousLinearMap

private abbrev cutSpectralNorm (X : Matrix n n ℂ) : ℝ := ‖cutSpectralEmbedding X‖

private theorem cut_spectral_integral_le
    (f : ℝ → Matrix n n ℂ) (g : ℝ → ℝ)
    (hf : gaussianBochnerIntegrable f) (hg : Integrable g)
    (h : ∀ t, cutSpectralNorm (f t) ≤ g t) :
    cutSpectralNorm (∫ t : ℝ, f t) ≤ ∫ t : ℝ, g t := by
  let T := (cutSpectralEmbedding (n := n)).restrictScalars ℝ
  change ‖T (∫ t : ℝ, f t)‖ ≤ _
  have he : (∫ t : ℝ, T (f t)) = T (∫ t : ℝ, f t) :=
    T.integral_comp_comm (φ := f) hf
  rw [← he]
  exact norm_integral_le_of_norm_le hg (ae_of_all _ h)

private def cutFilterKernel (z t : ℝ) : ℂ :=
  (gaussianNormalization : ℂ) *
    Complex.exp (-((t : ℂ)^2) - Complex.I * (z : ℂ) * (t : ℂ))

private theorem norm_cutFilterKernel (z t : ℝ) :
    ‖cutFilterKernel z t‖ = ‖(gaussianNormalization : ℂ)‖ * Real.exp (-t^2) := by
  rw [cutFilterKernel, norm_mul, Complex.norm_exp]
  congr 2
  simp [pow_two, Complex.mul_re, Complex.mul_im]

private theorem heisenbergTime_add_cut {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (v t : ℝ) :
    heisenbergTime Q (heisenbergTime Q S t) v = heisenbergTime Q S (v+t) := by
  simp only [heisenbergTime_eq_bohrMultiplier hQ, bohrMultiplier_comp]
  congr 1
  funext ω
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem integrable_cutFilteredTime {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (z v : ℝ) :
    gaussianBochnerIntegrable (fun t : ℝ => cutFilterKernel z t • heisenbergTime Q S (v+t)) := by
  -- Norm equivalence is only used to show integrability, not to price the estimate.
  let T := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap.toContinuousLinearMap
  let f (t : ℝ) := cutFilterKernel z t • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (heisenbergTime Q S (v+t))
  have hfn (t : ℝ) : ‖f t‖ = (‖(gaussianNormalization : ℂ)‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) S‖) *
      Real.exp (-t^2) := by
    simp only [f, norm_smul, norm_cutFilterKernel]
    have he : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (heisenbergTime Q S (v+t))‖ =
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) S‖ := norm_heisenbergTime_spectral Q S hQ (v+t)
    rw [he]
    ring
  have hi : gaussianBochnerIntegrable f := by
    have hg := (integrable_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num)).const_mul
      (‖(gaussianNormalization : ℂ)‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) S‖)
    apply hg.mono'
    · dsimp [f, cutFilterKernel]
      have hc : Continuous (fun t : ℝ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (heisenbergTime Q S (v+t))) := by
        change Continuous (fun t : ℝ => cutSpectralEmbedding (heisenbergTime Q S (v+t)))
        exact cutSpectralEmbedding.continuous.comp (by unfold heisenbergTime; fun_prop)
      exact ((by unfold cutFilterKernel; fun_prop : Continuous (cutFilterKernel z)).smul hc).aestronglyMeasurable
    · filter_upwards with t
      rw [hfn]
      simp
  have hT := (T.restrictScalars ℝ).integrable_comp hi
  exact hT.congr (ae_of_all _ fun t => by
    change (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (f t) = _
    simp [f, map_smul])

private theorem shifted_gaussianJump_time {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (z v : ℝ) :
    heisenbergTime Q (gaussianJump Q S z) v =
      ∫ t : ℝ, cutFilterKernel z t • heisenbergTime Q S (v+t) := by
  let L : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    (LinearMap.mulLeftRight ℂ (NormedSpace.exp ((Complex.I * (v : ℂ)) • Q),
      NormedSpace.exp ((-Complex.I * (v : ℂ)) • Q))).toContinuousLinearMap
  let f (t : ℝ) := cutFilterKernel z t • heisenbergTime Q S t
  have hi : gaussianBochnerIntegrable f := by
    simpa only [f, zero_add] using integrable_cutFilteredTime hQ S z 0
  change L (∫ t : ℝ, f t) = _
  have he : (∫ t : ℝ, L (f t)) = L (∫ t : ℝ, f t) :=
    (L.restrictScalars ℝ).integral_comp_comm (φ := f) hi
  rw [← he]
  apply integral_congr_ae
  filter_upwards with t
  rw [show f t = cutFilterKernel z t • heisenbergTime Q S t from rfl, map_smul]
  exact congrArg ((cutFilterKernel z t) • ·) (heisenbergTime_add_cut hQ S v t)
private theorem gaussianFiltered_spectral_bound
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S : Matrix n n ℂ) (v z : ℝ) :
    cutSpectralNorm (heisenbergTime Q (gaussianJump Q S z) v) ≤
      (‖(gaussianNormalization : ℂ)‖ * cutSpectralNorm S) * ∫ t : ℝ, Real.exp (-t^2) := by
  rw [shifted_gaussianJump_time hQ]
  let f (t : ℝ) := cutFilterKernel z t • heisenbergTime Q S (v+t)
  let g (t : ℝ) := (‖(gaussianNormalization : ℂ)‖ * cutSpectralNorm S) * Real.exp (-t^2)
  have hg : Integrable g := by
    have hi := (integrable_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num)).const_mul
      (‖(gaussianNormalization : ℂ)‖ * cutSpectralNorm S)
    simpa [g] using hi
  rw [← integral_const_mul]
  apply cut_spectral_integral_le f g (integrable_cutFilteredTime hQ S z v) hg
  intro t
  have he : cutSpectralNorm (heisenbergTime Q S (v+t)) = cutSpectralNorm S :=
    norm_heisenbergTime_spectral Q S hQ (v+t)
  change ‖cutSpectralEmbedding (cutFilterKernel z t • heisenbergTime Q S (v+t))‖ ≤ g t
  rw [map_smul, norm_smul, norm_cutFilterKernel]
  change (‖(gaussianNormalization : ℂ)‖ * Real.exp (-t^2)) *
    cutSpectralNorm (heisenbergTime Q S (v+t)) ≤ g t
  rw [he]
  dsimp [g]
  nlinarith

private theorem gaussianFiltered_difference_spectral_bound
    {Q K : Matrix n n ℂ} (hQ : Q.IsHermitian) (hK : K.IsHermitian)
    (S : Matrix n n ℂ) {D x ν : ℝ} (hD : 0 ≤ D) (hν : 0 ≤ ν)
    (hcut : ∀ u, cutSpectralNorm (heisenbergTime Q S u - heisenbergTime K S u) ≤
      D * min 1 (Real.exp (-x + ν * |u|))) (v z : ℝ) :
    cutSpectralNorm (heisenbergTime Q (gaussianJump Q S z) v -
      heisenbergTime K (gaussianJump K S z) v) ≤
        (‖(gaussianNormalization : ℂ)‖ * D *
            ∫ t : ℝ, Real.exp (-t^2) * Real.exp (ν * |t|)) *
          min 1 (Real.exp (-x + ν * |v|)) := by
  let f (t : ℝ) := cutFilterKernel z t • heisenbergTime Q S (v+t)
  let g (t : ℝ) := cutFilterKernel z t • heisenbergTime K S (v+t)
  let b (t : ℝ) := (‖(gaussianNormalization : ℂ)‖ * D) *
    (Real.exp (-t^2) * Real.exp (ν * |t|)) * min 1 (Real.exp (-x + ν * |v|))
  have hb : Integrable b := ((integrable_cutGaussianMoment ν).const_mul _).mul_const _
  have hf : gaussianBochnerIntegrable f := integrable_cutFilteredTime hQ S z v
  have hg : gaussianBochnerIntegrable g := integrable_cutFilteredTime hK S z v
  rw [shifted_gaussianJump_time hQ, shifted_gaussianJump_time hK]
  have he : (∫ t : ℝ, f t - g t) = (∫ t : ℝ, f t) - (∫ t : ℝ, g t) :=
    integral_sub hf hg
  change cutSpectralNorm ((∫ t : ℝ, f t) - (∫ t : ℝ, g t)) ≤ _
  rw [← he]
  have hb' : (∫ t : ℝ, b t) =
    (‖(gaussianNormalization : ℂ)‖ * D *
      ∫ t : ℝ, Real.exp (-t^2) * Real.exp (ν * |t|)) * min 1 (Real.exp (-x + ν * |v|)) := by
    dsimp [b]
    rw [integral_mul_const, integral_const_mul]
  rw [← hb']
  apply cut_spectral_integral_le (fun t => f t - g t) b (hf.sub hg) hb
  intro t
  have hd : cutSpectralNorm (heisenbergTime Q S (v+t) - heisenbergTime K S (v+t)) ≤
      (D * Real.exp (ν * |t|)) * min 1 (Real.exp (-x + ν * |v|)) := by
    have hh := mul_le_mul_of_nonneg_left (cut_min_exp_add_le x ν v t hν) hD
    rw [← mul_assoc] at hh
    exact (hcut (v+t)).trans hh
  have heq : f t - g t = cutFilterKernel z t •
      (heisenbergTime Q S (v+t) - heisenbergTime K S (v+t)) := by
    simp only [f, g, smul_sub]
  rw [heq]
  change ‖cutSpectralEmbedding (cutFilterKernel z t •
    (heisenbergTime Q S (v+t) - heisenbergTime K S (v+t)))‖ ≤ b t
  rw [map_smul, norm_smul, norm_cutFilterKernel]
  calc
    _ ≤ (‖(gaussianNormalization : ℂ)‖ * Real.exp (-t^2)) *
        ((D * Real.exp (ν * |t|)) * min 1 (Real.exp (-x + ν * |v|))) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    _ = _ := by dsimp [b]; ring
end

section
open scoped Matrix.Norms.L2Operator

/-- Transfer a uniform spectral real-time cut estimate to the exact
Gaussian Fourier endpoints before any Hilbert–Schmidt comparison. -/
theorem gaussianFiltered_cut_bounds
    {Q K : Matrix n n ℂ} (hQ : Q.IsHermitian) (hK : K.IsHermitian)
    (S : Matrix n n ℂ) {D x ν : ℝ} (hD : 0 ≤ D) (hν : 0 ≤ ν)
    (hcut : ∀ u, ‖heisenbergTime Q S u - heisenbergTime K S u‖ ≤
      D * min 1 (Real.exp (-x + ν * |u|))) :
    let B := (‖(gaussianNormalization : ℂ)‖ * ‖S‖) * ∫ t : ℝ, Real.exp (-t^2)
    let C := ‖(gaussianNormalization : ℂ)‖ * D *
      ∫ t : ℝ, Real.exp (-t^2) * Real.exp (ν * |t|)
    0 ≤ B ∧ 0 ≤ C ∧
      (∀ v z, ‖heisenbergTime Q (gaussianJump Q S z) v‖ ≤ B) ∧
      (∀ v z, ‖heisenbergTime K (gaussianJump K S z) v‖ ≤ B) ∧
      (∀ v z, ‖heisenbergTime Q (gaussianJump Q S z) v -
        heisenbergTime K (gaussianJump K S z) v‖ ≤ C * min 1 (Real.exp (-x + ν * |v|))) := by
  intro B C
  refine ⟨?_, ?_, gaussianFiltered_spectral_bound hQ S, gaussianFiltered_spectral_bound hK S,
    gaussianFiltered_difference_spectral_bound hQ hK S hD hν hcut⟩
  · exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (integral_nonneg fun _ => (Real.exp_pos _).le)
  · exact mul_nonneg (mul_nonneg (norm_nonneg _) hD)
      (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
/-- Volume-independent Gaussian cut lift: a real-time Lieb–Robinson input
for the single proposal yields exponential locality of the literal positive
Gaussian parent form. For a family of cuts, the coefficient depends on
the proposal norm and the fixed dynamical constants, not the matrix size. -/
theorem gaussianParent_cut_of_realTime [Nonempty n]
    {Q K : Matrix n n ℂ} (hQ : Q.IsHermitian) (hK : K.IsHermitian)
    (S Y : Matrix n n ℂ) {D x ν : ℝ} (hD : 0 ≤ D) (hν : 0 ≤ ν)
    (hcut : ∀ u, ‖heisenbergTime Q S u - heisenbergTime K S u‖ ≤
      D * min 1 (Real.exp (-x + ν * |u|))) :
    let θ := Real.pi / (Real.pi + ν)
    let B := (‖(gaussianNormalization : ℂ)‖ * ‖S‖) * ∫ t : ℝ, Real.exp (-t^2)
    let C := ‖(gaussianNormalization : ℂ)‖ * D *
      ∫ t : ℝ, Real.exp (-t^2) * Real.exp (ν * |t|)
    (0 < θ) ∧
    |gaussianParentProposalForm Q S Y - gaussianParentProposalForm K S Y| ≤
      (2 * B * C * gaussianHSNormSq Y) *
        (∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) *
        ((∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi - θ * ν) * |v|)) *
          Real.exp (-θ * x)) := by
  intro θ B C
  have hden : 0 < Real.pi + ν := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hp : 0 < θ := div_pos Real.pi_pos hden
  have hle : θ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hvel : θ * ν < 2 * Real.pi := by
    change Real.pi / (Real.pi + ν) * ν < _
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hν]
  obtain ⟨hB, hC, h1, h2, hδ⟩ := gaussianFiltered_cut_bounds hQ hK S hD hν hcut
  refine ⟨hp, ?_⟩
  rw [← cutHSNorm_sq]
  exact gaussianParentProposalForm_cut_of_filtered_bound hQ hK S Y hB hC hp.le hle hvel h1 h2 hδ
end

end TFIMCKG
