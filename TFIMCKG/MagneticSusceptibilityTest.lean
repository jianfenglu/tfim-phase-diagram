module
public import TFIMCKG.QuantumMagneticSusceptibility
public import TFIMCKG.MagneticGapTest
public import TFIMCKG.EntropyGapUpper

/-! # Finite-volume Gaussian CKG susceptibility bound
Lemma 5.1 uses the actual equilibrium Duhamel correlation rather than a
surrogate equal-time susceptibility. All constants below are independent of
the square size and the choice between free and periodic geometries.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators

/-- Average quantum susceptibility in the normalization of §5. -/
def tfimAveragedSusceptibility (L : ℕ) (b : Boundary) (K g : ℝ) : ℝ :=
  duhamelMagneticMoment (gibbsDensity _ (hamiltonian_isHermitian L b K g)) (totalMagnetization (Site L)) /
    (L:ℝ)^2

private theorem tfim_totalMagnetization_ne_zero {L : ℕ} (hL : 0 < L) :
    totalMagnetization (Site L) ≠ 0 := by
  intro h
  let up : SpinConfig (Site L) := fun _ => true
  have he := congrArg (fun M : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ => M up up) h
  change (∑ i : Site L, pauliZ i) up up = 0 at he
  simp only [Matrix.sum_apply,pauliZ,up,spin] at he
  simp [hL.ne'] at he

theorem tfimAveragedSusceptibility_pos (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    0 < tfimAveragedSusceptibility L b K g :=
  div_pos (duhamelMagneticMoment_pos _ totalMagnetization_isHermitian (tfim_totalMagnetization_ne_zero hL))
    (sq_pos_of_pos (Nat.cast_pos.mpr hL))

/-- The two upper estimates of manuscript Lemma 5.1, in the actual Gaussian
KMS gap and normalized quantum susceptibility. -/
theorem tfimGaussian_KMSGap_le_magnetic_susceptibility (K g : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary) (_hL : 0 < L),
    let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
    let M := totalMagnetization (Site L)
    let B := C*(L:ℝ)^2/(σ.matrix*M^2).trace.re
    tfimGaussianKMSGap L b K g ≤ B ∧ B ≤ C/tfimAveragedSusceptibility L b K g := by
  obtain ⟨C,hC,hE⟩ := tfimGaussian_KMSGap_mul_magnetic_second_moment_le K g
  refine ⟨C+1,by positivity,?_⟩
  intro L b hL σ M B
  let V := (σ.matrix*M^2).trace.re
  let D := duhamelMagneticMoment σ M
  have hm : M.IsHermitian := totalMagnetization_isHermitian
  have hD : 0 < D := duhamelMagneticMoment_pos σ hm (tfim_totalMagnetization_ne_zero hL)
  have hDV : D ≤ V := duhamelMagneticMoment_le_equalTime σ hm
  have hV := hD.trans_le hDV
  constructor
  · apply (le_div_iff₀ hV).mpr
    exact (hE L b hL).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · calc
      B ≤ (C+1)*(L:ℝ)^2/D :=
        div_le_div_of_nonneg_left (by positivity) hD hDV
      _ = (C+1)/tfimAveragedSusceptibility L b K g := by
        change _ = (C+1)/(D/(L:ℝ)^2)
        rw [div_div_eq_mul_div]

/-- A finite-box lower bound on the literal susceptibility transfers directly
to the canonical KMS gap and to every faithful-state MLSI rate of that box.
No inference from a divergent infinite-volume series is built into this statement. -/
theorem tfimGaussian_rates_le_inv_size_of_susceptibility (K g : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary), 0 < L →
      κ*(L:ℝ) ≤ tfimAveragedSusceptibility L b K g →
      tfimGaussianKMSGap L b K g ≤ C/(L:ℝ) ∧
      (∀ α : ℝ, (∀ η : FaithfulDensityMatrix (SpinConfig (Site L)),
        α * umegakiEntropy η (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
          gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) η) →
        α ≤ 2*C/(L:ℝ)) := by
  obtain ⟨A,hA,hbound⟩ := tfimGaussian_KMSGap_le_magnetic_susceptibility K g
  refine ⟨A/κ,div_pos hA hκ,?_⟩
  intro L b hL hχ
  have hb := hbound L b hL
  have hg : tfimGaussianKMSGap L b K g ≤ (A/κ)/(L:ℝ) := by
    rw [div_div]
    exact (hb.1.trans hb.2).trans (div_le_div_of_nonneg_left hA.le (mul_pos hκ (Nat.cast_pos.mpr hL)) hχ)
  refine ⟨hg,fun α hα => ?_⟩
  have h := (tfimGaussian_MLSI_rate_le_two_mul_KMSGap L b K g α hL hα).trans (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
  simpa only [mul_div_assoc] using h
end TFIMCKG
