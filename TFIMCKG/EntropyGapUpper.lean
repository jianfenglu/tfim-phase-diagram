module

public import TFIMCKG.EntropyGapMode

/-! # All-input MLSI rate is at most twice the exact Gaussian CKG gap

An exposed state eigenmode gives a faithful trajectory whose squared
Hilbert–Schmidt distance decays exactly at rate twice its eigenvalue.
Klein's quantitative bound then excludes faster Umegaki entropy contraction
even when the prefactor depends on the initial state. This avoids any
unproved second-order matrix logarithm expansion.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

private theorem two_rate_comparison (α δ Z D : ℝ) (hZ : 0 < Z) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 ≤ t → Real.exp (-δ*t)^2 * Z ≤ 4*(Real.exp (-α*t)*D)) :
    α ≤ 2*δ := by
  by_contra! hh
  let d := α-2*δ
  have hd : 0 < d := by dsimp [d]; linarith
  let t := (4*D+Z)/(Z*d)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h1 := mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos (α*t)).le
  have hl : Real.exp (α*t)*(Real.exp (-δ*t)^2*Z) = Real.exp (d*t)*Z := by
    rw [← mul_assoc, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 2
    dsimp [d]; ring
  have hr : Real.exp (α*t)*(4*(Real.exp (-α*t)*D)) = 4*D := by
    calc
      _ = 4*((Real.exp (α*t)*Real.exp (-α*t))*D) := by ring
      _ = _ := by rw [← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero, one_mul]
  rw [hl, hr] at h1
  have h2 := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (d*t)) hZ.le).trans h1
  have hEq : (d*t)*Z = 4*D+Z := by dsimp [t]; field_simp
  linarith only [hZ,hEq,h2]

/-- A pointwise faithful-state MLSI for the literal CKG generator cannot have
rate larger than twice any nonzero negative doubled eigenvalue. -/
theorem gaussian_MLSI_rate_le_two_mul_eigenvalue {n ι : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ)
    (hp : ∀ i, (p i).IsHermitian) (δ α : ℝ) (hδ : 0 < δ)
    (he : Module.End.HasEigenvalue (gaussianVectorGenerator hQ p) ((-δ : ℝ) : ℂ))
    (hMLSI : ∀ η : FaithfulDensityMatrix n,
      α * umegakiEntropy η (gibbsDensity Q hQ) ≤ gaussianEntropyProduction hQ p η) :
    α ≤ 2*δ := by
  obtain ⟨B,hB0,hTr,hEig,hPos⟩ := exists_faithful_Gaussian_state_eigensegment hQ p hp δ hδ he
  let σ := gibbsDensity Q hQ
  let s := fun t : ℝ => Real.exp (-δ*(max t 0))
  let ρ : ℝ → FaithfulDensityMatrix n := fun t =>
    ⟨σ.matrix + s t • B, by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      apply hPos _ (Real.exp_pos _).le
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ _)),
      by rw [Matrix.trace_add, Matrix.trace_smul, hTr, smul_zero, add_zero, σ.trace_one]⟩
  have hs (t : ℝ) (ht : 0 ≤ t) : s t = Real.exp (-δ*t) := by simp [s, max_eq_left ht]
  have hρ (t : ℝ) (ht : 0 ≤ t) : (ρ t).matrix = σ.matrix + Real.exp (-δ*t) • B := by
    change σ.matrix + s t • B = _
    rw [hs t ht]
  have hFlow (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : HasDerivWithinAt (fun t => (ρ t).matrix)
      (gaussianGenerator hQ p (ρ x).matrix) (Ici 0) x := by
    have hlin : HasDerivAt (fun t : ℝ => -δ*t) (-δ) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-δ)
    have hcorr := (((Real.hasDerivAt_exp _).comp x hlin).smul_const B).const_add σ.matrix
    have hσ : gaussianGenerator hQ p σ.matrix = 0 := gaussianGenerator_gibbsState_eq_zero hQ p hp
    have hGen : gaussianGenerator hQ p (ρ x).matrix = (Real.exp (-δ*x)*(-δ)) • B := by
      rw [hρ _ hx, RCLike.real_smul_eq_coe_smul (K := ℂ), gaussianGenerator_add,
        gaussianGenerator_smul, hσ, zero_add, hEig,
        smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      congr 1
      exact (Complex.ofReal_mul _ _).symm
    rw [hGen]
    exact hcorr.hasDerivWithinAt.congr_of_mem (fun t ht => hρ t ht) hx
  let V := gaussianVectorizeEquiv n
  have hVB : V B ≠ 0 := (map_ne_zero_iff V V.injective).mpr hB0
  apply two_rate_comparison α δ (‖V B‖^2) (umegakiEntropy (ρ 0) σ)
    (sq_pos_of_pos (norm_pos_iff.mpr hVB)) (umegakiEntropy_nonneg _ _)
  intro t ht
  have hEn := gaussian_umegakiEntropy_exp_decay hQ p hMLSI hFlow ht
  have hSq := umegakiEntropy_HS_sq_lower (ρ t) σ
  rw [hρ t ht, add_sub_cancel_left, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, norm_smul,
    RCLike.norm_ofReal, abs_of_nonneg (Real.exp_pos _).le, mul_pow] at hSq
  exact hSq.trans (mul_le_mul_of_nonneg_left hEn (by norm_num))

/-- Manuscript §4.2: exact finite-box MLSI upper bound in the source
normalization, without any locality or thermodynamic hypotheses. -/
theorem tfimGaussian_MLSI_rate_le_two_mul_KMSGap (L : ℕ) (b : Boundary) (K g α : ℝ)
    (hL : 0 < L) (hMLSI : ∀ η : FaithfulDensityMatrix (SpinConfig (Site L)),
      α * umegakiEntropy η (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) η) :
    α ≤ 2*tfimGaussianKMSGap L b K g := by
  obtain ⟨hδ, he, _, _⟩ := tfimGaussianKMSGap_characterization L b K g hL
  exact gaussian_MLSI_rate_le_two_mul_eigenvalue (hamiltonian_isHermitian L b K g)
    (pauliProposals L) (pauliProposals_isHermitian L) _ α hδ he hMLSI
end TFIMCKG
