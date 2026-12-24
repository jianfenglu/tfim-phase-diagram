module

public import TFIMCKG.GaussianBohr

/-! Integrability of the frequency integral and complex linearity of the Gaussian generator. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The scalar transition weight is integrable on the entire frequency axis. -/
theorem integrable_gaussianWeight : Integrable gaussianWeight := by
  have hi := (measurePreserving_add_right (volume : Measure ℝ) 1).integrable_comp_of_integrable
    (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num))
  convert hi using 1
  ext z
  dsimp [gaussianWeight]
  congr 1
  ring

/-- A bounded compact parametrization of the curve of Gaussian proposals. The compact
parameter is the list of Gaussian Bohr multipliers before the common scalar factor. -/
private theorem compactParam_jump {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) :
    ∃ (p : ℝ → n → n → Set.Icc (0:ℝ) 1) (R : (n → n → Set.Icc (0:ℝ) 1) → Matrix n n ℂ),
      Continuous p ∧ Continuous R ∧ ∀ z, gaussianJump Q S z = R (p z) := by
  let p (z : ℝ) (i j : n) : Set.Icc (0:ℝ) 1 :=
    ⟨Real.exp (-((hQ.eigenvalues i - hQ.eigenvalues j - z)^2)/4),
      (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))⟩
  let R (P : n → n → Set.Icc (0:ℝ) 1) : Matrix n n ℂ := ∑ i, ∑ j,
    ((gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) * ((P i j : ℝ) : ℂ)) •
      bohrEntry hQ S i j
  refine ⟨p, R, ?_, ?_, ?_⟩
  · apply continuous_pi; intro i
    apply continuous_pi; intro j
    apply Continuous.subtype_mk
    fun_prop
  · dsimp only [R]
    fun_prop
  · intro z
    rw [gaussianJump_eq_bohrMultiplier hQ, bohrMultiplier_eq_sum]

/-- All continuous functions of a finite-dimensional Hermitian Gaussian proposal are
integrable against its Gaussian frequency weight, including the rate and the dissipator. -/
theorem integrable_weighted_gaussianJump {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SecondCountableTopology V] (G : Matrix n n ℂ → V) (hG : Continuous G) :
    Integrable (fun z => gaussianWeight z • G (gaussianJump Q S z)) := by
  obtain ⟨p, R, hp, hR, heq⟩ := compactParam_jump hQ S
  obtain ⟨C,hC⟩ := (isCompact_range (hG.comp hR).norm).bddAbove
  simp_rw [heq]
  apply integrable_gaussianWeight.smul_bdd C ((hG.comp hR).comp hp).aestronglyMeasurable
  exact ae_of_all _ fun z => hC ⟨p z, rfl⟩

private def dissipator (J ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  J * ρ * Jᴴ - (1 / 2 : ℂ) • ((Jᴴ * J) * ρ + ρ * (Jᴴ * J))

omit [DecidableEq n] in
private theorem continuous_dissipator (ρ : Matrix n n ℂ) :
    Continuous fun J => dissipator J ρ := by
  unfold dissipator
  fun_prop

private theorem dissipator_add (J ρ τ : Matrix n n ℂ) :
    dissipator J (ρ + τ) = dissipator J ρ + dissipator J τ := by
  simp only [dissipator, mul_add, add_mul, add_add_add_comm ((Jᴴ * J) * ρ) ((Jᴴ * J) * τ),
    smul_add]
  abel

omit [DecidableEq n] in
private theorem dissipator_smul (c : ℂ) (J ρ : Matrix n n ℂ) :
    dissipator J (c • ρ) = c • dissipator J ρ := by
  simp only [dissipator, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    smul_comm (1 / 2 : ℂ) c, ← smul_sub]

/-- The literal integral generator is additive, with integrability established before
splitting its outer integral. -/
theorem gaussianGenerator_add {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) (ρ τ : Matrix n n ℂ) :
    gaussianGenerator hQ proposals (ρ + τ) =
      gaussianGenerator hQ proposals ρ + gaussianGenerator hQ proposals τ := by
  let H := gaussianCoherent hQ proposals
  let D (a : ι) (σ : Matrix n n ℂ) := ∫ z : ℝ,
    gaussianWeight z • dissipator (gaussianJump Q (proposals a) z) σ
  have hD (a : ι) : D a (ρ + τ) = D a ρ + D a τ := by
    dsimp only [D]
    simp_rw [dissipator_add, smul_add]
    apply integral_add
    · exact integrable_weighted_gaussianJump hQ _ _ (continuous_dissipator ρ)
    · exact integrable_weighted_gaussianJump hQ _ _ (continuous_dissipator τ)
  change (-Complex.I) • (H * (ρ + τ) - (ρ + τ) * H) + ∑ a, D a (ρ + τ) = _
  change _ = ((-Complex.I) • (H * ρ - ρ * H) + ∑ a, D a ρ) +
      ((-Complex.I) • (H * τ - τ * H) + ∑ a, D a τ)
  simp only [hD, Finset.sum_add_distrib, mul_add, add_mul, smul_sub, smul_add]
  abel

/-- The literal integral generator is homogeneous over the complex numbers. -/
theorem gaussianGenerator_smul {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) (c : ℂ) (ρ : Matrix n n ℂ) :
    gaussianGenerator hQ proposals (c • ρ) = c • gaussianGenerator hQ proposals ρ := by
  let H := gaussianCoherent hQ proposals
  let D (a : ι) (σ : Matrix n n ℂ) := ∫ z : ℝ,
    gaussianWeight z • dissipator (gaussianJump Q (proposals a) z) σ
  have hD (a : ι) : D a (c • ρ) = c • D a ρ := by
    dsimp only [D]
    simp_rw [dissipator_smul, smul_comm (gaussianWeight _) c, integral_smul]
  change (-Complex.I) • (H * (c • ρ) - (c • ρ) * H) + ∑ a, D a (c • ρ) = _
  change _ = c • ((-Complex.I) • (H * ρ - ρ * H) + ∑ a, D a ρ)
  simp only [hD, smul_add, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    smul_comm (-Complex.I) c]

/-- The Gaussian CKG generator as a complex-linear endomorphism, definitionally equal
on each input to its state-generator integral. -/
def gaussianGeneratorLinearMap {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := gaussianGenerator hQ proposals
  map_add' := gaussianGenerator_add hQ proposals
  map_smul' := gaussianGenerator_smul hQ proposals

end TFIMCKG
