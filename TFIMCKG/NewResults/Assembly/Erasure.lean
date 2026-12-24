module

public import TFIMCKG.NewResults.Assembly.Whole
public import TFIMCKG.NewResults.Schatten.Root
public import TFIMCKG.ExteriorTiltedRegisterGapBridge
public import TFIMCKG.ExteriorTruncatedWord

/-! Direct application test for Appendix L.4. Both upstream estimates
are explicit propositions. The power step and the enlargement of constants
are proved here. No implication from criticality is used. -/

@[expose] public noncomputable section

namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder ContinuousFunctionalCalculus

/-- Left hand side of (L.3) at p = 2m. The existing half-shift
for 2sQ is the conjugation by exp(sQ). -/
def shortRootDefect (L : ℕ) (b : Boundary) (K g : ℝ) (m : ℕ)
    (Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) : ℝ :=
  let s := (2 * (m : ℝ))⁻¹
  let R := (Y^2)^s
  ∑ i : Site L × Fin 3, schattenEven m (pauliProposals L i * R -
    R * exteriorImaginaryHalf ((2*s) • hamiltonian L b K g) (pauliProposals L i)) ^ (2*m)

/-- The short-root estimate (L.3), at fixed K,g and all sufficiently large even p. -/
def TFIMShortRootEstimate (K g : ℝ) : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m → ∃ A : ℝ, 0 < A ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∀ Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
      shortRootDefect L b K g m Y ≤ A *
        gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y

/-- (L.4) on the whole system, given the pointwise defect budget from (L.3).
The same exponent and coefficient work on both types of square. -/
def TFIMWholeErasure (K g : ℝ) : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m → ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∀ Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
      shortRootDefect L b K g m Y ≤ A *
        gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y →
      let s := (2 * (m : ℝ))⁻¹
      let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
      ∃ a : ℂ, schattenEven m ((Y^2)^s - a • σ^s) ≤
        Real.exp (C * ((L : ℝ)+1)) *
          (gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y)^s ∧
        schattenEven m (a • σ^s) ≤ Real.exp (C * ((L : ℝ)+1))

private theorem erasure_cost (m L : ℕ) (C : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (m : ℝ) * (2 * Real.exp (C * (L+1))^m * (Real.exp (C * (L+1)) * u)) ≤
      Real.exp ((2 * (m : ℝ) + (m+1)*C) * (L+1)) * u := by
  have h : 2 * (m : ℝ) ≤ Real.exp (2 * (m : ℝ) * (L+1)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [show (0 : ℝ) ≤ m * (L : ℝ) by positivity]
  rw [add_mul (2 * (m : ℝ)), Real.exp_add,
    show ((m : ℝ)+1)*C*(L+1) = m*(C*(L+1)) + C*(L+1) by ring,
    Real.exp_add, Real.exp_nat_mul]
  convert mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h
      (show 0 ≤ Real.exp (C * (L+1))^m * Real.exp (C * (L+1)) by positivity)) hu using 1
  ring


/-- Whole-square distance (L.14) at every sufficiently large even
exponent. Keeping m free lets both applications use exactly the same s. -/
theorem tfim_whole_distance_from_erasure_of_inputs (K g : ℝ)
    (h₃ : TFIMShortRootEstimate K g) (h₄ : TFIMWholeErasure K g) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m → ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      ∀ Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
        ∃ z : ℂ, ‖gaussianVectorizeEquiv _ Y - z • tfimGaussianGibbsVector L b K g‖ ≤
          Real.exp (C * ((L : ℝ) + 1)) *
            (gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y)^((2 * (m : ℝ))⁻¹) := by
  obtain ⟨m₃, step₃⟩ := h₃
  obtain ⟨m₄, step₄⟩ := h₄
  refine ⟨max m₃ m₄, fun m hle hm => ?_⟩
  obtain ⟨A, hA, hdef⟩ := step₃ m (le_trans (le_max_left _ _) hle) hm
  obtain ⟨C, hC, herase⟩ := step₄ m (le_trans (le_max_right _ _) hle) hm A hA
  refine ⟨2 * (m : ℝ) + (m+1)*C, by positivity, ?_⟩
  intro L b hb Y hY h1
  obtain ⟨a, hd, ha⟩ := herase L b hb Y hY h1 (hdef L b hb Y hY h1)
  have hQ := hamiltonian_isHermitian L b K g
  have hq := gaussianParentForm_nonneg (hamiltonian L b K g) (pauliProposals L) Y
  refine ⟨a^m, ?_⟩
  unfold tfimGaussianGibbsVector
  rw [← exterior_tilt_gibbs_sqrt_cfc hQ]
  exact (short_root_distance hY h1 (gibbsDensity _ hQ).posDef.posSemidef hm
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hq _))
    (Real.one_le_exp (by positivity)) a ha hd).trans
    (erasure_cost m L C (Real.rpow_nonneg hq _))

/-- Assembly from (L.3) and whole-system (L.4), with K1 and K2 already
discharged. Only the two displayed estimates remain as inputs. -/
theorem tfim_exponential_from_erasure_of_inputs (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (h₃ : TFIMShortRootEstimate K g) (h₄ : TFIMWholeErasure K g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      Real.exp (-C * ((L : ℝ) + 1)) ≤ tfimGaussianKMSGap L b K g ∧
      (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        Real.exp (-C * ((L : ℝ) + 1)) *
          umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
            gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℝ,
        Real.exp (C * ((L : ℝ) + 1)) * (1 + Real.log ε⁻¹) ≤ t →
        ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
          ρ.PosSemidef → ρ.trace = 1 →
            matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
              (pauliProposals L) t ρ -
                (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤ ε := by
  apply tfim_whole_distance_to_rates_of_inputs K g hK hg
  obtain ⟨m₀, step⟩ := tfim_whole_distance_from_erasure_of_inputs K g h₃ h₄
  let m := m₀+1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨C, hC, h⟩ := step m (Nat.le_succ _) hm
  refine ⟨C, (2 * (m : ℝ))⁻¹, hC, by positivity, ?_, h⟩
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

end TFIMCKG
