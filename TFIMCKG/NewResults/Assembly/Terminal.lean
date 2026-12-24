module

public import TFIMCKG.NewResults.Rods.Comparison
public import TFIMCKG.NewResults.Assembly.Comparison
public import TFIMCKG.NewResults.Assembly.Erasure

/-! Passage from (L.12) to (L.13) with the same short-root exponent as
(L.14). All constants are chosen before the box, boundary and test. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

/-- The terminal flip estimate (L.12), pp. 160–161, for every sufficiently
large even exponent. The two positive growth constants can differ. -/
def TFIMTerminalFlipEstimate (K g : ℝ) : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m → ∃ (c A B : ℝ) (r₀ : ℕ),
    0 < c ∧ 0 < A ∧ 0 < B ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∀ Y : SpinCutMatrix (Site L), Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
    ∀ r : ℕ, r₀ ≤ r → 6*r < L → ∀ i : Site L,
      let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
      let F := Matrix.of fun y x => S (flip i y) x / S y x
      let q := gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y
      ‖gaussianVectorizeEquiv _ (pauliX i * Y - F ⊙ Y)‖ ≤
        A * Real.exp (-c * r) + Real.exp (B * r) * q^((2 * (m : ℝ))⁻¹)

private theorem sum_site_sq_bound {L : ℕ} (f : Site L → ℝ) {D : ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ D) :
    ∑ i, f i ^ 2 ≤ (L : ℝ)^2 * D^2 := by
  calc
    _ ≤ ∑ _ : Site L, D^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hf i) (h i) 2
    _ = _ := by simp [Site, sq]

/-- Summation of the exact physical comparison. The bound on the
single-site defects is uniform over i, with no inverse density factor. -/
theorem tfim_rod_endpoint_of_inputs (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}
    (hL : 0 < L) (hg : 0 < g) (Y : SpinCutMatrix (Site L))
    (hY : Y.IsHermitian) (hn : ‖gaussianVectorizeEquiv _ Y‖ = 1)
    {D : ℝ} (h : ∀ i : Site L,
      let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
      let F := Matrix.of fun y x => S (flip i y) x / S y x
      ‖gaussianVectorizeEquiv _ (pauliX i * Y - F ⊙ Y)‖ ≤ D) :
    rodHeatBathGap L b K g hL hg *
      (1 - ‖inner ℂ (tfimGaussianGibbsVector L b K g) (gaussianVectorizeEquiv _ Y)‖ ^ 2) ≤
      tfimPairRatioBound K g ^ 2 / 2 * (L : ℝ)^2 * D^2 := by
  refine (tfim_rod_flip_comparison L b K hL hg Y hY hn).trans ?_
  rw [mul_assoc (_ / _)]
  exact mul_le_mul_of_nonneg_left (sum_site_sq_bound _ (fun i => norm_nonneg _) h) (by positivity)

private theorem enlarge_endpoint {I A B C x q : ℝ} (hI : 0 ≤ I)
    (hA : 0 < A) (hB : B ≤ C) (hC : I * (A+1)^2 ≤ C)
    (hx : 0 ≤ x) (hq : 0 ≤ q) (L r : ℕ) :
    I * (L : ℝ)^2 * (A * x + Real.exp (B * r) * q)^2 ≤
      C * (L : ℝ)^2 * (x + Real.exp (C * r) * q)^2 := by
  have h : A*x + Real.exp (B*r)*q ≤ (A+1) * (x + Real.exp (C*r)*q) := by
    rw [mul_add, add_mul, one_mul]
    refine add_le_add (le_add_of_nonneg_right hx) ?_
    calc
      _ ≤ Real.exp (C*r)*q := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  calc
    _ ≤ I * (L : ℝ)^2 * ((A+1) * (x + Real.exp (C*r)*q))^2 := by gcongr
    _ = I * (A+1)^2 * (L : ℝ)^2 * (x + Real.exp (C*r)*q)^2 := by ring
    _ ≤ _ := by gcongr

/-- (L.3), whole-square (L.4) and (L.12) suffice for the two positive
tests. All bounds use a single exponent and one choice of constants. -/
theorem tfim_rod_positive_tests_of_inputs (K g : ℝ) (hg : 0 < g)
    (h₃ : TFIMShortRootEstimate K g) (h₄ : TFIMWholeErasure K g)
    (h₁₂ : TFIMTerminalFlipEstimate K g) : TFIMRodPositiveTests K g hg := by
  obtain ⟨m₁, step₁⟩ := tfim_whole_distance_from_erasure_of_inputs K g h₃ h₄
  obtain ⟨m₂, step₂⟩ := h₁₂
  let m := m₁ + m₂ + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨D, _, hD⟩ := step₁ m (by unfold m; omega) hm
  obtain ⟨c, A, B, r₀, hc, hA, _, hflip⟩ := step₂ m (by unfold m; omega) hm
  let I := tfimPairRatioBound K g ^ 2 / 2
  let C := max (max 1 D) (max B (I*(A+1)^2))
  have hC : 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hd : D ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb : B ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hi : I*(A+1)^2 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨c, C, (2 * (m : ℝ))⁻¹, r₀, hc, hC, by positivity, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
  intro L b hadm Y hY hn v S q
  have hq : 0 ≤ q := gaussianParentForm_nonneg _ _ _
  constructor
  · intro r hr hL
    have hl : 0 < L := by omega
    refine (tfim_rod_endpoint_of_inputs L b K hl hg Y hY.isHermitian hn
      (hflip L b hadm Y hY hn r hr hL)).trans ?_
    exact enlarge_endpoint (by unfold I; positivity) hA hb hi (Real.exp_pos _).le
      (Real.rpow_nonneg hq _) L r
  · obtain ⟨z, hz⟩ := hD L b hadm Y hY hn
    refine ⟨z, hz.trans ?_⟩
    dsimp only [q]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hq _)
    gcongr

end TFIMCKG
