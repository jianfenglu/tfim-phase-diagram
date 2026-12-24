module
public import TFIMCKG.ClassicalDirichlet
public import TFIMCKG.EntropyProduction

/-! Every positive classical density defines a faithful diagonal matrix input.
Its Umegaki entropy and exact (Schrödinger-picture) CKG entropy production
are the usual logarithmic edge forms. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix

def zeroFieldDiagonalDensity {L : ℕ} (b : Boundary) (K : ℝ)
    (f : ClassicalConfiguration L → ℝ) (hf : ∀s, 0 < f s)
    (h1 : ∑ s, classicalGibbsProb b K s * f s = 1) : FaithfulDensityMatrix (ClassicalConfiguration L) :=
  positiveDiagonalDensity (fun s => classicalGibbsProb b K s * f s)
    (fun s => mul_pos (classicalGibbsProb_pos b K s) (hf s)) h1

theorem classical_diagonal_entropy_and_production {L : ℕ} (b : Boundary) (K : ℝ)
    (f : ClassicalConfiguration L → ℝ) (hf : ∀s, 0 < f s)
    (h1 : ∑ s, classicalGibbsProb b K s * f s = 1) :
    let ρ := zeroFieldDiagonalDensity b K f hf h1
    let hQ := hamiltonian_isHermitian L b K 0
    umegakiEntropy ρ (gibbsDensity _ hQ) = classicalRelativeEntropy (classicalGibbsProb b K) f ∧
    gaussianEntropyProduction hQ (pauliProposals L) ρ =
      classicalLogEdgeForm (classicalGibbsProb b K)
        (fun x s => 2 * classicalSingleFlipRate (classicalFlipEnergy b K x s)) f := by
  let ρ := zeroFieldDiagonalDensity b K f hf h1
  let π : ClassicalConfiguration L → ℝ := classicalGibbsProb b K
  let q := hamiltonian_isHermitian L b K 0
  let r (x : Site L) (s : ClassicalConfiguration L) := 2*classicalSingleFlipRate (classicalFlipEnergy b K x s)
  let B : Matrix (ClassicalConfiguration L) (ClassicalConfiguration L) ℂ :=
    Matrix.diagonal (fun s => (Real.log (f s) : ℂ))
  have hρ : ρ.matrix = Matrix.diagonal (fun s => ((π s * f s : ℝ):ℂ)) := rfl
  have hσ : (gibbsDensity _ q).matrix = Matrix.diagonal (fun s => (π s : ℂ)) :=
    classical_gibbs_diag L b K
  have hπ (s) : 0 < π s := classicalGibbsProb_pos b K s
  have hlog (s) : Real.log (π s*f s) - Real.log (π s) = Real.log (f s) := by
    rw [Real.log_mul (hπ s).ne' (hf s).ne']; ring
  have hB : matrixLog ρ.matrix ρ.posDef -
      matrixLog (gibbsState _ q) (gibbsState_posDef _ q) = B := by
    rw [pd_log_real_diagonal _ _ hρ,pd_log_real_diagonal _ _ (classical_gibbs_diag L b K),
      Matrix.diagonal_sub]
    congr 1
    funext s
    exact_mod_cast hlog s
  have hdb (x : Site L) (s : ClassicalConfiguration L) : π (flip x s)*r x (flip x s) = π s*r x s := by
    dsimp only [π,r]
    linear_combination 2 * classical_detailed_balance b K x s
  change umegakiEntropy ρ (gibbsDensity _ q) = classicalRelativeEntropy π f ∧
    gaussianEntropyProduction q (pauliProposals L) ρ = classicalLogEdgeForm π r f
  constructor
  · rw [diagonal_relative_entropy_eq _ _ _ _ hρ hσ]
    simp only [hlog,classicalRelativeEntropy]
  · rw [gaussianEntropyProduction,hB,Matrix.trace_mul_comm]
    change -(B * tfimGaussianGenerator L b K 0 ρ.matrix).trace.re = _
    rw [trace_mul_tfimGaussianGenerator,hρ, Matrix.trace, Complex.re_sum,
      classicalLogEdgeForm_pairing π r f hdb, ←Finset.sum_neg_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Matrix.diag] 
    rw [Matrix.mul_diagonal,tfim_classical_heisenberg_diag L b K B s,Finset.sum_mul,Complex.re_sum,
      ←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [B,Matrix.diagonal_apply_eq,←Complex.ofReal_sub,←Complex.ofReal_mul,
      Complex.ofReal_re,r]
    ring

/-- Classical heat-bath MLSI expressed directly as a constraint on faithful
densities, so the statement makes no convention about a non-attained best rate. -/
def HasClassicalHeatBathMLSI {L : ℕ} (b : Boundary) (K α : ℝ) : Prop :=
  ∀ f : ClassicalConfiguration L → ℝ, (∀ s, 0 < f s) →
    (∑ s, classicalGibbsProb b K s * f s) = 1 →
    α * classicalRelativeEntropy (classicalGibbsProb b K) f ≤
      classicalLogEdgeForm (classicalGibbsProb b K)
        (fun x s => classicalHeatBathFlipRate (classicalFlipEnergy b K x s)) f

theorem tfim_zero_field_diagonal_MLSI_upper (K : ℝ) :
    ∃ C > (0:ℝ), ∀ (L : ℕ) (b : Boundary) (α : ℝ),
    (∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
      α * umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K 0)) ≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b K 0) (pauliProposals L) ρ) →
      HasClassicalHeatBathMLSI (L:=L) b K (α/C) := by
  obtain ⟨_, _, C,hC,hcompare⟩ := classical_rate_heatBath_comparison K
  refine ⟨C,hC,?_⟩
  intro L b α hQ f hf h1
  have h := hQ (zeroFieldDiagonalDensity b K f hf h1)
  obtain ⟨hE,hP⟩ := classical_diagonal_entropy_and_production b K f hf h1
  rw [hE,hP] at h
  have hMono := classicalLogEdgeForm_rate_mono (classicalGibbsProb b K)
    (fun s => (classicalGibbsProb_pos b K s).le) _ _
    (fun x s => (hcompare (classicalFlipEnergy b K x s) (abs_classicalFlipEnergy_le b K x s)).2) f hf
  have hlin : classicalLogEdgeForm (classicalGibbsProb b K)
      (fun x s => C * classicalHeatBathFlipRate (classicalFlipEnergy b K x s)) f =
    C * classicalLogEdgeForm (classicalGibbsProb b K)
      (fun x s => classicalHeatBathFlipRate (classicalFlipEnergy b K x s)) f := by
    unfold classicalLogEdgeForm
    rw [mul_left_comm C]
    congr 1
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hlin] at hMono
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
  exact h.trans hMono

end TFIMCKG

