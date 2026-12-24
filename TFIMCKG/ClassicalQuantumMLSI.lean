module
public import TFIMCKG.ClassicalEntropySeparation

/-! Zero-field all-quantum-input modified log-Sobolev transfer.  No
commutativity restriction is imposed on the trial state.  The single-spin
Glauber and Gaussian rates are both in the per-site normalization. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators ComplexOrder

/-- Any diagonal-input MLSI rate is admissible on *all* faithful inputs,
capped only by the explicit local dephasing constant. -/
theorem tfim_zero_field_MLSI_from_diagonal {L : ℕ} (b : Boundary) (K α : ℝ)
    (h : ∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
      let τ := fullPinchDensity ρ
      let hQ := hamiltonian_isHermitian L b K 0
      α*umegakiEntropy τ (gibbsDensity _ hQ) ≤ gaussianEntropyProduction hQ (pauliProposals L) τ)
    (ρ : FaithfulDensityMatrix (ClassicalConfiguration L)) :
    let hQ:=hamiltonian_isHermitian L b K 0
    min α (2*classicalSingleFlipRate 0)*umegakiEntropy ρ (gibbsDensity _ hQ) ≤
    gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  intro hQ
  let σ:=gibbsDensity _ hQ
  let P:=fullPinchDensity ρ
  have hc : umegakiEntropy ρ σ=umegakiEntropy ρ P+umegakiEntropy P σ :=
    fullPinch_relative_entropy_chain ρ σ _ (classical_gibbs_diag L b K)
  change min α _*umegakiEntropy ρ σ ≤ _
  rw [hc,mul_add]
  calc
    _ ≤ 2*classicalSingleFlipRate 0*umegakiEntropy ρ P+α*umegakiEntropy P σ :=
      add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (umegakiEntropy_nonneg _ _))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (umegakiEntropy_nonneg _ _))
    _ ≤ gaussianEntropyProduction hQ (pauliProposals L) P+2*classicalSingleFlipRate 0*umegakiEntropy ρ P := by
      rw [add_comm]
      exact add_le_add (h ρ) (le_refl _)
    _ ≤ _ := tfim_entropy_production_separation L b K ρ

private theorem classical_log_edge_scale {L : ℕ} (π : ClassicalConfiguration L → ℝ)
    (r : Site L → ClassicalConfiguration L → ℝ) (f : ClassicalConfiguration L → ℝ) (c : ℝ) :
    classicalLogEdgeForm π (fun x s => c*r x s) f = c*classicalLogEdgeForm π r f := by
  unfold classicalLogEdgeForm
  rw [mul_left_comm c]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem classical_pinched_input {L : ℕ} (b : Boundary) (K : ℝ)
    (ρ : FaithfulDensityMatrix (ClassicalConfiguration L)) :
    ∃ f : ClassicalConfiguration L → ℝ, ∃ hf : ∀ i, 0 < f i,
      ∃ h1 : ∑ i,classicalGibbsProb b K i*f i=1,
      fullPinchDensity ρ=zeroFieldDiagonalDensity b K f hf h1 := by
  let π : ClassicalConfiguration L → ℝ:=classicalGibbsProb b K
  let f (i : ClassicalConfiguration L) := (ρ.matrix i i).re/π i
  have hπ (i : ClassicalConfiguration L) : 0<π i := classicalGibbsProb_pos b K i
  have app (i : ClassicalConfiguration L) : π i*f i=(ρ.matrix i i).re := by
    dsimp only [f]
    field_simp [(hπ i).ne']
  have hf (i) : 0<f i := div_pos (Complex.pos_iff.mp ρ.posDef.diag_pos).1 (hπ i)
  have h1 : ∑ i,π i*f i=1 := by
    simp_rw [app]
    have h := congrArg Complex.re ρ.trace_one
    simpa only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.one_re] using h
  refine ⟨f,hf,h1,faithfulDensity_eq_of_matrix_eq ?_⟩
  rw [fullPinch_matrix_eq]
  change Matrix.diagonal _=Matrix.diagonal (fun i => ((π i*f i:ℝ):ℂ))
  simp_rw [app]

/-- Volume-independent sharp-structure transfer from any classical heat-bath
MLSI to the original full Gaussian CKG entropy production. The contract only
assumes the actual classical heat-bath inequality. -/
theorem tfim_zero_field_heatBath_MLSI_lower (K : ℝ) :
    ∃ c > (0 : ℝ), ∀ (L : ℕ) (b : Boundary) (α : ℝ),
    HasClassicalHeatBathMLSI (L:=L) b K α →
    ∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
      let hQ:=hamiltonian_isHermitian L b K 0
      min (c*α) (2*classicalSingleFlipRate 0)*umegakiEntropy ρ (gibbsDensity _ hQ) ≤
      gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  obtain ⟨c,hc,C,_,hr⟩ := classical_rate_heatBath_comparison K
  refine ⟨c,hc,?_⟩
  intro L b α hα ρ
  apply tfim_zero_field_MLSI_from_diagonal b K (c*α) _ ρ
  intro τ
  obtain ⟨f,hf,h1,he⟩ := classical_pinched_input b K τ
  dsimp only
  rw [he]
  obtain ⟨hE,hP⟩ := classical_diagonal_entropy_and_production b K f hf h1
  rw [hE,hP,mul_assoc]
  have h₁ := mul_le_mul_of_nonneg_left (hα f hf h1) hc.le
  rw [←classical_log_edge_scale] at h₁
  exact h₁.trans (classicalLogEdgeForm_rate_mono _ (fun s => (classicalGibbsProb_pos b K s).le) _ _
    (fun x s => (hr (classicalFlipEnergy b K x s) (abs_classicalFlipEnergy_le b K x s)).1) f hf)

/-- The matching converse, with the same CKG and classical conventions. -/
theorem tfim_zero_field_heatBath_MLSI_comparison (K : ℝ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (L : ℕ) (b : Boundary) (α : ℝ),
    let Am : ℝ → Prop := fun γ => ∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
      let hQ:=hamiltonian_isHermitian L b K 0
      γ*umegakiEntropy ρ (gibbsDensity _ hQ) ≤ gaussianEntropyProduction hQ (pauliProposals L) ρ
    (HasClassicalHeatBathMLSI (L:=L) b K α → Am (min (c*α) (2*classicalSingleFlipRate 0))) ∧
    (Am α → HasClassicalHeatBathMLSI (L:=L) b K (α/C)) := by
  obtain ⟨c,hc,hlo⟩:=tfim_zero_field_heatBath_MLSI_lower K
  obtain ⟨C,hC,hhi⟩:=tfim_zero_field_diagonal_MLSI_upper K
  exact ⟨c,hc,C,hC,fun L b α => ⟨hlo L b α,hhi L b α⟩⟩
end TFIMCKG

