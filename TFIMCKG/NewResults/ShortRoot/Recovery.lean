module

public import TFIMCKG.NewResults.ShortRoot.Local
public import TFIMCKG.NewResults.ShortRoot.Inverse
public import TFIMCKG.NewResults.Assembly.Erasure

/-! Reduction of the full (L.3) budget to a filtered one-proposal estimate.
The filter is a normalized real-time integral. Its weighted first moment
must be small relative to the degree and interaction strengths. -/

public section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContinuousFunctionalCalculus

variable {K g : ℝ} {m L : ℕ}

private theorem shortRoot_coupling_sum {a : ℝ} (ha : 0 ≤ a) (h : a * 27 ≤ 1/2)
    (b : Boundary) (i : Site L × Fin 3) :
    ∑ j, a * shortRootIncidence b i j ≤ 1/2 := by
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (shortRootIncidence_row b i) ha).trans h

/-- Quantitative local-to-global recovery at fixed m, with no dimension
factor in the constant. The input heat budget is the actual proposal form. -/
theorem shortRoot_recover_energy_of_inputs (hm : 0 < m)
    (hsmall : 10 * max |K| |g| * (2 * (m : ℝ))⁻¹ ≤ 1/2)
    (b : Boundary) (Y : SpinCutMatrix (Site L))
    {C : ℝ} (hC : 0 ≤ C) {k : ℝ → ℂ} (hk : Integrable k) (hn : (∫ t, k t) = 1)
    (hw : Integrable fun t => ‖k t‖ * |t| * Real.exp (2 * Real.pi * (2 * (m : ℝ))⁻¹ * |t|))
    (hcost : (∫ t, ‖k t‖ * |t| * Real.exp (2 * Real.pi * (2 * (m : ℝ))⁻¹ * |t|)) *
      (14 * max |K| |g|) * 27 ≤ 1/2)
    (hfilter : ∀ i : Site L × Fin 3,
      let s := (2 * (m : ℝ))⁻¹
      let Q := hamiltonian L b K g
      let A := pauliProposals L i
      shortRootClockDefect m Q ((Y^2)^s) (∫ t, k t • heisenbergTime Q A t) s ≤
        C * (gaussianParentProposalForm Q A Y)^s) :
    shortRootDefect L b K g m Y ≤ (2*C)^(2*m) *
      gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y := by
  let Q := hamiltonian L b K g
  have hQ := hamiltonian_isHermitian L b K g
  let s := (2 * (m : ℝ))⁻¹
  have hs : 0 ≤ s := by unfold s; positivity
  let R := (Y^2)^s
  let d (i : Site L × Fin 3) := shortRootClockDefect m Q R (pauliProposals L i) s
  let q (i : Site L × Fin 3) := gaussianParentProposalForm Q (pauliProposals L i) Y
  let η := ∫ t, ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)
  have hη : 0 ≤ η := integral_nonneg fun t => by positivity
  let a := η * (14 * max |K| |g|)
  have ha : 0 ≤ a := by unfold a; positivity
  let W (i j : Site L × Fin 3) := a * shortRootIncidence b i j
  have hr (i) : ∑ j, W i j ≤ 1/2 := shortRoot_coupling_sum ha hcost b i
  have hc (j) : ∑ i, W i j ≤ 1/2 := by
    simpa only [W, fun i => shortRootIncidence_symm b j i] using hr j
  have hd (i) : 0 ≤ d i := shortRootClockDefect_nonneg hm hs hQ R _
  refine le_trans (b := ∑ i, d i ^ (2*m)) ?_
    (shortRoot_defect_energy (by omega : 0 < 2*m) hC W d q
      (fun i j => mul_nonneg ha (shortRootIncidence_nonneg b i j)) hd
      (fun _ => gaussianParentProposalForm_nonneg ..) hr hc ?_)
  · refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (schattenEven_nonneg _ _)
      (shortRoot_unshifted_le hm hs hQ R (pauliProposals L i)) _
  · intro i
    have hh : 10 * max |K| |g| * |s| ≤ 1/2 := by rw [abs_of_nonneg hs]; exact hsmall
    have h := shortRootClockDefect_recover hm hs hQ R (pauliProposals L i) hk hn hw
    refine h.trans (add_le_add ?_ ?_)
    · push_cast
      exact hfilter i
    · have hcomm := shortRootClockDefect_comm_le hm hs hh b R i
      refine (mul_le_mul_of_nonneg_left hcomm hη).trans_eq ?_
      simp only [W, d, a, Q, ← mul_assoc, Finset.mul_sum]

/-- Remaining analytic estimate in L.2.2. A single filter works uniformly
in the square, state and label for each fixed even exponent. -/
@[expose] def TFIMFilteredProposalEstimate (K g : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m →
    let s := (2 * (m : ℝ))⁻¹
    ∃ (k : ℝ → ℂ) (C : ℝ), 0 < C ∧ Integrable k ∧ (∫ t, k t) = 1 ∧
      (Integrable fun t => ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)) ∧
      (∫ t, ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)) ≤ δ ∧
      ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      ∀ (Y : SpinCutMatrix (Site L)), Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
      ∀ i : Site L × Fin 3,
        let Q := hamiltonian L b K g
        let A := pauliProposals L i
        shortRootClockDefect m Q ((Y^2)^s) (∫ t, k t • heisenbergTime Q A t) s ≤
          C * (gaussianParentProposalForm Q A Y)^s

/-- Uniform choice of scale and exponent for the short-root estimate. -/
theorem tfim_shortRootEstimate_of_inputs (h : TFIMFilteredProposalEstimate K g) :
    TFIMShortRootEstimate K g := by
  let M := max |K| |g|
  have hM : 0 ≤ M := le_trans (abs_nonneg K) (le_max_left _ _)
  let B := 14 * M * 27
  have hB : 0 ≤ B := by unfold B; positivity
  let δ := (2 * (B + 1))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨m₀, hm₀⟩ := h δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (10 * M)
  refine ⟨max n m₀, fun m hle hm => ?_⟩
  obtain ⟨k,C,hC,hk,hnk,hw,hη,hf⟩ := hm₀ m (le_trans (le_max_right _ _) hle) hm
  have hs : 10 * M * (2 * (m : ℝ))⁻¹ ≤ 1/2 := by
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left _ _) hle : n ≤ m)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hcost : δ * B ≤ 1/2 := by
    unfold δ
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨(2*C)^(2*m), by positivity, fun L b hb Y hY hnorm =>
    shortRoot_recover_energy_of_inputs hm hs b Y hC.le hk hnk hw ?_ (hf L b hb Y hY hnorm)⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right hη hB).trans hcost

end TFIMCKG
