module

public import TFIMCKG.NewResults.Interpolation.Family
public import TFIMCKG.NewResults.ShortRoot.Recovery
import TFIMCKG.NewResults.Interpolation.Singular

/-! The uniform filtered estimate of L.2.2, pp. 156–157, L5774–5786.
One kernel supplies the moment and both boundary estimates. Interpolation
and passage to singular states preserve uniformity in the square and label. -/

public section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContinuousFunctionalCalculus

/-- Damping absorbs the growth in the height of the upper line in L5784.
The clock factor and proposal energy are unchanged. -/
theorem shortRootFamily_top_of_inputs {n : Type*} [Fintype n] [DecidableEq n]
    (Q H B : Matrix n n ℂ) {c d q v : ℝ} {z : ℂ} (hz : z.re = 1/2)
    (htop : ‖gaussianVectorizeEquiv n (regionalExpo H z * B -
      (regionalExpo Q (-z) * B * regionalExpo Q z) * regionalExpo H z)‖ ≤
        c * Real.exp (d * |z.im| + Real.pi * |v|) * Real.sqrt q) :
    ‖gaussianVectorizeEquiv n (shortRootFamily Q H B z)‖ ≤
      c * Real.exp (1/4 + d^2/4) * Real.exp (Real.pi * |v|) * Real.sqrt q := by
  have hd : ‖Complex.exp (z^2)‖ ≤ Real.exp (1/4 + d^2/4 - d * |z.im|) := by
    rw [Complex.norm_exp, Real.exp_le_exp, sq, Complex.mul_re, hz]
    linarith only [sq_nonneg (|z.im| - d/2), sq_abs z.im]
  rw [shortRootFamily, map_smul, norm_smul]
  refine (mul_le_mul hd htop (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, mul_left_comm _ c, ← Real.exp_add,
    ← add_assoc, sub_add_cancel, Real.exp_add, ← mul_assoc]

/-- The two bounds needed for the same normalized filter. The upper boundary
uses the damped family with density X². Its energy is that of the original
Pauli proposal, before filtering or shifting. -/
@[expose] def TFIMFilteredStripBounds (K g : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m →
    let s := (2 * (m : ℝ))⁻¹
    ∃ (k : ℝ → ℂ) (a b : ℝ), 0 < a ∧ 0 < b ∧ Integrable k ∧ (∫ t, k t) = 1 ∧
      (Integrable fun t => ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)) ∧
      (∫ t, ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)) ≤ δ ∧
      ∀ (L : ℕ) (bc : Boundary), ((bc = .free ∧ 1 ≤ L) ∨ (bc = .periodic ∧ 3 ≤ L)) →
      ∀ (X : SpinCutMatrix (Site L)) (hX : X.PosDef), ‖gaussianVectorizeEquiv _ X‖ = 1 →
      ∀ i : Site L × Fin 3,
        let Q := hamiltonian L bc K g
        let A := pauliProposals L i
        let T := ∫ t, k t • heisenbergTime Q A t
        let B := exteriorImaginaryHalf ((2*s) • Q) T
        let H := matrixLog (X^2) ((hX.posSemidef.pow 2).posDef_iff_isUnit.mpr (hX.isUnit.pow 2))
        ‖B‖ ≤ a ∧ ∀ (v : ℝ) (z : ℂ), z.re = 1/2 →
          ‖gaussianVectorizeEquiv _ (shortRootFamily Q H (heisenbergTime Q B v) z)‖ ≤
            b * Real.exp (Real.pi * |v|) * Real.sqrt (gaussianParentProposalForm Q A X)

/-- Interpolate the faithful estimates with a uniform constant, then extend
to every normalized positive semidefinite matrix at the same exponent. -/
theorem tfim_filteredProposalEstimate_of_inputs {K g : ℝ} (h : TFIMFilteredStripBounds K g) :
    TFIMFilteredProposalEstimate K g := by
  intro δ hδ
  obtain ⟨m₀, hm₀⟩ := h δ hδ
  refine ⟨m₀, fun m hle hm => ?_⟩
  obtain ⟨k, a, b, ha, hb, hk, hn, hw, hδk, hstrip⟩ := hm₀ m hle hm
  let s := (2 * (m : ℝ))⁻¹
  let C := (2*a) ^ (1-2*s) * b ^ (2*s)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (mul_pos zero_lt_two ha) _)
    (Real.rpow_pos_of_pos hb _)
  refine ⟨k, C, hC, hk, hn, hw, hδk, ?_⟩
  intro L bc hbc Y hY hnorm i
  let Q := hamiltonian L bc K g
  let A := pauliProposals L i
  let T := ∫ t, k t • heisenbergTime Q A t
  have hQ := hamiltonian_isHermitian L bc K g
  refine shortRootClockDefect_le_of_posDef hm hQ (pauliProposals_isHermitian L i) T
    hC.le ?_ Y hY hnorm
  intro X hX hnX
  have htr : (X^2).trace = 1 := by
    have hinner := gaussianVectorize_inner X X
    rw [inner_self_eq_norm_sq_to_K, hnX, RCLike.ofReal_one, one_pow,
      gaussianHSPairing, hX.isHermitian.eq, ← sq] at hinner
    exact hinner.symm
  let r : FaithfulDensityMatrix _ :=
    ⟨X^2, (hX.posSemidef.pow 2).posDef_iff_isUnit.mpr (hX.isUnit.pow 2), htr⟩
  obtain ⟨hB, htop⟩ := hstrip L bc hbc X hX hnX i
  exact shortRootFamily_defect_of_inputs hQ r T hm hb.le
    (gaussianParentProposalForm_nonneg Q A X) hB htop

end TFIMCKG
