module

public import TFIMCKG.GaussianBohr
public import TFIMCKG.PauliCommutant
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Recovery of the proposals by integration over Gaussian jump frequencies.
Together with the Pauli commutant computation this gives the algebraic part
of the kernel argument in §4.2, without assuming that zero energy implies
commutation with every jump. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

@[reducible] local instance matrixESeminormedAddMonoid : ESeminormedAddMonoid (Matrix n n ℂ) :=
  SeminormedAddGroup.toESeminormedAddMonoid

private def gaussianFrequencyCoefficient (ω z : ℝ) : ℂ :=
  (gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) *
    (Real.exp (-((ω - z) ^ 2) / 4) : ℂ)

private theorem integrable_gaussianFrequencyCoefficient (ω : ℝ) :
    Integrable (gaussianFrequencyCoefficient ω) := by
  let g (z : ℝ) : ℝ := Real.exp (-(1/4) * z^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num)
  have hgc : Integrable (fun z => (g z : ℂ)) := hg.ofReal
  have hgt := ((volume : Measure ℝ).measurePreserving_sub_left ω).integrable_comp
    hgc.aestronglyMeasurable |>.mpr hgc
  have h := hgt.const_mul ((gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ))
  convert h using 1
  ext z
  dsimp [gaussianFrequencyCoefficient, g, Function.comp]
  ring_nf

private theorem integral_gaussianFrequencyCoefficient (ω : ℝ) :
    (∫ z : ℝ, gaussianFrequencyCoefficient ω z) =
      (2 * Real.pi * gaussianNormalization : ℝ) := by
  let g (z : ℝ) : ℝ := Real.exp (-(1/4) * z^2)
  have heq (z : ℝ) :
      gaussianFrequencyCoefficient ω z =
        (gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) * (g (ω-z) : ℂ) := by
    dsimp [gaussianFrequencyCoefficient, g]
    ring_nf
  simp_rw [heq]
  rw [integral_const_mul, integral_sub_left_eq_self (fun z => (g z : ℂ)) volume ω,
    integral_complex_ofReal]
  have hgi : (∫ z, g z) = 2 * Real.sqrt Real.pi := by
    change (∫ z : ℝ, Real.exp (-(1/4) * z^2)) = 2 * Real.sqrt Real.pi
    rw [integral_gaussian]
    rw [show Real.pi / (1/4 : ℝ) = 2^2 * Real.pi by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hgi]
  push_cast
  have hq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_nonneg
  linear_combination ((2 : ℂ) * (gaussianNormalization : ℂ)) * hq

private theorem gaussianFrequencyMass_ne_zero :
    ((2 * Real.pi * gaussianNormalization : ℝ) : ℂ) ≠ 0 := by
  have hp : 0 < 2 * Real.pi * gaussianNormalization := by
    unfold gaussianNormalization
    have hNum := Real.rpow_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) (1/4)
    have hDen := Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (div_pos hNum hDen)
  exact_mod_cast hp.ne'

private theorem gaussianJump_frequencyExpansion {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (z : ℝ) :
    gaussianJump Q S z = ∑ i, ∑ j,
      gaussianFrequencyCoefficient (hQ.eigenvalues i - hQ.eigenvalues j) z •
        bohrEntry hQ S i j := by
  rw [gaussianJump_eq_bohrMultiplier hQ, bohrMultiplier_eq_sum]
  rfl

/-- Integrating the literal Gaussian jump recovers the original proposal with
the exact nonzero normalization from the manuscript. -/
theorem integral_gaussianJump_frequency {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) :
    (∫ z : ℝ, gaussianJump Q S z) =
      ((2 * Real.pi * gaussianNormalization : ℝ) : ℂ) • S := by
  let w (i j : n) : ℝ := hQ.eigenvalues i - hQ.eigenvalues j
  let E (i j : n) := bohrEntry hQ S i j
  have he (i j : n) : Integrable (fun z => gaussianFrequencyCoefficient (w i j) z • E i j) :=
    (integrable_gaussianFrequencyCoefficient (w i j)).smul_const _
  have h₀ : ∑ i, ∑ j, E i j = S := by
    have h := heisenbergTime_eq_bohrMultiplier hQ S 0
    simpa [bohrMultiplier_eq_sum, E] using h.symm
  have hcoeff (i j : n) :
      (∫ z, gaussianFrequencyCoefficient (w i j) z • E i j) =
        ((2 * Real.pi * gaussianNormalization : ℝ) : ℂ) • E i j := by
    rw [integral_smul_const, integral_gaussianFrequencyCoefficient]
  have hinner (i : n) :
      (∫ z, ∑ j, gaussianFrequencyCoefficient (w i j) z • E i j) =
        ∑ j, ((2 * Real.pi * gaussianNormalization : ℝ) : ℂ) • E i j := by
    rw [integral_finsetSum _ (fun j _ => he i j)]
    simp only [hcoeff]
  simp_rw [gaussianJump_frequencyExpansion hQ]
  change (∫ z : ℝ, ∑ i, ∑ j, gaussianFrequencyCoefficient (w i j) z • E i j) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => he i j))]
  simp_rw [hinner, ← Finset.smul_sum, h₀]

/-- Apply two continuous linear maps equally to a Bochner integral when
they agree pointwise, including the case where the integral is defined as zero. -/
private theorem integral_maps_equal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [CompleteSpace V] (φ ψ : V →L[ℂ] V) (f : ℝ → V)
    (h : ∀ z, φ (f z) = ψ (f z)) :
    φ (∫ z : ℝ, f z) = ψ (∫ z : ℝ, f z) := by
  by_cases hi : Integrable f
  · rw [← φ.integral_comp_comm hi, ← ψ.integral_comp_comm hi]
    exact integral_congr_ae (ae_of_all _ h)
  · simp [integral_undef hi]

/-- Commutation with every frequency of a Gaussian proposal implies commutation
with the original proposal, for an arbitrary finite Hermitian Hamiltonian. -/
theorem commute_proposal_of_commute_gaussianJump {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A S : Matrix n n ℂ) (h : ∀ z, Commute A (gaussianJump Q S z)) :
    Commute A S := by
  let left : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := ContinuousLinearMap.mul ℂ _ A
  let right : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := (ContinuousLinearMap.mul ℂ _).flip A
  have hComm : left (∫ z : ℝ, gaussianJump Q S z) = right (∫ z : ℝ, gaussianJump Q S z) :=
    integral_maps_equal left right (gaussianJump Q S) (fun z => (h z).eq)
  change A * (∫ z : ℝ, gaussianJump Q S z) = (∫ z : ℝ, gaussianJump Q S z) * A at hComm
  rw [integral_gaussianJump_frequency hQ, Matrix.mul_smul, Matrix.smul_mul] at hComm
  exact smul_right_injective _ gaussianFrequencyMass_ne_zero hComm

/-- On the square spin space, the common commutant of the exact Gaussian jumps
associated with the manuscript's Pauli proposals is scalar. -/
theorem scalar_of_commute_gaussianPauliJumps (L : ℕ)
    {Q : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ}
    (hQ : Q.IsHermitian)
    (A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
    (h : ∀ a z, Commute A (gaussianJump Q (pauliProposals L a) z)) :
    ∃ c : ℂ, A = c • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :=
  scalar_of_commute_pauliProposals L A (fun a =>
    commute_proposal_of_commute_gaussianJump hQ A (pauliProposals L a) (h a))

end TFIMCKG
