module

public import TFIMCKG.GaussianJumpCommutant
public import TFIMCKG.GaussianLinearity
public import TFIMCKG.GibbsSquareRoot
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! The weighted frequency slice of the commutator in §4.2. No identification
of this slice with the full parent quadratic form is asserted here. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Squared Hilbert–Schmidt norm, with the unnormalized trace convention. -/
def gaussianHSNormSq (M : Matrix n n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖M i j‖ ^ 2

omit [DecidableEq n] in
theorem gaussianHSNormSq_nonneg (M : Matrix n n ℂ) : 0 ≤ gaussianHSNormSq M := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

omit [DecidableEq n] in
theorem gaussianHSNormSq_eq_zero_iff (M : Matrix n n ℂ) : gaussianHSNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hr (i : n) : ∑ j, ‖M i j‖ ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp h i (Finset.mem_univ i)
    ext i j
    have hc : ‖M i j‖ ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp (hr i) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc)
  · rintro rfl
    simp [gaussianHSNormSq]

omit [DecidableEq n] in
theorem continuous_gaussianHSNormSq : Continuous (gaussianHSNormSq : Matrix n n ℂ → ℝ) := by
  unfold gaussianHSNormSq
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  exact (((continuous_apply j).comp
    (continuous_apply i : Continuous fun M : Matrix n n ℂ => M i)).norm).pow 2

/-- A proposal in the exact Bohr representation depends continuously on the frequency. -/
theorem continuous_gaussianJump_frequency {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) : Continuous (gaussianJump Q S) := by
  have heq : gaussianJump Q S = fun z => ∑ i, ∑ j,
      ((gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) *
        (Real.exp (-((hQ.eigenvalues i - hQ.eigenvalues j - z)^2)/4) : ℂ)) • bohrEntry hQ S i j := by
    funext z
    rw [gaussianJump_eq_bohrMultiplier hQ, bohrMultiplier_eq_sum]
  rw [heq]
  fun_prop

/-- Weighted squared Hilbert–Schmidt norm of `[J(z),B] R`. In the §4.2 frequency
slice the right multiplier is the Gibbs square root. -/
def gaussianCommutatorDensity (Q S B R : Matrix n n ℂ) (z : ℝ) : ℝ :=
  gaussianWeight z * gaussianHSNormSq ((gaussianJump Q S z * B - B * gaussianJump Q S z) * R)

theorem gaussianCommutatorDensity_nonneg (Q S B R : Matrix n n ℂ) :
    0 ≤ gaussianCommutatorDensity Q S B R := by
  intro z
  exact mul_nonneg (gaussianWeight_pos z).le (gaussianHSNormSq_nonneg _)

theorem continuous_gaussianCommutatorDensity {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S B R : Matrix n n ℂ) : Continuous (gaussianCommutatorDensity Q S B R) := by
  have hJ := continuous_gaussianJump_frequency hQ S
  have hw : Continuous gaussianWeight := by unfold gaussianWeight; fun_prop
  unfold gaussianCommutatorDensity
  exact hw.mul (continuous_gaussianHSNormSq.comp
    (((hJ.mul continuous_const).sub (continuous_const.mul hJ)).mul continuous_const))

theorem integrable_gaussianCommutatorDensity {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S B R : Matrix n n ℂ) : Integrable (gaussianCommutatorDensity Q S B R) := by
  apply integrable_weighted_gaussianJump hQ S (fun J => gaussianHSNormSq ((J * B - B * J) * R))
  exact continuous_gaussianHSNormSq.comp (by fun_prop)

/-- The total one-frequency-variable commutator form of the proposal family. -/
def gaussianCommutatorEnergy {ι : Type*} [Fintype ι] (Q : Matrix n n ℂ)
    (proposals : ι → Matrix n n ℂ) (B R : Matrix n n ℂ) : ℝ :=
  ∑ a, ∫ z : ℝ, gaussianCommutatorDensity Q (proposals a) B R z

theorem gaussianCommutatorEnergy_nonneg {ι : Type*} [Fintype ι] (Q : Matrix n n ℂ)
    (proposals : ι → Matrix n n ℂ) (B R : Matrix n n ℂ) :
    0 ≤ gaussianCommutatorEnergy Q proposals B R :=
  Finset.sum_nonneg (fun a _ => integral_nonneg (gaussianCommutatorDensity_nonneg Q (proposals a) B R))

/-- Vanishing of the frequency-slice form forces commutation at every frequency,
not just almost everywhere. The invertible right multiplier may be canceled. -/
theorem commute_gaussianJump_of_gaussianCommutatorEnergy_eq_zero
    {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (proposals : ι → Matrix n n ℂ) (B R : Matrix n n ℂ) (hR : IsUnit R)
    (hzero : gaussianCommutatorEnergy Q proposals B R = 0) (a : ι) (z : ℝ) :
    Commute B (gaussianJump Q (proposals a) z) := by
  let S := proposals a
  have hterm : (∫ t : ℝ, gaussianCommutatorDensity Q S B R t) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      integral_nonneg (gaussianCommutatorDensity_nonneg Q (proposals b) B R))).mp
        hzero a (Finset.mem_univ a)
  have hae := (integral_eq_zero_iff_of_nonneg (gaussianCommutatorDensity_nonneg Q S B R)
    (integrable_gaussianCommutatorDensity hQ S B R)).mp hterm
  have hp := (Continuous.ae_eq_iff_eq volume (continuous_gaussianCommutatorDensity hQ S B R)
    continuous_zero).mp hae
  have hz : gaussianCommutatorDensity Q S B R z = 0 := congrFun hp z
  have hm : (gaussianJump Q S z * B - B * gaussianJump Q S z) * R = 0 :=
    (gaussianHSNormSq_eq_zero_iff _).mp
      ((mul_eq_zero.mp hz).resolve_left (gaussianWeight_pos z).ne')
  have hc : gaussianJump Q S z * B - B * gaussianJump Q S z = 0 :=
    hR.mul_right_cancel (hm.trans (zero_mul R).symm)
  exact (sub_eq_zero.mp hc).symm

/-- The only zero modes of the frequency-slice form for the Pauli family are scalar. -/
theorem scalar_of_gaussianPauliCommutatorEnergy_eq_zero (L : ℕ)
    {Q : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ} (hQ : Q.IsHermitian)
    (B R : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) (hR : IsUnit R)
    (hzero : gaussianCommutatorEnergy Q (pauliProposals L) B R = 0) :
    ∃ c : ℂ, B = c • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :=
  scalar_of_commute_gaussianPauliJumps L hQ B
    (commute_gaussianJump_of_gaussianCommutatorEnergy_eq_zero hQ (pauliProposals L) B R hR hzero)

/-- The preceding zero-mode result applies to the right multiplier `√σ` from §4.2. -/
theorem scalar_of_gibbsGaussianPauliCommutatorEnergy_eq_zero (L : ℕ)
    {Q : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ} (hQ : Q.IsHermitian)
    (B : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
    (hzero : gaussianCommutatorEnergy Q (pauliProposals L) B (gibbsSqrt Q hQ) = 0) :
    ∃ c : ℂ, B = c • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :=
  scalar_of_gaussianPauliCommutatorEnergy_eq_zero L hQ B (gibbsSqrt Q hQ)
    (gibbsSqrt_posDef Q hQ).isUnit hzero

end TFIMCKG
