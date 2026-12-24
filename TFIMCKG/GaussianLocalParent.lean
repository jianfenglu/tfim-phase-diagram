module

public import TFIMCKG.GaussianCommutatorEnergy
public import TFIMCKG.GaussianModular
public import TFIMCKG.GaussianSpectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-! The exact two-ended gradient of §4.1 and its frustration-free property.
A cut norm estimate and identification with the doubled generator are separate
obligations. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The right endpoint before real-time evolution: the manuscript's
`exp(Q/2) J(z) exp(-Q/2)`. -/
def gaussianRightEndpoint (Q S : Matrix n n ℂ) (z : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((1 / 2 : ℂ) • Q) * gaussianJump Q S z *
    NormedSpace.exp ((-1 / 2 : ℂ) • Q)

/-- Completing the square in a Bohr component rewrites the right endpoint
using the original real-time filtered jump at frequency `z+1`. -/
theorem gaussianRightEndpoint_eq_shift {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (z : ℝ) :
    gaussianRightEndpoint Q S z =
      Real.exp (z / 2 + 1 / 4) • gaussianJump Q S (z + 1) := by
  unfold gaussianRightEndpoint
  rw [gaussianJump_eq_bohrMultiplier hQ, gaussianJump_eq_bohrMultiplier hQ]
  let f (ω : ℝ) : ℂ := (gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) *
    (Real.exp (-((ω - z)^2) / 4) : ℂ)
  have h := exp_mul_bohrMultiplier_mul_exp hQ (1 / 2) f S
  have hpos : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hneg : ((↑(-(1 / 2 : ℝ)) : ℂ)) = (-1 / 2 : ℂ) := by norm_num
  rw [hpos, hneg] at h
  rw [h, real_smul_bohrMultiplier]
  congr 1
  funext ω
  have hex : Real.exp ((1 / 2) * ω) * Real.exp (-((ω - z)^2) / 4) =
      Real.exp (z / 2 + 1 / 4) * Real.exp (-((ω - (z + 1))^2) / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (((Real.exp ((1 / 2) * ω) * Real.exp (-((ω - z)^2) / 4) : ℝ) : ℂ) *
        (gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
      dsimp [f]
      push_cast
      ring
    _ = _ := by rw [hex]; push_cast; ring

/-- The literal two-ended gradient at real time `v` and frequency `z`.
The variable `Y` is a Hilbert--Schmidt matrix, not an observable. -/
def gaussianParentGradient (Q S : Matrix n n ℂ) (v z : ℝ) (Y : Matrix n n ℂ) :
    Matrix n n ℂ :=
  heisenbergTime Q (gaussianJump Q S z) v * Y -
    Y * heisenbergTime Q (gaussianRightEndpoint Q S z) v

omit [DecidableEq n] in
private theorem commute_hamiltonian_smul (Q : Matrix n n ℂ) (a b : ℂ) :
    Commute (a • Q) (b • Q) := by
  change (a • Q) * (b • Q) = (b • Q) * (a • Q)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm a b]

private theorem gibbsWeight_half_eq_exp (Q : Matrix n n ℂ) :
    gibbsWeight ((1 / 2 : ℝ) • Q) = NormedSpace.exp ((-1 / 2 : ℂ) • Q) := by
  have h : (-((1 / 2 : ℝ) • Q)) = (-1 / 2 : ℂ) • Q := by
    rw [← neg_smul]
    change ((↑(-(1 / 2 : ℝ)) : ℂ)) • Q = (-1 / 2 : ℂ) • Q
    congr 1
    norm_num
  rw [gibbsWeight, h]

/-- The two analytic endpoints intertwine through the actual Gibbs square root.
No Hermiticity of the proposal is needed. -/
theorem gaussianJump_mul_gibbsSqrt [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S : Matrix n n ℂ) (z : ℝ) :
    gaussianJump Q S z * gibbsSqrt Q hQ =
      gibbsSqrt Q hQ * gaussianRightEndpoint Q S z := by
  have hcancel :
      NormedSpace.exp ((-1 / 2 : ℂ) • Q) * NormedSpace.exp ((1 / 2 : ℂ) • Q) = 1 := by
    rw [← Matrix.exp_add_of_commute]
    · rw [← add_smul]
      norm_num
    · exact commute_hamiltonian_smul Q _ _
  simp only [gaussianRightEndpoint, gibbsSqrt, gibbsWeight_half_eq_exp, Matrix.mul_smul,
    Matrix.smul_mul, ← mul_assoc, hcancel, one_mul]

/-- Both real-time endpoint operators pass through the Gibbs square root in the
same way as the unrotated endpoints. -/
theorem gaussianParentGradient_eq_commutator [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S B : Matrix n n ℂ) (v z : ℝ) :
    gaussianParentGradient Q S v z (B * gibbsSqrt Q hQ) =
      (heisenbergTime Q (gaussianJump Q S z) v * B -
        B * heisenbergTime Q (gaussianJump Q S z) v) * gibbsSqrt Q hQ := by
  let R := gibbsSqrt Q hQ
  let U := NormedSpace.exp ((Complex.I * (v : ℂ)) • Q)
  let W := NormedSpace.exp ((-Complex.I * (v : ℂ)) • Q)
  let J := gaussianJump Q S z
  let T := gaussianRightEndpoint Q S z
  have hcommR (a : ℂ) : Commute (NormedSpace.exp (a • Q)) R := by
    unfold R gibbsSqrt
    rw [gibbsWeight_half_eq_exp]
    have he := (commute_hamiltonian_smul Q a (-1 / 2)).exp_left.exp_right
    exact he.smul_right ((Real.sqrt (partitionFunction Q))⁻¹ : ℝ)
  have hW : W * R = R * W := (hcommR _).eq
  have hU : U * R = R * U := (hcommR _).eq
  have hJ : J * R = R * T := gaussianJump_mul_gibbsSqrt hQ S z
  have hRot : U * J * W * R = R * (U * T * W) := by
    rw [mul_assoc (U * J) W, hW, ← mul_assoc (U * J), mul_assoc U J, hJ,
      ← mul_assoc U R, hU]
    simp only [mul_assoc]
  change (U * J * W) * (B * R) - (B * R) * (U * T * W) =
    ((U * J * W) * B - B * (U * J * W)) * R
  rw [sub_mul, mul_assoc (U * J * W) B, mul_assoc B R, mul_assoc B (U * J * W), hRot]

/-- Every literal Gaussian gradient annihilates the Gibbs square root,
not merely after integration. -/
@[simp] theorem gaussianParentGradient_gibbsSqrt [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S : Matrix n n ℂ) (v z : ℝ) :
    gaussianParentGradient Q S v z (gibbsSqrt Q hQ) = 0 := by
  simpa only [one_mul, mul_one, sub_self, zero_mul] using
    gaussianParentGradient_eq_commutator hQ S 1 v z

/-- At time zero the transformed gradient is the frequency-slice commutator
in §4.2. -/
theorem gaussianParentGradient_zero [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S B : Matrix n n ℂ) (z : ℝ) :
    gaussianParentGradient Q S 0 z (B * gibbsSqrt Q hQ) =
      (gaussianJump Q S z * B - B * gaussianJump Q S z) * gibbsSqrt Q hQ := by
  simp only [gaussianParentGradient, heisenbergTime_zero, sub_mul, mul_assoc,
    gaussianJump_mul_gibbsSqrt hQ]

/-- The exact real-time density of the gradient representation in §4.1. -/
def gaussianParentTimeWeight (v : ℝ) : ℝ :=
  (Real.cosh (2 * Real.pi * v))⁻¹

theorem gaussianParentTimeWeight_pos (v : ℝ) : 0 < gaussianParentTimeWeight v :=
  inv_pos.mpr (Real.cosh_pos _)

/-- The weighted squared norm of a literal two-ended Gaussian gradient. -/
def gaussianParentGradientDensity (Q S Y : Matrix n n ℂ) (v z : ℝ) : ℝ :=
  gaussianWeight z * gaussianHSNormSq (gaussianParentGradient Q S v z Y)

/-- The integrated local gradient form for one proposal in §4.1. -/
def gaussianParentProposalForm (Q S Y : Matrix n n ℂ) : ℝ :=
  ∫ v : ℝ, gaussianParentTimeWeight v * ∫ z : ℝ, gaussianParentGradientDensity Q S Y v z

/-- This is an actual nonnegative form, not a positivity premise. -/
theorem gaussianParentProposalForm_nonneg (Q S Y : Matrix n n ℂ) :
    0 ≤ gaussianParentProposalForm Q S Y := by
  apply integral_nonneg
  intro v
  apply mul_nonneg (gaussianParentTimeWeight_pos v).le
  apply integral_nonneg
  intro z
  exact mul_nonneg (gaussianWeight_pos z).le (gaussianHSNormSq_nonneg _)

/-- Each integrated proposal separately vanishes on the Gibbs vector. -/
@[simp] theorem gaussianParentProposalForm_gibbsSqrt [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S : Matrix n n ℂ) :
    gaussianParentProposalForm Q S (gibbsSqrt Q hQ) = 0 := by
  simp [gaussianParentProposalForm, gaussianParentGradientDensity,
    gaussianHSNormSq, gaussianParentGradient_gibbsSqrt hQ]

theorem integrable_gaussianParentGradientDensity {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S Y : Matrix n n ℂ) (v : ℝ) :
    Integrable (gaussianParentGradientDensity Q S Y v) := by
  let C (J : Matrix n n ℂ) := NormedSpace.exp ((1 / 2 : ℂ) • Q) * J *
    NormedSpace.exp ((-1 / 2 : ℂ) • Q)
  let G (J : Matrix n n ℂ) :=
    gaussianHSNormSq (heisenbergTime Q J v * Y - Y * heisenbergTime Q (C J) v)
  have hG : Continuous G := by
    apply continuous_gaussianHSNormSq.comp
    dsimp only [C, heisenbergTime]
    fun_prop
  exact integrable_weighted_gaussianJump hQ S G hG

/-- At time zero, summing the exact gradient densities over the proposals gives
the frequency-slice form already formalized in §4.2. -/
theorem gaussianParentGradientDensity_zero [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S B : Matrix n n ℂ) (z : ℝ) :
    gaussianParentGradientDensity Q S (B * gibbsSqrt Q hQ) 0 z =
      gaussianCommutatorDensity Q S B (gibbsSqrt Q hQ) z := by
  rw [gaussianParentGradientDensity, gaussianParentGradient_zero hQ, gaussianCommutatorDensity]

private theorem continuous_gaussianParentTimeWeight : Continuous gaussianParentTimeWeight := by
  unfold gaussianParentTimeWeight
  exact (Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun _ => (Real.cosh_pos _).ne')

private theorem gaussianParentTimeWeight_le (v : ℝ) :
    gaussianParentTimeWeight v ≤ 2 * Real.exp (-(2 * Real.pi) * v) := by
  rw [gaussianParentTimeWeight, inv_eq_one_div, div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq]
  have he : Real.exp (-(2 * Real.pi) * v) * Real.exp (2 * Real.pi * v) = 1 := by
    rw [← Real.exp_add]
    rw [show -(2 * Real.pi) * v + 2 * Real.pi * v = 0 by ring, Real.exp_zero]
  nlinarith [mul_pos (Real.exp_pos (-(2 * Real.pi) * v)) (Real.exp_pos (-(2 * Real.pi * v)))]

theorem integrable_gaussianParentTimeWeight : Integrable gaussianParentTimeWeight := by
  have hp : IntegrableOn gaussianParentTimeWeight (Set.Ioi 0) := by
    have hm := (exp_neg_integrableOn_Ioi 0 (show 0 < 2 * Real.pi by positivity)).const_mul 2
    apply hm.mono' continuous_gaussianParentTimeWeight.aestronglyMeasurable
    exact ae_of_all _ (fun v => by
      rw [Real.norm_eq_abs, abs_of_pos (gaussianParentTimeWeight_pos v)]
      exact gaussianParentTimeWeight_le v)
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := gaussianParentTimeWeight)
    (s := Set.Ioi 0)
  have hf : IntegrableOn gaussianParentTimeWeight (Set.Iio 0) := by
    convert hn.mpr hp using 1
    · ext v
      simp [gaussianParentTimeWeight, mul_neg, Real.cosh_neg]
    · ext v
      simp
  have hnonneg := (integrableOn_Ici_iff_integrableOn_Ioi).mpr hp
  simpa only [Set.Iio_union_Ici, integrableOn_univ] using hf.union hnonneg

private theorem gaussianJump_norm_bound {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) : ∃ C : ℝ, ∀ z : ℝ, ‖gaussianJump Q S z‖ ≤ C := by
  let E (a : n → n → Set.Icc (0 : ℝ) 1) : Matrix n n ℂ := ∑ i, ∑ j,
    ((gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) * (a i j : ℝ)) • bohrEntry hQ S i j
  have hE : Continuous E := by dsimp [E]; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_range hE.norm).bddAbove
  refine ⟨C, fun z => ?_⟩
  let a (i j : n) : Set.Icc (0 : ℝ) 1 :=
    ⟨Real.exp (-((hQ.eigenvalues i - hQ.eigenvalues j - z)^2) / 4),
      (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))⟩
  have hj : gaussianJump Q S z = E a := by
    rw [gaussianJump_eq_bohrMultiplier hQ, bohrMultiplier_eq_sum]
  rw [hj]
  exact hC ⟨a, rfl⟩

private theorem realTimeExp_norm_bound {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    ∃ D : ℝ, ∀ v : ℝ, ‖NormedSpace.exp ((Complex.I * (v : ℂ)) • Q)‖ ≤ D := by
  let E (p : n → Metric.closedBall (0 : ℂ) 1) : Matrix n n ℂ :=
    (hQ.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal (fun i => (p i : ℂ)) *
      (hQ.eigenvectorUnitary : Matrix n n ℂ)ᴴ
  have hE : Continuous E := by
    dsimp only [E]
    apply Continuous.mul _ continuous_const
    apply Continuous.mul continuous_const
    exact (continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _)).matrix_diagonal
  obtain ⟨D, hD⟩ := (isCompact_range hE.norm).bddAbove
  refine ⟨D, fun v => ?_⟩
  let p (i : n) : Metric.closedBall (0 : ℂ) 1 :=
    ⟨Complex.exp ((Complex.I * (v : ℂ)) * (hQ.eigenvalues i : ℂ)), by
      simp [Metric.mem_closedBall, Complex.norm_exp, Complex.mul_re]⟩
  rw [exp_smul_spectral hQ]
  exact hD ⟨p, rfl⟩

private theorem gaussianParentGradient_normSq_bound [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S Y : Matrix n n ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v z : ℝ, gaussianHSNormSq (gaussianParentGradient Q S v z Y) ≤ C := by
  obtain ⟨D, hD⟩ := gaussianJump_norm_bound hQ S
  obtain ⟨U, hU⟩ := realTimeExp_norm_bound hQ
  let B := Metric.closedBall (0 : Matrix n n ℂ) U
  let J := Metric.closedBall (0 : Matrix n n ℂ) D
  let E (p : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ) : ℝ :=
    gaussianHSNormSq ((p.1 * p.2.2 * p.2.1) * Y -
      Y * (p.1 * (NormedSpace.exp ((1 / 2 : ℂ) • Q) * p.2.2 *
        NormedSpace.exp ((-1 / 2 : ℂ) • Q)) * p.2.1))
  have hE : Continuous E := by
    apply continuous_gaussianHSNormSq.comp
    fun_prop
  have hK : IsCompact (B ×ˢ (B ×ˢ J)) := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC⟩ := hK.bddAbove_image hE.continuousOn
  refine ⟨max C 0, le_max_right .., fun v z => ?_⟩
  have hW : ‖NormedSpace.exp ((-Complex.I * (v : ℂ)) • Q)‖ ≤ U := by
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using hU (-v)
  apply le_trans _ (le_max_left C 0)
  apply hC
  refine ⟨(NormedSpace.exp ((Complex.I * (v : ℂ)) • Q),
    NormedSpace.exp ((-Complex.I * (v : ℂ)) • Q), gaussianJump Q S z), ?_, rfl⟩
  simp only [B, J, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
  exact ⟨hU v, hW, hD z⟩

private theorem continuous_gaussianParentGradientDensity_v (Q S Y : Matrix n n ℂ) (z : ℝ) :
    Continuous (fun v => gaussianParentGradientDensity Q S Y v z) := by
  apply Continuous.const_mul
  apply continuous_gaussianHSNormSq.comp
  dsimp [gaussianParentGradient, heisenbergTime]
  fun_prop

private theorem gaussianParentFrequencyIntegral_bound_and_continuous [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S Y : Matrix n n ℂ) :
    (∃ C : ℝ, ∀ v, ‖∫ z : ℝ, gaussianParentGradientDensity Q S Y v z‖ ≤ C) ∧
      Continuous (fun v => ∫ z : ℝ, gaussianParentGradientDensity Q S Y v z) := by
  obtain ⟨C, _, hC⟩ := gaussianParentGradient_normSq_bound hQ S Y
  have hbound (v : ℝ) (z : ℝ) : ‖gaussianParentGradientDensity Q S Y v z‖ ≤ C * gaussianWeight z := by
    rw [Real.norm_eq_abs, abs_of_nonneg, gaussianParentGradientDensity, mul_comm C]
    · exact mul_le_mul_of_nonneg_left (hC v z) (gaussianWeight_pos z).le
    · exact mul_nonneg (gaussianWeight_pos z).le (gaussianHSNormSq_nonneg _)
  have hint : Integrable (fun z => C * gaussianWeight z) := integrable_gaussianWeight.const_mul C
  constructor
  · exact ⟨_, fun v => norm_integral_le_of_norm_le hint (ae_of_all _ (hbound v))⟩
  · apply continuous_of_dominated (bound := fun z => C * gaussianWeight z)
      (fun v => (integrable_gaussianParentGradientDensity hQ S Y v).aestronglyMeasurable)
      (fun v => ae_of_all _ (hbound v)) hint
    exact ae_of_all _ (continuous_gaussianParentGradientDensity_v Q S Y)

/-- The literal two integrals in the local parent form are both genuinely
integrable for every finite Hermitian Hamiltonian and input. -/
theorem integrable_gaussianParentProposalTimeIntegrand [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S Y : Matrix n n ℂ) :
    Integrable (fun v => gaussianParentTimeWeight v *
      ∫ z : ℝ, gaussianParentGradientDensity Q S Y v z) := by
  obtain ⟨⟨C, hC⟩, hcont⟩ := gaussianParentFrequencyIntegral_bound_and_continuous hQ S Y
  apply integrable_gaussianParentTimeWeight.smul_bdd C hcont.aestronglyMeasurable
  exact ae_of_all _ hC

private theorem gaussianParentFrequencyIntegral_nonneg (Q S Y : Matrix n n ℂ) (v : ℝ) :
    0 ≤ ∫ z : ℝ, gaussianParentGradientDensity Q S Y v z :=
  integral_nonneg (fun z =>
    mul_nonneg (gaussianWeight_pos z).le (gaussianHSNormSq_nonneg _))

/-- If the integrated form of a proposal is zero, its continuous
frequency-integrated density is zero at each real time, including zero. -/
theorem gaussianParentFrequencyIntegral_eq_zero_of_proposalForm_eq_zero [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S Y : Matrix n n ℂ)
    (hzero : gaussianParentProposalForm Q S Y = 0) (v : ℝ) :
    (∫ z : ℝ, gaussianParentGradientDensity Q S Y v z) = 0 := by
  let F (t : ℝ) := gaussianParentTimeWeight t *
    ∫ z : ℝ, gaussianParentGradientDensity Q S Y t z
  have hnonneg (t : ℝ) : 0 ≤ F t :=
    mul_nonneg (gaussianParentTimeWeight_pos t).le (gaussianParentFrequencyIntegral_nonneg Q S Y t)
  have hcont : Continuous F := continuous_gaussianParentTimeWeight.mul
    (gaussianParentFrequencyIntegral_bound_and_continuous hQ S Y).2
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg
    (integrable_gaussianParentProposalTimeIntegrand hQ S Y)).mp hzero
  have hpoint := (Continuous.ae_eq_iff_eq volume hcont continuous_zero).mp hae
  exact (mul_eq_zero.mp (congrFun hpoint v)).resolve_left (gaussianParentTimeWeight_pos v).ne'

/-- Sum the per-proposal squared-gradient forms without changing the physical
per-site rate. This is the right-hand side of the parent's form representation
in §4.1; comparison with the literal generator is separate. -/
def gaussianParentForm {ι : Type*} [Fintype ι] (Q : Matrix n n ℂ)
    (proposals : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) : ℝ :=
  ∑ a, gaussianParentProposalForm Q (proposals a) Y

theorem gaussianParentForm_nonneg {ι : Type*} [Fintype ι] (Q : Matrix n n ℂ)
    (proposals : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    0 ≤ gaussianParentForm Q proposals Y :=
  Finset.sum_nonneg (fun a _ => gaussianParentProposalForm_nonneg Q (proposals a) Y)

/-- The literal, two-integral Pauli gradient form vanishes precisely on the
complex span of the Gibbs vector. Uses the positive time density and
frequency continuity to recover the original Pauli commutant. -/
theorem gaussianParentForm_pauli_eq_zero_iff (L : ℕ)
    {Q : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ} (hQ : Q.IsHermitian)
    (Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    gaussianParentForm Q (pauliProposals L) Y = 0 ↔
      ∃ c : ℂ, Y = c • gibbsSqrt Q hQ := by
  constructor
  · intro hz
    let R := gibbsSqrt Q hQ
    let U := (gibbsSqrt_posDef Q hQ).isUnit.unit
    let E := U.mulRightLinearEquiv ℂ
    obtain ⟨B, hB⟩ := E.surjective Y
    change B * (U : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) = Y at hB
    rw [show (U : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) = R from
      IsUnit.unit_spec _] at hB
    have hf (a : Site L × Fin 3) : gaussianParentProposalForm Q (pauliProposals L a) Y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        gaussianParentProposalForm_nonneg Q (pauliProposals L a) Y)).mp hz a
          (Finset.mem_univ a)
    have hs : gaussianCommutatorEnergy Q (pauliProposals L) B R = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      have hh := gaussianParentFrequencyIntegral_eq_zero_of_proposalForm_eq_zero hQ _ Y (hf a) 0
      rw [← hB] at hh
      rw [show R = gibbsSqrt Q hQ from rfl] at hh
      simp_rw [gaussianParentGradientDensity_zero hQ] at hh
      exact hh
    obtain ⟨c, hc⟩ := scalar_of_gibbsGaussianPauliCommutatorEnergy_eq_zero L hQ B hs
    exact ⟨c, by rw [← hB, hc, Matrix.smul_mul, one_mul]⟩
  · rintro ⟨c, rfl⟩
    have hgrad (S : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) (v z : ℝ) :
        gaussianParentGradient Q S v z (c • gibbsSqrt Q hQ) = 0 := by
      simp only [gaussianParentGradient, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      change c • gaussianParentGradient Q S v z (gibbsSqrt Q hQ) = 0
      rw [gaussianParentGradient_gibbsSqrt hQ, smul_zero]
    simp [gaussianParentForm, gaussianParentProposalForm, gaussianParentGradientDensity,
      gaussianHSNormSq, hgrad]

end TFIMCKG
