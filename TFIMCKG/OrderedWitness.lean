module

public import TFIMCKG.SpinBasis
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! The finite-dimensional local-witness argument of §4.1. The input to this
module is an already cut operator and a stable witness; it does not assert
that the original CKG generator supplies either hypothesis with uniform
constants. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix Matrix.Norms.L2Operator ComplexInnerProductSpace

/-- The computational matrix-unit index: output spin configuration, then input. -/
abbrev DoubledSpin (ι : Type*) := SpinConfig ι × SpinConfig ι

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two configurations agree off the cut region. -/
def agreeOffRegion (region : Set ι) (s t : SpinConfig ι) : Prop :=
  ∀ x ∉ region, s x = t x

/-- A cut operator can change neither of its spin indices outside the region. -/
def doubledSupportedIn (region : Set ι) (T : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ) : Prop :=
  ∀ u v, ¬(agreeOffRegion region u.1 v.1 ∧ agreeOffRegion region u.2 v.2) → T u v = 0

/-- Stability means that all modifications inside the region preserve the witness
value when the initial configuration is good. The modified configuration need
not itself be good. -/
def stableOffRegion (region : Set ι) (good : Set (SpinConfig ι)) (F : SpinConfig ι → ℝ) : Prop :=
  ∀ s ∈ good, ∀ t, agreeOffRegion region s t → F s = F t

/-- The operator of left multiplication by the diagonal witness on matrix units. -/
def witnessLeft (F : SpinConfig ι → ℝ) : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ :=
  Matrix.diagonal fun u => (F u.1 : ℂ)

/-- The bad-set projection acts on the output-spin index only, as in §4.1. -/
def witnessBadProjection (good : Set (SpinConfig ι)) :
    Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ := by
  classical
  exact Matrix.diagonal fun u => if u.1 ∈ good then 0 else 1

/-- Matrix double commutator `[A,[T,A]]`, in the sign convention of §4.1. -/
def witnessDoubleCommutator {n : Type*} [Fintype n] (A T : Matrix n n ℂ) : Matrix n n ℂ :=
  A * (T * A - A * T) - (T * A - A * T) * A

/-- Exact matrix-entry identity for the double commutator of the diagonal witness. -/
theorem witnessDoubleCommutator_entry (F : SpinConfig ι → ℝ)
    (T : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ) (u v : DoubledSpin ι) :
    witnessDoubleCommutator (witnessLeft F) T u v =
      -(((F u.1 - F v.1 : ℝ) : ℂ)^2) * T u v := by
  simp only [witnessDoubleCommutator, witnessLeft, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast
  ring

/-- A local cut term's double commutator is supported on pairs of bad output
configurations, equivalently on its two-sided bad-set compression. -/
theorem witnessDoubleCommutator_compress
    (region : Set ι) (good : Set (SpinConfig ι)) (F : SpinConfig ι → ℝ)
    (T : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ)
    (hloc : doubledSupportedIn region T) (hstab : stableOffRegion region good F) :
    witnessDoubleCommutator (witnessLeft F) T =
      witnessBadProjection good * witnessDoubleCommutator (witnessLeft F) T *
        witnessBadProjection good := by
  classical
  ext u v
  simp only [witnessBadProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, witnessDoubleCommutator_entry]
  by_cases h : agreeOffRegion region u.1 v.1 ∧ agreeOffRegion region u.2 v.2
  · by_cases hu : u.1 ∈ good
    · simp [hu, hstab _ hu _ h.1]
    · by_cases hv : v.1 ∈ good
      · have hh : agreeOffRegion region v.1 u.1 := fun x hx => (h.1 x hx).symm
        simp [hu, hv, hstab _ hv _ hh]
      · simp [hu, hv]
  · simp [hloc _ _ h]

omit [DecidableEq ι] in
/-- The bad projection is self-adjoint. -/
theorem witnessBadProjection_isHermitian (good : Set (SpinConfig ι)) :
    (witnessBadProjection good).IsHermitian := by
  classical
  unfold Matrix.IsHermitian witnessBadProjection
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext u
  by_cases hu : u.1 ∈ good <;> simp [hu]

/-- Pointwise unit bound implies operator-norm contraction in the Euclidean
structure of the computational matrix units. -/
theorem witnessLeft_norm_le_one (F : SpinConfig ι → ℝ) (hF : ∀ s, |F s| ≤ 1) :
    ‖witnessLeft F‖ ≤ 1 := by
  rw [witnessLeft, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro u
  simpa [Complex.norm_real, Real.norm_eq_abs] using hF u.1

private theorem norm_commutator_le {n : Type*} [Fintype n] [DecidableEq n] (A T : Matrix n n ℂ) :
    ‖T*A - A*T‖ ≤ 2 * ‖A‖ * ‖T‖ := by
  calc
    ‖T*A - A*T‖ ≤ ‖T*A‖ + ‖A*T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖A‖ + ‖A‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

/-- Dimension-free operator-norm bound for two successive commutators. -/
theorem witnessDoubleCommutator_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (A T : Matrix n n ℂ) : ‖witnessDoubleCommutator A T‖ ≤ 4 * ‖A‖^2 * ‖T‖ := by
  unfold witnessDoubleCommutator
  calc
    _ ≤ 2 * ‖T*A - A*T‖ * ‖A‖ := norm_commutator_le (T*A - A*T) A
    _ ≤ 2 * (2 * ‖A‖ * ‖T‖) * ‖A‖ := by gcongr; exact norm_commutator_le A T
    _ = _ := by ring

/-- The norm of the local cut double commutator is at most four times the
operator norm of the term for a pointwise bounded witness. -/
theorem witnessDoubleCommutator_witness_norm_le (F : SpinConfig ι → ℝ)
    (hF : ∀ s, |F s| ≤ 1) (T : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ) :
    ‖witnessDoubleCommutator (witnessLeft F) T‖ ≤ 4 * ‖T‖ := by
  calc
    _ ≤ _ := witnessDoubleCommutator_norm_le (witnessLeft F) T
    _ ≤ 4 * (1 : ℝ)^2 * ‖T‖ := by gcongr; exact witnessLeft_norm_le_one F hF
    _ = _ := by ring

local notation "euclidAct" => Matrix.toEuclideanCLM (𝕜 := ℂ)

private theorem euclideanCLM_adjoint_eq_of_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    (euclidAct M).adjoint = euclidAct M := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  exact congrArg euclidAct hM.eq

/-- Compressing both sides localizes the Hilbert–Schmidt expectation to the
squared norm of the bad component. The norm here is the actual induced
Euclidean operator norm on the doubled basis. -/
theorem witnessDoubleCommutator_expectation_bound
    (region : Set ι) (good : Set (SpinConfig ι)) (F : SpinConfig ι → ℝ)
    (T : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ) (Ω : EuclideanSpace ℂ (DoubledSpin ι))
    (hF : ∀ s, |F s| ≤ 1)
    (hloc : doubledSupportedIn region T) (hstab : stableOffRegion region good F) :
    ‖⟪Ω, euclidAct (witnessDoubleCommutator (witnessLeft F) T) Ω⟫‖ ≤
      4 * ‖T‖ * ‖euclidAct (witnessBadProjection good) Ω‖ ^ 2 := by
  let D := witnessDoubleCommutator (witnessLeft F) T
  let P := witnessBadProjection good
  let v := euclidAct P Ω
  have hc : D = P * D * P := witnessDoubleCommutator_compress region good F T hloc hstab
  have hDv : euclidAct D Ω = euclidAct P (euclidAct D v) := by
    simpa only [map_mul, mul_apply_eq_comp, v] using
      congrArg (fun X => euclidAct X Ω) hc
  have hP := euclideanCLM_adjoint_eq_of_hermitian (witnessBadProjection_isHermitian good)
  change ‖⟪Ω, euclidAct D Ω⟫‖ ≤ 4 * ‖T‖ * ‖v‖ ^ 2
  rw [hDv, ← hP]
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ‖⟪v, euclidAct D v⟫‖ ≤ _
  calc
    _ ≤ ‖v‖ * ‖euclidAct D v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖D‖ * ‖v‖) := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM D]
      exact mul_le_mul_of_nonneg_left ((euclidAct D).le_opNorm v) (norm_nonneg _)
    _ ≤ ‖v‖ * ((4 * ‖T‖) * ‖v‖) := by
      gcongr
      exact witnessDoubleCommutator_witness_norm_le F hF T
    _ = _ := by ring

omit [DecidableEq ι] in
/-- A real diagonal witness gives a self-adjoint doubled operator. -/
theorem witnessLeft_isHermitian (F : SpinConfig ι → ℝ) :
    (witnessLeft F).IsHermitian := by
  unfold Matrix.IsHermitian witnessLeft
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext u
  simp

private theorem witnessDoubleCommutator_add_sub {n : Type*} [Fintype n] [DecidableEq n]
    (A G T : Matrix n n ℂ) :
    witnessDoubleCommutator A G =
      witnessDoubleCommutator A T + witnessDoubleCommutator A (G - T) := by
  simp only [witnessDoubleCommutator, sub_mul, mul_sub]
  abel

private theorem witnessDoubleCommutator_expectation_eq_twice
    {n : Type*} [Fintype n] [DecidableEq n] {A G : Matrix n n ℂ}
    (hA : A.IsHermitian) (hG : G.IsHermitian) (Ω : EuclideanSpace ℂ n)
    (hΩ : euclidAct G Ω = 0) :
    ⟪Ω, euclidAct (witnessDoubleCommutator A G) Ω⟫ =
      2 * ⟪euclidAct A Ω, euclidAct G (euclidAct A Ω)⟫ := by
  let a := euclidAct A
  let g := euclidAct G
  have hΩ' : g Ω = 0 := hΩ
  have ha : a.adjoint = a := euclideanCLM_adjoint_eq_of_hermitian hA
  have hg : g.adjoint = g := euclideanCLM_adjoint_eq_of_hermitian hG
  simp only [witnessDoubleCommutator, map_sub, map_mul]
  change ⟪Ω, (a * (g * a - a * g) - (g * a - a * g) * a) Ω⟫ = _
  simp only [sub_apply, mul_apply_eq_comp, hΩ', map_zero,
    sub_zero, inner_sub_right]
  have h₁ : ⟪Ω, a (g (a Ω))⟫ = ⟪a Ω, g (a Ω)⟫ := by
    simpa only [ha] using ContinuousLinearMap.adjoint_inner_right a Ω (g (a Ω))
  have h₀ : ⟪Ω, g (a (a Ω))⟫ = 0 := by
    simpa [hg, hΩ'] using ContinuousLinearMap.adjoint_inner_right g Ω (a (a Ω))
  rw [h₁, h₀]
  ring

/-- The local two-piece variational numerator bound in §4.1, before summing over
sites or choosing the witness. Uses no thermodynamic or mixing hypothesis. -/
theorem orderedWitness_local_variational_bound
    (region : Set ι) (good : Set (SpinConfig ι)) (F : SpinConfig ι → ℝ)
    (G T : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ) (Ω : EuclideanSpace ℂ (DoubledSpin ι))
    (hF : ∀ s, |F s| ≤ 1) (hloc : doubledSupportedIn region T)
    (hstab : stableOffRegion region good F) (hG : G.IsHermitian)
    (hΩ : euclidAct G Ω = 0) (hunit : ‖Ω‖ = 1) :
    2 * (⟪euclidAct (witnessLeft F) Ω,
      euclidAct G (euclidAct (witnessLeft F) Ω)⟫).re ≤
      4 * ‖T‖ * ‖euclidAct (witnessBadProjection good) Ω‖ ^ 2 +
        4 * ‖G - T‖ := by
  let A := witnessLeft F
  let x := euclidAct A Ω
  let D := witnessDoubleCommutator A
  have hmain : ⟪Ω, euclidAct (D G) Ω⟫ = 2 * ⟪x, euclidAct G x⟫ :=
    witnessDoubleCommutator_expectation_eq_twice (witnessLeft_isHermitian F) hG Ω hΩ
  have hre : (⟪Ω, euclidAct (D G) Ω⟫).re =
      2 * (⟪x, euclidAct G x⟫).re := by
    rw [hmain, Complex.mul_re]
    simp
  have herr : ‖⟪Ω, euclidAct (D (G - T)) Ω⟫‖ ≤ 4 * ‖G - T‖ := by
    calc
      _ ≤ ‖Ω‖ * ‖euclidAct (D (G - T)) Ω‖ := norm_inner_le_norm _ _
      _ ≤ ‖Ω‖ * (‖D (G - T)‖ * ‖Ω‖) := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM (D (G - T))]
        exact mul_le_mul_of_nonneg_left ((euclidAct (D (G - T))).le_opNorm Ω)
          (norm_nonneg _)
      _ ≤ _ := by
        simp only [hunit, one_mul, mul_one]
        exact witnessDoubleCommutator_witness_norm_le F hF (G - T)
  change 2 * (⟪x, euclidAct G x⟫).re ≤ _
  rw [← hre]
  have hs : D G = D T + D (G - T) := witnessDoubleCommutator_add_sub A G T
  rw [hs, map_add, add_apply, inner_add_right, Complex.add_re]
  exact add_le_add
    ((Complex.re_le_norm _).trans (witnessDoubleCommutator_expectation_bound region good F T Ω hF hloc hstab))
    ((Complex.re_le_norm _).trans herr)

end TFIMCKG
