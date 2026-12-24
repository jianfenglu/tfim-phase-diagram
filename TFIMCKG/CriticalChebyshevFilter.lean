module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Scalar spectral filter from Proposition 5.4 of the pinned manuscript. -/

@[expose] public noncomputable section

namespace TFIMCKG

open Polynomial Polynomial.Chebyshev

/-- Evaluation of the normalized shifted Chebyshev polynomial for the
threshold `1 - κ`. -/
def criticalChebyshevFilter (m : ℕ) (κ v : ℝ) : ℝ :=
  (T ℝ (m : ℤ)).eval (2 * v / (1 - κ) - 1) /
    (T ℝ (m : ℤ)).eval ((1 + κ) / (1 - κ))

/-- Normalization, full spectral-interval bound, and quantitative rejection
on the lower interval. No spectral or locality premise is used here. -/
theorem criticalChebyshevFilter_bounds (m : ℕ) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) :
    criticalChebyshevFilter m κ 1 = 1 ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1, |criticalChebyshevFilter m κ v| ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) (1 - κ),
      |criticalChebyshevFilter m κ v| ≤
        2 * Real.exp (-(m : ℝ) * Real.arcosh ((1 + κ) / (1 - κ)))) := by
  let a := (1 + κ) / (1 - κ)
  let d := (T ℝ (m : ℤ)).eval a
  have hden : 0 < 1 - κ := sub_pos.mpr h1
  have ha : 1 ≤ a := (le_div_iff₀ hden).mpr (by linarith)
  have hd : d = Real.cosh ((m : ℝ) * Real.arcosh a) := by
    dsimp [d]
    conv_lhs => rw [← Real.cosh_arcosh ha]
    rw [T_real_cosh, Int.cast_natCast]
  have hd1 : 1 ≤ d := hd ▸ Real.one_le_cosh _
  have hdp : 0 < d := lt_of_lt_of_le zero_lt_one hd1
  have heq : 2 * (1 : ℝ) / (1 - κ) - 1 = a := by
    dsimp [a]
    field_simp
    ring
  have hsmall (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 - κ) :
      |(T ℝ (m : ℤ)).eval (2 * v / (1 - κ) - 1)| ≤ 1 := by
    apply abs_eval_T_real_le_one
    rw [abs_le]
    constructor
    · have hh : 0 ≤ 2 * v / (1 - κ) := by positivity
      linarith
    · have hh : 2 * v / (1 - κ) ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
      linarith
  constructor
  · unfold criticalChebyshevFilter
    rw [heq]
    exact div_self hdp.ne'
  constructor
  · intro v hv
    unfold criticalChebyshevFilter
    rw [abs_div, abs_of_pos hdp, div_le_one hdp]
    by_cases hlow : v ≤ 1 - κ
    · exact (hsmall v hv.1 hlow).trans hd1
    · let x := 2 * v / (1 - κ) - 1
      have hx1 : 1 ≤ x := by
        have hh : 2 ≤ 2 * v / (1 - κ) := (le_div_iff₀ hden).mpr (by linarith)
        dsimp [x]
        linarith
      have hxa : x ≤ a := by
        rw [← heq]
        dsimp [x]
        gcongr
        exact hv.2
      change |(T ℝ (m : ℤ)).eval x| ≤ d
      rw [hd]
      conv_lhs => rw [← Real.cosh_arcosh hx1, T_real_cosh, Int.cast_natCast]
      rw [abs_of_pos (Real.cosh_pos _)]
      apply Real.cosh_le_cosh.mpr
      have hmx : 0 ≤ (m : ℝ) * Real.arcosh x := mul_nonneg (Nat.cast_nonneg _) (Real.arcosh_nonneg hx1)
      have hma : 0 ≤ (m : ℝ) * Real.arcosh a := mul_nonneg (Nat.cast_nonneg _) (Real.arcosh_nonneg ha)
      rw [abs_of_nonneg hmx, abs_of_nonneg hma]
      exact mul_le_mul_of_nonneg_left ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr hxa)
        (Nat.cast_nonneg _)
  · intro v hv
    unfold criticalChebyshevFilter
    rw [abs_div, abs_of_pos hdp]
    change _ / d ≤ 2 * Real.exp (-(m : ℝ) * Real.arcosh a)
    let z := (m : ℝ) * Real.arcosh a
    have hlo : Real.exp z / 2 ≤ d := by
      rw [hd, Real.cosh_eq]
      have := Real.exp_pos (-z)
      change Real.exp z / 2 ≤ (Real.exp z + Real.exp (-z)) / 2
      linarith
    calc
      _ ≤ 1 / d := div_le_div_of_nonneg_right (hsmall v hv.1 hv.2) hdp.le
      _ ≤ 1 / (Real.exp z / 2) := one_div_le_one_div_of_le (by positivity) hlo
      _ = 2 * Real.exp (-(m : ℝ) * Real.arcosh a) := by
        rw [neg_mul]
        change _ = 2 * Real.exp (-z)
        rw [Real.exp_neg]
        ring

/-- The filter decays exponentially in degree times the square root of the
spectral cutoff. In Proposition 5.4 this is the reason a cutoff of order
`(log L / m)^2`, rather than `log L / m`, suffices. -/
theorem criticalChebyshevFilter_sqrt_decay (m : ℕ) {κ v : ℝ}
    (h0 : 0 ≤ κ) (h1 : κ < 1) (hv : v ∈ Set.Icc (0 : ℝ) (1 - κ)) :
    |criticalChebyshevFilter m κ v| ≤ 2 * Real.exp (-(m : ℝ) * Real.sqrt κ) := by
  have hd : 0 < 1 - κ := sub_pos.mpr h1
  let a := (1 + κ) / (1 - κ)
  have ha : 1 ≤ a := (le_div_iff₀ hd).mpr (by linarith)
  have hExp : Real.exp κ ≤ (1 : ℝ) / (1 - κ) := by
    apply (le_div_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg κ) (Real.exp_pos κ).le
    simpa [← Real.exp_add] using h
  have hCosh : Real.cosh (Real.sqrt κ) ≤ a := calc
    _ ≤ Real.exp ((Real.sqrt κ) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ ≤ Real.exp κ := by rw [Real.sq_sqrt h0]; exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / (1 - κ) := hExp
    _ ≤ a := div_le_div_of_nonneg_right (by linarith) hd.le
  have hRoot : Real.sqrt κ ≤ Real.arcosh a := by
    have hc := hCosh.trans_eq (Real.cosh_arcosh ha).symm
    simpa [abs_of_nonneg (Real.sqrt_nonneg κ), abs_of_nonneg (Real.arcosh_nonneg ha)]
      using Real.cosh_le_cosh.mp hc
  refine ((criticalChebyshevFilter_bounds m h0 h1).2.2 v hv).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hRoot (neg_nonpos.mpr (Nat.cast_nonneg m)))

/-- The scalar filter is represented by a polynomial of the required
degree. This is the interface for the spatial propagation estimate. -/
theorem exists_polynomial_eval_criticalChebyshevFilter (m : ℕ) (κ : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ ∀ v, p.eval v = criticalChebyshevFilter m κ v := by
  let d := (T ℝ (m : ℤ)).eval ((1 + κ) / (1 - κ))
  let q : ℝ[X] := C (2 / (1 - κ)) * X - 1
  let p : ℝ[X] := C d⁻¹ * (T ℝ (m : ℤ)).comp q
  have hq : q.natDegree ≤ 1 := by
    dsimp [q]
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  refine ⟨p, (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_), ?_⟩
  · rw [natDegree_T, Int.natAbs_natCast]
    simpa using Nat.mul_le_mul_left m hq
  · intro v
    simp only [p, q, d, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one,
      criticalChebyshevFilter]
    rw [show (2 : ℝ) / (1 - κ) * v = 2 * v / (1 - κ) by ring]
    simp only [div_eq_mul_inv, mul_comm]

end TFIMCKG
