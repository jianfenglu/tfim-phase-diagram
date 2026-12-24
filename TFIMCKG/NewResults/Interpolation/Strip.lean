module

public import TFIMCKG.NewResults.Interpolation.Weighted
public import TFIMCKG.NewResults.Interpolation.Weights

/-! Schatten three-lines on the half-strip of L.2.2. -/

public section

namespace TFIMCKG
open Complex.HadamardThreeLines
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Interpolate an operator-norm bound at real part zero and a
Hilbert–Schmidt bound at real part one half. The interior uniform
bound can depend arbitrarily on the dimension. -/
theorem schattenEven_three_lines (F : ℂ → Matrix n n ℂ)
    (hf : DiffContOnCl ℂ F (verticalStrip 0 (1/2)))
    (hM : ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 (1/2), ‖F z‖ ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hleft : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ a)
    (hright : ∀ z : ℂ, z.re = 1/2 → ‖gaussianVectorizeEquiv n (F z)‖ ≤ b)
    {m : ℕ} (hm : 0 < m) :
    let s := (2 * (m : ℝ))⁻¹
    schattenEven m (F (s : ℂ)) ≤ a^(1 - 2*s) * b^(2*s) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/2 := by
    rw [show s = 1 / (2 * (m : ℝ)) by exact (one_div _).symm]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2*m))
  rcases le_or_gt (schattenEven m (F (s : ℂ))) 0 with h0|hpos
  · exact h0.trans (by positivity)
  obtain ⟨f,w,hop,hhs,hw,hw1,hattain⟩ :=
    exists_schatten_interpolation_weights (F (s : ℂ)) hm hpos
  have hfc (i : n) : DiffContOnCl ℂ (fun z => f i (F z)) (verticalStrip 0 (1/2)) := by
    constructor
    · exact (f i).differentiable.comp_differentiableOn hf.differentiableOn
    · exact (f i).continuous.comp_continuousOn hf.continuousOn
  obtain ⟨M,hM⟩ := hM
  have h := norm_sum_weighted_le_of_strip (fun i z => f i (F z)) w hw hw1 hfc
    ⟨M, fun i z hz => (hop _ _).trans (hM z hz)⟩ ha hb
    (fun z hz i => (hop _ _).trans (hleft z hz))
    (fun z hz => (hhs _).trans (pow_le_pow_left₀ (norm_nonneg _) (hright z hz) 2)) hs hs'
  rw [hattain, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h
  exact h

end TFIMCKG
