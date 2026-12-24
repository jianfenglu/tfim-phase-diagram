module

public import TFIMCKG.OrderedWitnessGibbs
public import Mathlib.Analysis.Complex.Exponential

/-! Asymptotic bookkeeping for the ordered variational estimate. -/

@[expose] public section

namespace TFIMCKG

/-- Absorb the area factor into half of the exponential rate. -/
theorem square_mul_exp_neg_le (c x : ℝ) (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(c*x)) ≤ (8/c^2) * Real.exp (-(c*x/2)) := by
  have h := Real.pow_div_factorial_le_exp (c*x/2) (show 0 ≤ c*x/2 by positivity) 2
  norm_num [Nat.factorial] at h
  have hh : x^2 ≤ (8/c^2) * Real.exp (c*x/2) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_ne_zero hc.ne')).2
    nlinarith
  have he : Real.exp (c*x/2) * Real.exp (-(c*x)) = Real.exp (-(c*x/2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ((8/c^2) * Real.exp (c*x/2)) * Real.exp (-(c*x)) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, he]

/-- The site-count factor and the bad-event denominator do not change the
exponential type of the conditional ordered Rayleigh estimate. -/
theorem ordered_rate_envelope (c x M P E p ε : ℝ) (hc : 0 < c) (hx : 0 ≤ x)
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hE : 0 ≤ E) (hp0 : 0 ≤ p) (he0 : 0 ≤ ε)
    (hp : p ≤ P * Real.exp (-(c*x))) (he : ε ≤ E * Real.exp (-(c*x)))
    (hhalf : p ≤ 1/2) :
    2*x^2*(M*p+ε)/(1-p) ≤ (32*(M*P+E)/c^2) * Real.exp (-(c*x/2)) := by
  have hmp : M * p + ε ≤ (M*P+E) * Real.exp (-(c*x)) := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hp hM) he
    simpa [add_mul, mul_assoc] using h
  calc
    _ ≤ 2*x^2*(M*p+ε)/(1/2) := by
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 4*x^2*(M*p+ε) := by ring
    _ ≤ 4*x^2*((M*P+E)*Real.exp (-(c*x))) :=
      mul_le_mul_of_nonneg_left hmp (by positivity)
    _ = (4*(M*P+E))*(x^2*Real.exp (-(c*x))) := by ring
    _ ≤ (4*(M*P+E))*((8/c^2)*Real.exp (-(c*x/2))) :=
      mul_le_mul_of_nonneg_left (square_mul_exp_neg_le c x hc hx) (by positivity)
    _ = _ := by ring

open scoped Matrix Matrix.Norms.L2Operator

/-- Uniform exponential upper estimate on a square, conditional on precisely
the witness, cut, and two exponential estimates used in the ordered proof.
The theorem does not assert those inputs for the CKG parent. -/
theorem orderedWitness_square_exponential_bound
    (L : ℕ) {Q : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ}
    (hQ : Q.IsHermitian)
    (region : Site L → Set (Site L)) (good : Set (SpinConfig (Site L)))
    (F : SpinConfig (Site L) → ℝ)
    (G T : Site L → Matrix (DoubledSpin (Site L)) (DoubledSpin (Site L)) ℂ)
    (M ε c P E : ℝ)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hc : 0 < c) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hF : ∀ s, |F s| ≤ 1) (hUnit : ∀ s ∈ good, |F s| = 1)
    (hCenter : (gibbsState Q hQ * Matrix.diagonal (fun s => (F s : ℂ))).trace = 0)
    (hSupport : ∀ i, doubledSupportedIn (region i) (T i))
    (hStable : ∀ i, stableOffRegion (region i) good F)
    (hHerm : ∀ i, (G i).IsHermitian)
    (hNull : ∀ i, Matrix.toEuclideanCLM (𝕜 := ℂ) (G i) (orderedGibbsVector Q hQ) = 0)
    (hCutNorm : ∀ i, ‖T i‖ ≤ M) (hCutError : ∀ i, ‖G i - T i‖ ≤ ε)
    (hhalf : orderedGibbsBadMass Q hQ good ≤ 1/2)
    (hbad : orderedGibbsBadMass Q hQ good ≤ P * Real.exp (-(c*(L : ℝ))))
    (herr : ε ≤ E * Real.exp (-(c*(L : ℝ)))) :
    sInf (orderedRayleighSet (∑ i, G i) (orderedGibbsVector Q hQ)) ≤
      (32*(M*P+E)/c^2) * Real.exp (-(c*(L : ℝ)/2)) := by
  have hp : orderedGibbsBadMass Q hQ good < 1 := by linarith
  have hb := orderedGibbsWitness_global_rayleigh_bound
    hQ region good F G T M ε hM hε hF hUnit hCenter hSupport hStable hHerm
    hNull hCutNorm hCutError hp
  rw [card_site] at hb
  push_cast at hb
  exact hb.trans (ordered_rate_envelope c (L : ℝ) M P E
    (orderedGibbsBadMass Q hQ good) ε hc (by positivity) hM hP hE
    (orderedGibbsBadMass_nonneg hQ good) hε hbad herr hhalf)

end TFIMCKG
