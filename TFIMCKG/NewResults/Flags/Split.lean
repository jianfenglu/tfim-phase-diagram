module

public import TFIMCKG.NewResults.Flags.Vertical
public import TFIMCKG.NewResults.Flags.Union

/-!
# Splitting the complete-rod reserve

Appendix J.3.3, p. 124, L5015. The round probability depends only on
the field. The union has exactly the law of the available flags, so the
identities apply to arbitrary tests, including nonmonotone ones.
-/

public section
namespace TFIMCKG

variable {g : ℝ}

private theorem exists_half_probability {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 - (1 - p)^2 = q := by
  refine ⟨1 - Real.sqrt (1 - q), sub_pos.mpr ?_, sub_le_self _ (Real.sqrt_nonneg _), ?_⟩
  · rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact sub_lt_self _ hq
  · rw [sub_sub_cancel, Real.sq_sqrt (sub_nonneg.mpr hq₁), sub_sub_cancel]

theorem exists_two_round_probability (hg : 0 < g) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 - (1 - p)^2 = Real.exp (-4*g) :=
  exists_half_probability (Real.exp_pos _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hg.le))

theorem exists_four_round_probability (hg : 0 < g) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 - (1 - p)^4 = Real.exp (-4*g) := by
  obtain ⟨q, hq, hq₁, he⟩ := exists_two_round_probability hg
  obtain ⟨p, hp, hp₁, rfl⟩ := exists_half_probability hq hq₁
  refine ⟨p, hp, hp₁, ?_⟩
  rw [← he, sub_sub_cancel, ← pow_mul]

variable {R E : Type} [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]

/-- Two independent rounds with a prescribed common probability. -/
theorem reserveWeight_two_rounds (hg : 0 < g) (M : ℕ) (J : E → ℝ) {p : ℝ}
    (_hp : 0 < p) (_hp₁ : p ≤ 1) (heq : 1 - (1 - p)^2 = Real.exp (-4*g))
    (F : (R → Bool) → ℝ) :
    (∑ ω, reserveWeight (graphFKCoupling M J g) ω * F (fullRodFlags ω)) =
      ∑ u, bernoulliProductMass (fun _ => p) u *
        ∑ v, bernoulliProductMass (fun _ => p) v * F (u ⊔ v) := by
  rw [reserveWeight_fullRodFlags hg, ← heq, bernoulliProductMass_two_rounds]

/-- Four independent rounds with a prescribed common probability. -/
theorem reserveWeight_four_rounds (hg : 0 < g) (M : ℕ) (J : E → ℝ) {p : ℝ}
    (_hp : 0 < p) (_hp₁ : p ≤ 1) (heq : 1 - (1 - p)^4 = Real.exp (-4*g))
    (F : (R → Bool) → ℝ) :
    (∑ ω, reserveWeight (graphFKCoupling M J g) ω * F (fullRodFlags ω)) =
      ∑ u, bernoulliProductMass (fun _ => p) u *
        ∑ v, bernoulliProductMass (fun _ => p) v *
          ∑ w, bernoulliProductMass (fun _ => p) w *
            ∑ z, bernoulliProductMass (fun _ => p) z * F (u ⊔ v ⊔ w ⊔ z) := by
  rw [reserveWeight_fullRodFlags hg, ← heq, bernoulliProductMass_four_rounds]

end TFIMCKG
