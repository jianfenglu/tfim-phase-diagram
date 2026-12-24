module

public import TFIMCKG.NewResults.Charge.Gap
public import TFIMCKG.NewResults.Charge.Tails

/-!
# Discarding the two large-component tails

Appendix I.6.1, L4736–4748 and L4753. Draw two parity graphs
independently. The exceptional mass is charged once for each
graph before the reserve is used.
-/

public section
namespace TFIMCKG
open scoped Classical

private theorem pair_integral_lower {X : Type} [Fintype X] (μ : X → ℝ) (A B H : X → Prop)
    (w : X → X → ℝ) {c t a b : ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (h₀ : 0 < ∑ x, μ x) (hc : 0 ≤ c)
    (ha : orderedMeasuredEventMass μ A = a * ∑ x, μ x)
    (hb : orderedMeasuredEventMass μ B = b * ∑ x, μ x)
    (ht : orderedMeasuredEventMass μ H ≤ t * ∑ x, μ x)
    (hw : ∀ x y, 0 ≤ w x y)
    (h : ∀ x y, μ x ≠ 0 → μ y ≠ 0 → A x → B y → ¬ H x → ¬ H y → c ≤ w x y) :
    (a*b-2*t) * c * (∑ x, μ x)^2 ≤ ∑ x, ∑ y, μ x * μ y * w x y := by
  have he : (orderedMeasuredEventMass μ A * orderedMeasuredEventMass μ B -
       (orderedMeasuredEventMass μ H * (∑ x, μ x) + (∑ x, μ x) * orderedMeasuredEventMass μ H)) *
      c ≤ ∑ x, ∑ y, μ x * μ y * w x y := by
    simp only [orderedMeasuredEventMass,Finset.sum_mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hu := mul_nonneg (hμ x) (hμ y)
    have hv := mul_nonneg hu (hw x y)
    by_cases hx : μ x = 0
    · simp [hx,mul_ite]
    by_cases hy : μ y = 0
    · simp [hy]
    by_cases ha' : A x ∧ B y ∧ ¬ H x ∧ ¬ H y
    · rcases ha' with ⟨hA,hB,hx',hy'⟩
      simpa [hA,hB,hx',hy'] using mul_le_mul_of_nonneg_left (h x y hx hy hA hB hx' hy') hu
    · refine (mul_nonpos_of_nonpos_of_nonneg ?_ hc).trans hv
      rw [sub_nonpos]
      have hL := mul_nonneg (show 0 ≤ if H x then μ x else 0 from ite_nonneg (hμ x) le_rfl)
        (hμ y)
      have hR := mul_nonneg (hμ x)
        (show 0 ≤ if H y then μ y else 0 from ite_nonneg (hμ y) le_rfl)
      by_cases hAB : A x ∧ B y
      · rw [ite_eq_left hAB.1,ite_eq_left hAB.2]
        by_cases hx' : H x
        · rw [ite_eq_left hx']
          exact le_add_of_nonneg_right hR
        · have hy' : H y := by tauto
          rw [ite_eq_left hy']
          exact le_add_of_nonneg_left hL
      · refine le_trans ?_ (add_nonneg hL hR)
        by_cases hA : A x
        · rw [ite_eq_right (show ¬ B y by tauto),mul_zero]
        · rw [ite_eq_right hA,zero_mul]
  rw [ha,hb] at he
  refine le_trans ?_ he
  rw [mul_right_comm _ c]
  refine mul_le_mul_of_nonneg_right ?_ hc
  linarith only [mul_le_mul_of_nonneg_right ht h₀.le]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (s d : E → V) {J : E → ℝ}

theorem cover_sub_signedRatio_lower (hJ : 0 ≤ J) (p q : E → Bool) (k : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ P R,
      binaryIncidence s d (binaryBit ∘ P) = 0 → binaryIncidence s d (binaryBit ∘ R) = 0 →
      (seamCharge P p = 1 ∧ seamCharge P q = 0) →
      (seamCharge R p = 1 ∧ seamCharge R q = 1) →
      chargedCount s d P p ≤ k → chargedCount s d R p ≤ k →
      c ≤ orderedMeasuredEventMass (reserveWeight J) (coverMismatch s d p P R)) :
    let x := signedRatio s d J p
    let y := signedRatio s d J q
    let z := signedRatio s d J (exteriorSpinXor p q)
    ((1-x+y-z)/4 * ((1-x-y+z)/4) - 2*(1-x)^(k+1)) * c ≤
      sheetPartition s d J p 0 0 / Real.exp (2 * fieldLogZ s d J 0) - x := by
  intro x y z
  apply (mul_le_mul_iff_left₀ (pow_pos (sum_cycleMass_pos s d J) 2)).mp
  rw [cover_sub_signedRatio]
  obtain ⟨ha,hb⟩ := charge_fourier s d J p q
  refine pair_integral_lower (cycleMass s d J)
    (fun P => seamCharge P p = 1 ∧ seamCharge P q = 0)
    (fun R => seamCharge R p = 1 ∧ seamCharge R q = 1)
    (fun P => k+1 ≤ chargedCount s d P p) _ (cycleMass_nonneg s d J hJ)
    (sum_cycleMass_pos s d J) hc ?_ ?_ (chargedCount_tail s d hJ p (k+1))
    (fun _ _ => orderedMeasuredEventMass_nonneg _ (reserveWeight_nonneg J) _) ?_
  · unfold x y z
    linarith only [ha]
  · unfold x y z
    linarith only [hb]
  · have he (P) (hP : cycleMass s d J P ≠ 0) :
        binaryIncidence s d (binaryBit ∘ P) = 0 := by
      by_contra hh
      exact hP (ite_eq_right hh)
    intro P R hP hR h₁ h₂ h₃ h₄
    exact h P R (he P hP) (he R hR) h₁ h₂ (by omega) (by omega)

end TFIMCKG
