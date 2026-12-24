module
public import TFIMCKG.OrderedFiniteContourPeierls

/-! The subcritical contour-word sum is exponentially small once
the shortest contour is a positive multiple of the side length
and the number of starting points is only polynomial. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem ordered_peierls_exponential_envelope (q a P : ℝ)
    (hq : 0<q) (h3 : 3*q<1) (ha : 0<a) (hP : 0<P) :
    ∃ D d : ℝ, 0<D ∧ 0<d ∧
      ∀ L N M : ℕ, a*(L:ℝ)≤N → (M:ℝ)≤P*(L:ℝ)^2 →
      (M:ℝ)*(3*q)^N/(1-3*q) ≤ D*Real.exp (-(d*(L:ℝ))) := by
  let ρ : ℝ := -(Real.log (3*q))
  let c := a*ρ
  have hq3 : 0<3*q := by positivity
  have hρ : 0<ρ := neg_pos.mpr (Real.log_neg hq3 h3)
  have hc : 0<c := mul_pos ha hρ
  have hDen : 0<1-3*q := sub_pos.mpr h3
  refine ⟨(P/(1-3*q))*(8/c^2),c/2,by positivity,by positivity,?_⟩
  intro L N M hN hM
  have he : (3*q)^N=Real.exp (-ρ*(N:ℝ)) := by
    unfold ρ
    rw [neg_neg,mul_comm (Real.log (3*q)) (N:ℝ),Real.exp_nat_mul,Real.exp_log hq3]
  have hPow : (3*q)^N≤Real.exp (-(c*(L:ℝ))) := by
    rw [he]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hN hρ.le
    unfold c
    nlinarith only [h]
  have hSafe := square_mul_exp_neg_le c (L:ℝ) hc (Nat.cast_nonneg L)
  calc
    _ ≤ (P*(L:ℝ)^2*Real.exp (-(c*(L:ℝ))))/(1-3*q) :=
      div_le_div_of_nonneg_right
        (mul_le_mul hM hPow (pow_nonneg hq3.le _) (by positivity)) hDen.le
    _ = (P/(1-3*q))*((L:ℝ)^2*Real.exp (-(c*(L:ℝ)))) := by ring
    _ ≤ (P/(1-3*q))*((8/c^2)*Real.exp (-(c*(L:ℝ)/2))) :=
      mul_le_mul_of_nonneg_left hSafe (by positivity)
    _ = _ := by ring_nf

end TFIMCKG
