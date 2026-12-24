module
public import TFIMCKG.OrderedAnnulusRadiusSchedule

/-! Turn the explicit physical bill into an inverse polynomial of
any prescribed degree, using the fixed positive annular step. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem orderedAnnulus_polynomial_bill
    (p A w n : ℕ) (C c D g : ℝ)
    (hw : 0<w) (hn : 1≤n) (hC : 0≤C) (hc : 0≤c) (hg : 0≤g) (hD : (p:ℝ)+2≤c*D) :
    let B := (A+1)*n
    let N := orderedAnnulusRounds n w
    let a := orderedAnnulusWindowSize D n
    let k := 1/(8*(w:ℝ))
    (N:ℝ)*(8*(n:ℝ))*C*Real.exp (-c*(a:ℝ))+
      Real.exp (-(k*Real.sqrt (n:ℝ)))*(((2*(2*B+2*B+2):ℕ):ℝ)*(1+2*g)) ≤
    (8*C+(((2*(p+1)).factorial:ℕ):ℝ)/k^(2*(p+1))*(8*((A:ℝ)+1)+4)*(1+2*g)) /
      (n:ℝ)^p := by
  intro B N a k
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := zero_lt_one.trans_le hn'
  have hnN : N≤n := Nat.div_le_self _ _
  have hNR : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hnN
  have hk : 0<k := by unfold k; positivity
  have hFace₀ := orderedAnnulus_badProfile_power (D:=D) hc hn
  have hFace₁ : Real.exp (-c*(a:ℝ)) ≤ (n:ℝ)^(-((p:ℝ)+2)) :=
    hFace₀.trans (Real.rpow_le_rpow_of_exponent_le hn' (by nlinarith only [hD]))
  have hCancel : (n:ℝ)^2*(n:ℝ)^(-((p:ℝ)+2))=1/(n:ℝ)^p := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_add hn₀]
    push_cast
    rw [show (2:ℝ)+(-((p:ℝ)+2))=-(p:ℝ) by ring, Real.rpow_neg hn₀.le,Real.rpow_natCast,one_div]
  have hFace : (N:ℝ)*(8*(n:ℝ))*C*Real.exp (-c*(a:ℝ)) ≤ 8*C/(n:ℝ)^p := by
    calc
      _ ≤ ((n:ℝ)*(8*(n:ℝ))*C)*(n:ℝ)^(-((p:ℝ)+2)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNR (by positivity)) hC)
          hFace₁ (Real.exp_nonneg _) (by positivity)
      _ = (8*C)*((n:ℝ)^2*(n:ℝ)^(-((p:ℝ)+2))) := by ring
      _ = _ := by rw [hCancel]; ring
  have hLin : (((2*(2*B+2*B+2):ℕ):ℝ)*(1+2*g)) ≤
      (n:ℝ)*(8*((A:ℝ)+1)+4)*(1+2*g) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold B
    push_cast
    nlinarith only [hn']
  have hExp := orderedAnnulus_exp_sqrt_inverse_power n (p+1) hk hn
  have hStop : Real.exp (-(k*Real.sqrt (n:ℝ)))*(((2*(2*B+2*B+2):ℕ):ℝ)*(1+2*g)) ≤
      (((2*(p+1)).factorial:ℕ):ℝ)/k^(2*(p+1))*(8*((A:ℝ)+1)+4)*(1+2*g)/(n:ℝ)^p := by
    apply (mul_le_mul hExp hLin (by positivity) (by positivity)).trans_eq
    rw [pow_succ _ p]
    field_simp <;> ring
  exact (add_le_add hFace hStop).trans_eq (by rw [← add_div])

end TFIMCKG
