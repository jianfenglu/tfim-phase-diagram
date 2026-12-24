module
public import TFIMCKG.PhysicalPolynomialSignal

/-! Turning scalar heat moments into the filter correlator without any volume
factor. This lemma uses only the scalar recurrence for shifted Chebyshev
modes, not the geometry of a finite-range gate circuit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Polynomial
variable {L : ℕ}

theorem shifted_chebyshev_read_from_power_moments (M : TFIMCellOp L)
    (A Y : TFIMCellHilbert L) (m : ℕ) (D : ℝ) (hD : 0≤D)
    (hp : ∀ k≤m, ‖inner ℂ A ((M^k) Y)-inner ℂ A Y‖≤D) :
    ∀ n k : ℕ, n+k≤m →
    ‖inner ℂ A ((M^k * aeval (2*M-1) (Chebyshev.T ℤ (n:ℤ))) Y) -
      inner ℂ A Y‖ ≤ 7^n*D := by
  let G : ℕ → TFIMCellOp L := fun n => aeval (2*M-1) (Chebyshev.T ℤ (n:ℤ))
  let F : ℕ → ℕ → ℂ := fun n k=>inner ℂ A ((M^k*G n) Y)-inner ℂ A Y
  have hG0 : G 0=1 := by simp [G]
  have hG1 : G 1=2*M-1 := by simp [G]
  have hGn (n : ℕ) : G (n+2) = (2*(2*M-1))*G (n+1) - G n := by
    have hidx : ((n+2:ℕ):ℤ)=(n:ℤ)+2 := by push_cast; rfl
    have hidx' : (n:ℤ)+1=((n+1:ℕ):ℤ) := by push_cast; rfl
    simp only [G,hidx,Chebyshev.T_add_two,hidx',map_sub,aeval_mul,aeval_X,map_ofNat]
  have hf0 (k : ℕ) : F 0 k = inner ℂ A ((M^k) Y)-inner ℂ A Y := by simp [F,hG0]
  have hf1 (k : ℕ) : F 1 k=2*F 0 (k+1)-F 0 k := by
    have hm : M^k*G 1=2 • M^(k+1)-M^k := by
      simp only [hG1,pow_succ,two_nsmul,two_mul,mul_sub,mul_add,mul_one]
    simp only [F,hm,hG0,mul_one,two_nsmul,sub_apply,
      add_apply,inner_sub_right,inner_add_right]
    ring
  have hfn (n k : ℕ) : F (n+2) k =
      4*F (n+1) (k+1)-2*F (n+1) k-F n k := by
    have hm : M^k*G (n+2)=4 • (M^(k+1)*G (n+1))-2 • (M^k*G (n+1))-M^k*G n := by
      simp only [hGn,pow_succ,show (4:ℕ)=2+2 by decide,add_nsmul,two_nsmul,two_mul,
        mul_sub,sub_mul,add_mul,mul_add,mul_one,mul_assoc]
    simp only [F,hm,show (4:ℕ)=2+2 by decide,add_nsmul,two_nsmul,
      sub_apply,add_apply,inner_sub_right,inner_add_right]
    ring
  change ∀ n k : ℕ, n+k≤m → ‖F n k‖≤7^n*D
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      intro k hk
      simpa only [hf0,pow_zero,one_mul] using hp k (by omega)
  | one =>
      intro k hk
      rw [hf1]
      have u : ‖F 0 (k+1)‖ ≤ D := by rw [hf0]; exact hp _ (by omega)
      have v : ‖F 0 k‖ ≤ D := by rw [hf0]; exact hp _ (by omega)
      have h2 : ‖(2:ℂ)*F 0 (k+1)‖≤2*D := by
        rw [norm_mul,Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left u (by norm_num)
      have hh := (norm_sub_le (2*F 0 (k+1)) (F 0 k)).trans (add_le_add h2 v)
      norm_num at hh ⊢
      linarith
  | more n h0 h1 =>
      intro k hk
      have u := h1 (k+1) (by omega)
      have v := h1 k (by omega)
      have w := h0 k (by omega)
      rw [hfn]
      have h4 : ‖(4:ℂ)*F (n+1) (k+1)‖ ≤ 4*(7^(n+1)*D) := by
        rw [norm_mul,Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left u (by norm_num)
      have h2 : ‖(2:ℂ)*F (n+1) k‖ ≤ 2*(7^(n+1)*D) := by
        rw [norm_mul,Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left v (by norm_num)
      have hh := (norm_sub_le (4*F (n+1) (k+1)-2*F (n+1) k) (F n k)).trans
        (add_le_add ((norm_sub_le (4*F (n+1) (k+1)) (2*F (n+1) k)).trans
          (add_le_add h4 h2)) w)
      rw [pow_succ 7 (n+1)]
      rw [pow_succ 7 n] at hh ⊢
      linarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤7) n) hD]

/-- A volume-free propagation bound on integer heat clocks 0 through m
pays any normalized bounded spectral filter of degree at most m. -/
theorem bounded_polynomial_read_from_power_moments (M : TFIMCellOp L)
    (A Y : TFIMCellHilbert L) (P : ℝ[X]) (m : ℕ) (D : ℝ) (hD : 0≤D)
    (hd : P.natDegree≤m) (h1 : P.eval 1=1)
    (hb : ∀ t∈Set.Icc (0:ℝ) 1, |P.eval t|≤1)
    (hp : ∀ k≤m, ‖inner ℂ A ((M^k) Y)-inner ℂ A Y‖≤D) :
    ‖inner ℂ A ((aeval M P) Y)-inner ℂ A Y‖≤2*(m+1)*(7^m*D) := by
  apply shifted_polynomial_read_error M A Y P m (7^m*D) hd h1 hb
  intro j hj
  have hh := shifted_chebyshev_read_from_power_moments M A Y m D hD hp j 0 (by simpa)
  rw [pow_zero,one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hD)
end TFIMCKG
