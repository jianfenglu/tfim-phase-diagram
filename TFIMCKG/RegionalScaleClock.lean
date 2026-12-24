module
public import TFIMCKG.RegionalColumnMoment

/-! The exact exponential fourth-power time in the two-dimensional entropy
transport fits the effective locality radius, uniformly at all volumes. -/
@[expose] public noncomputable section
namespace TFIMCKG

/-- The effective radius, in the ceiling convention of Corollary 5.9. -/
def regionalClockRadius (θ A : ℝ) (r : ℕ) : ℕ :=
  ⌈(1+(|A|+4)/θ)*(1+(r:ℝ))^4⌉₊

theorem regionalClockRadius_controls (θ A : ℝ) (hθ : 0<θ) (r : ℕ) :
    r≤regionalClockRadius θ A r ∧
    (regionalClockRadius θ A r:ℝ) ≤ (2+(|A|+4)/θ)*(1+(r:ℝ))^4 ∧
    ∀ (L : ℕ) (b : Boundary) (x : Site L),
      Real.exp (A*(1+(r:ℝ))^4)*((spinLightConeBall b x r).card:ℝ) ≤
        Real.exp (θ*(regionalClockRadius θ A r:ℝ)) := by
  let u : ℝ := 1+(r:ℝ)
  have hu : 1≤u := by dsimp only [u]; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hu₀ := zero_le_one.trans hu
  have hu4 : 1≤u^4 := one_le_pow₀ hu
  have hu14 : u≤u^4 := by
    calc
      _ = u^1 := (pow_one u).symm
      _ ≤ u^4 := pow_le_pow_right₀ hu (by decide)
  let C : ℝ := 1+(|A|+4)/θ
  have hc : 1≤C := by dsimp only [C]; linarith [div_nonneg (by positivity : 0≤|A|+4) hθ.le]
  let s := regionalClockRadius θ A r
  have hslo : C*u^4≤(s:ℝ) := Nat.le_ceil _
  have hshi : (s:ℝ)<C*u^4+1 := Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hu4))
  have hru : (r:ℝ)≤u := by dsimp only [u]; linarith
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (hru.trans (hu14.trans ((le_mul_of_one_le_left (zero_le_one.trans hu4) hc).trans hslo)))
  · change (s:ℝ)≤(2+(|A|+4)/θ)*u^4
    dsimp only [C] at hshi; linarith
  · intro L b x
    have hcard : ((spinLightConeBall b x r).card:ℝ)≤(2*(r:ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x r
    have hexp : 2*(r:ℝ)+1≤Real.exp (2*(r:ℝ)) := Real.add_one_le_exp _
    have hsq : (2*(r:ℝ)+1)^2≤Real.exp (4*(r:ℝ)) := by
      rw [show 4*(r:ℝ)=(2*(r:ℝ))+(2*(r:ℝ)) by ring,Real.exp_add,←pow_two]
      exact pow_le_pow_left₀ (by positivity) hexp 2
    have hh : A*u^4 + 4*(r:ℝ) ≤ θ*(s:ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_left hslo hθ.le
      have he : θ*(C*u^4)=(θ+|A|+4)*u^4 := by dsimp only [C]; field_simp; ring
      rw [he] at h₁
      have h₂ := mul_le_mul_of_nonneg_right (le_abs_self A) (zero_le_one.trans hu4)
      nlinarith [mul_nonneg hθ.le (zero_le_one.trans hu4)]
    calc
      _ ≤ Real.exp (A*u^4)*Real.exp (4*(r:ℝ)) := mul_le_mul_of_nonneg_left (hcard.trans hsq) (Real.exp_pos _).le
      _ = Real.exp (A*u^4+4*(r:ℝ)) := (Real.exp_add ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr hh

end TFIMCKG
