module
public import TFIMCKG.Unconditional.CDL.Modes
public import TFIMCKG.Unconditional.CDL.LogDerivative

/-! # The logarithm of the squared reference on each mode

The zero-frequency branch gives the same formula by the commuting
identity. No assumption separates the eigenvalues. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable {Ω X W : Matrix n n ℂ} {a c : ℝ}

def refD (Ω : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (logD (Ω*Ω)).comp (ContinuousLinearMap.mul ℝ (Matrix n n ℂ) Ω +
    (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip Ω)

theorem refD_apply (Ω X : Matrix n n ℂ) : refD Ω X = logD (Ω*Ω) (Ω*X+X*Ω) := rfl

theorem refD_smul (h : (Ω*Ω).PosDef) (z : ℂ) (X : Matrix n n ℂ) :
    refD Ω (z • X) = z • refD Ω X := by
  rw [refD_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, logD_smul h, refD_apply]

private theorem RootMode.refD_comm (h : RootMode Ω X a) (hΩ : (Ω*Ω).PosDef) :
    (1 - Complex.exp (-(a:ℂ))) • refD Ω (Ω*X) = (2*(a:ℂ)) • X := by
  have ht : (1 - Complex.exp (-(a:ℂ))) • (Ω*X) = Ω*X - X*Ω := by
    rw [h.right, sub_smul, one_smul]
  rw [← refD_smul hΩ, ht, refD_apply]
  have he : Ω*(Ω*X-X*Ω)+(Ω*X-X*Ω)*Ω = Ω*Ω*X-X*(Ω*Ω) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_assoc]; abel
  rw [he, logD_comm hΩ, h.logComm]

theorem RootMode.refD_eq (h : RootMode Ω X a) (hΩ : (Ω*Ω).PosDef) :
    refD Ω (Ω*X) = (2*phi a) • X := by
  by_cases ha : a = 0
  · subst a
    have hX : Commute Ω X := by
      have hr := h.right
      simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_smul] at hr
      exact hr.symm
    rw [refD_apply, mul_assoc Ω X, ← hX.eq, ← mul_assoc, map_add, logD_mul hΩ (hX.mul_left hX),
      Complex.ofReal_zero, phi_zero, mul_one, two_smul]
  have hp : phi a * (1 - Complex.exp (-(a:ℂ))) = a := phi_mul (by simp [strip])
  have hn : 1 - Complex.exp (-(a:ℂ)) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hp
    exact ha (Complex.ofReal_eq_zero.mp hp.symm)
  apply smul_right_injective (Matrix n n ℂ) hn
  dsimp only
  rw [h.refD_comm hΩ, smul_smul, mul_comm _ (2 * _), mul_assoc, hp]

theorem RootMode.pair (h : RootMode Ω X a) (g : RootMode Ω W c) (hΩ : (Ω*Ω).PosDef) :
    refD Ω (X*Ω*W-W*Ω*X) = (2*phi ((a:ℂ)+c)) •
      (Complex.exp (-(a:ℂ)) • (X*W) - Complex.exp (-(c:ℂ)) • (W*X)) := by
  rw [h.right, g.right, Matrix.smul_mul, Matrix.smul_mul, mul_assoc, mul_assoc Ω W X,
    map_sub, refD_smul hΩ, refD_smul hΩ, (h.mul g).refD_eq hΩ, (g.mul h).refD_eq hΩ,
    add_comm c a, Complex.ofReal_add, smul_sub, smul_comm (Complex.exp _), smul_comm (Complex.exp _)]

end TFIMCKG.CDL
