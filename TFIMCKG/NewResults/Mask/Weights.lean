module

public import TFIMCKG.NewResults.Walls.Order

/-!
# Finite Ising partitions on complementary masks

Appendix K.1 and K.2, pp. 146–147, L5533 and L5558. A mask selects the vertices
of one color. Each partition sums over the full spin space, so the two colors
together have one free spin per vertex outside their respective masks.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E : Type}

section
variable (s d : E → V)

/-- Retain a bond exactly when both endpoints belong to the mask. -/
def maskBonds (J : E → ℝ) (c : SpinConfig V) (e : E) : ℝ :=
  if c (s e) ∧ c (d e) then J e else 0

/-- Restrict the field to the selected vertices. -/
def maskField (a : V → ℝ) (c : SpinConfig V) (v : V) : ℝ :=
  if c v then a v else 0

@[simp] theorem maskField_zero (c : SpinConfig V) : maskField 0 c = 0 := by
  funext v
  simp only [maskField, Pi.zero_apply, ite_self]

theorem maskBonds_mul (σ J : E → ℝ) (c : SpinConfig V) :
    maskBonds s d (σ * J) c = σ * maskBonds s d J c := by
  funext e
  simp only [maskBonds, Pi.mul_apply, mul_ite, mul_zero]

end

variable [Fintype V] [Fintype E] [DecidableEq V] (s d : E → V)

/-- Log partition with only the selected couplings and fields turned on. -/
def maskLogZ (J : E → ℝ) (a : V → ℝ) (c : SpinConfig V) : ℝ :=
  fieldLogZ s d (maskBonds s d J c) (maskField a c)

/-- Sum of the paired partition weights over all choices of the first color. -/
def maskSum (J P : E → ℝ) (a b : V → ℝ) : ℝ :=
  ∑ c : SpinConfig V, Real.exp (maskLogZ s d J a c + maskLogZ s d P b (fun v => !(c v)))

end TFIMCKG
