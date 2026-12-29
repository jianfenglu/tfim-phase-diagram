module
public import TFIMCKG.Unconditional.CDL.Differential

/-! # A matrix pair in the two Gibbs frequencies

After cyclically moving the mixed term into commutators, each trace is of
the form tr(H X C W), with X and W functions of the trial amplitude. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable {Ω H C : Matrix n n ℂ} {a c : ℝ}

omit [DecidableEq n] in
private theorem swap_trace (H X C W : Matrix n n ℂ) :
    (C*X*H*W).trace = (H*W*C*X).trace := by
  rw [mul_assoc (C*X), Matrix.trace_mul_comm]
  simp only [mul_assoc]

omit [DecidableEq n] in
private theorem mixed_comm (Y H C L : Matrix n n ℂ) :
    ((Y*(H*Y*C-C*Y*H)+(H*Y*C-C*Y*H)*Y)*L).trace =
      ((L*H-H*L)*Y*C*Y).trace - ((L*C-C*L)*Y*H*Y).trace := by
  have rot (X W : Matrix n n ℂ) : (Y*(X*Y*W)*L).trace = (W*L*Y*X*Y).trace := by
    calc
      _ = ((Y*X*Y)*(W*L)).trace := by simp only [mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add]
  rw [rot H C, rot C H, Matrix.trace_mul_cycle (H*Y*C) Y L, Matrix.trace_mul_cycle (C*Y*H) Y L]
  simp only [mul_assoc]
  abel

private theorem mixed_modes (h : RootMode Ω H a) (g : RootMode Ω C c) (Y : Matrix n n ℂ) :
    ((Y*(H*Y*C-C*Y*H)+(H*Y*C-C*Y*H)*Y)*cfc Real.log (Ω*Ω)).trace =
      (2*(a:ℂ)-2*(c:ℂ)) * (H*Y*C*Y).trace := by
  rw [mixed_comm, h.logComm, g.logComm]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [swap_trace H Y C Y, sub_mul]

private theorem reference_modes (h : RootMode Ω H a) (g : RootMode Ω C c)
    (hΩ : (Ω*Ω).PosDef) (Y : Matrix n n ℂ) :
    (Y*Y*refD Ω (H*Ω*C-C*Ω*H)).trace =
      (2 * phi ((a:ℂ)+c)) *
      (Complex.exp (-(a:ℂ)) * (H*1*C*(Y*Y)).trace -
        Complex.exp (-(c:ℂ)) * (H*(Y*Y)*C*1).trace) := by
  rw [h.pair g hΩ]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_sub, mul_one]
  rw [Matrix.trace_mul_comm (Y*Y) (H*C), Matrix.trace_mul_cycle' (Y*Y) C H]
  simp only [mul_assoc]

theorem pairTerm_modes (h : RootMode Ω H a) (g : RootMode Ω C c)
    (hΩ : (Ω*Ω).PosDef) (Y : Matrix n n ℂ) :
    pairTerm Y Ω H C =
      (H*Y*C*cfc entropyTraceSquareLogD Y).trace -
      (H*cfc entropyTraceSquareLogD Y*C*Y).trace -
      (2*(a:ℂ)-2*(c:ℂ)) * (H*Y*C*Y).trace -
      (2 * phi ((a:ℂ)+c)) *
      (Complex.exp (-(a:ℂ)) * (H*1*C*(Y*Y)).trace -
        Complex.exp (-(c:ℂ)) * (H*(Y*Y)*C*1).trace) := by
  rw [pairTerm, differential, mixed_modes h g, reference_modes h g hΩ,
    Matrix.sub_mul, Matrix.trace_sub, swap_trace H Y C]

end TFIMCKG.CDL
