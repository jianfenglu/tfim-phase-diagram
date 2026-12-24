module
public import TFIMCKG.ExteriorCommutatorDeficit

/-! Static finite-difference argument in the same-exterior entropy estimate.
The finite time modular mismatch and the two Taylor remainders are kept
separate, to expose precisely the input still required from (4.4). -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n i o : Type*} [Fintype n] [DecidableEq n] [Fintype i] [DecidableEq i] [Nonempty i]
    [Fintype o] [DecidableEq o] [Nonempty o]

open scoped Matrix.Norms.Frobenius in
theorem exterior_commutator_le_finite_difference (Q D A U V Y : Matrix n n ℂ)
    {t m p q : ℝ} (ht : 0<t)
    (hm : cutHSNorm ((U-V)*Y)≤m)
    (hU : cutHSNorm (((U-A)-(t*Complex.I) • (Q*A-A*Q))*Y)≤t^2*p)
    (hV : cutHSNorm (((V-A)+(t*Complex.I) • (D*A-A*D))*Y)≤t^2*q) :
    cutHSNorm ((((D+Q)*A-A*(D+Q))*Y))≤m/t+t*(p+q) := by
  let E := (t*Complex.I) • ((((D+Q)*A-A*(D+Q))*Y))
  have hid : E=((U-V)*Y)-(((U-A)-(t*Complex.I) • (Q*A-A*Q))*Y)+(((V-A)+(t*Complex.I) • (D*A-A*D))*Y) := by
    dsimp only [E]
    simp only [sub_mul,add_mul,mul_add,Matrix.smul_mul,smul_sub,smul_add]
    abel
  have hE : cutHSNorm E≤m+t^2*p+t^2*q := by
    rw [hid]
    have hab := (cutHSNorm_sub_le _ _).trans (add_le_add hm hU)
    exact (norm_add_le _ _).trans (add_le_add hab hV)
  have hnorm : cutHSNorm E=t*cutHSNorm ((((D+Q)*A-A*(D+Q))*Y)) := by
    change ‖(t*Complex.I) • (((D+Q)*A-A*(D+Q))*Y)‖=_
    rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Complex.norm_I,mul_one]
    rfl
  rw [hnorm] at hE
  have h : cutHSNorm (((D+Q)*A-A*(D+Q))*Y)≤(m+t^2*(p+q))/t :=
    (le_div_iff₀ ht).mpr (by nlinarith only [hE])
  convert h using 1
  field_simp

end TFIMCKG
