module

public import TFIMCKG.OrderedTrotterKernel

/-! X-then-diagonal mesh step in Appendix L.3.1, p. 161, L5898. -/

@[expose] public noncomputable section

namespace TFIMCKG

open NormedSpace
open scoped Matrix

/-- One Lie product at step size `h`, with the transverse exponential on the left. -/
def meshSlice (L : ℕ) (b : Boundary) (K g h : ℝ) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  exp (h • ((g : ℂ) • ∑ x : Site L, pauliX x)) *
    exp (h • Matrix.diagonal fun r => ((K * bondSum b r : ℝ) : ℂ))

@[simp] theorem meshSlice_zero (L : ℕ) (b : Boundary) (K g : ℝ) :
    meshSlice L b K g 0 = 1 := by
  simp [meshSlice]

/-- The two generators add to the negative of the exact TFIM Hamiltonian. -/
theorem meshSlice_generators_eq_neg_hamiltonian (L : ℕ) (b : Boundary) (K g : ℝ) :
    (g : ℂ) • (∑ x : Site L, pauliX x) +
      Matrix.diagonal (fun r => ((K * bondSum b r : ℝ) : ℂ)) = -hamiltonian L b K g := by
  rw [add_comm, hamiltonian, neg_add, Matrix.diagonal_neg]
  simp

/-- Each factor is symmetric, so transposition reverses the legacy transfer order. -/
theorem meshSlice_eq_transpose (L M : ℕ) (b : Boundary) (K g : ℝ) :
    meshSlice L b K g ((M : ℝ) + 1)⁻¹ = (tfimTrotterTransfer L M b K g)ᵀ := by
  have hX (x : Site L) : (pauliX x)ᵀ = pauliX x := by
    ext y z
    simp only [Matrix.transpose_apply, pauliX, eq_flip_iff]
  rw [meshSlice, tfimTrotterTransfer, Matrix.transpose_mul, ← Matrix.exp_transpose,
    ← Matrix.exp_transpose, Matrix.diagonal_transpose, Matrix.transpose_smul, Matrix.transpose_sum]
  simp only [hX, Nat.cast_add, Nat.cast_one]
  congr 2
  · rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, mul_comm, ← div_eq_mul_inv]
  · rw [← Matrix.diagonal_smul]
    congr 1
    funext r
    rw [Pi.smul_apply, Complex.real_smul, ← Complex.ofReal_mul, ← mul_assoc, mul_comm _ K,
      ← div_eq_mul_inv]

end TFIMCKG
