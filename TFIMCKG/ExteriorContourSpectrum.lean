module
public import TFIMCKG.ExteriorContourSignal

/-! The complex time signal is a literal finite exponential sum. Its
mixed state/Hamiltonian frequencies are explicit, and degeneracies
combine without any choice of eigenvector derivatives. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

def exteriorRankOne (U : Matrix n n ℂ) (j : n) : Matrix n n ℂ :=
  U*Matrix.single j j (1:ℂ)*Uᴴ

theorem exterior_diagonal_sum (U : Matrix n n ℂ) (f : n→ℂ) :
    U*Matrix.diagonal f*Uᴴ=∑j,f j • exteriorRankOne U j := by
  rw [←Matrix.sum_single_eq_diagonal,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [exteriorRankOne,←Matrix.smul_mul,←Matrix.mul_smul,Matrix.smul_single,smul_eq_mul,mul_one]

theorem exterior_contour_finite_exponential {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (r : FaithfulDensityMatrix n) (w : ℂ) :
    let U := (exteriorEigenbasis r:Matrix n n ℂ)
    let V := (hQ.eigenvectorUnitary:Matrix n n ℂ)
    let R (i : n) := Real.log (exteriorEigenvalues r i)
    let Y := CFC.sqrt r.matrix
    exteriorContourSignal Q A r w =
      ∑l,∑k,∑j,∑i,Complex.exp (Complex.I*w*((R i+hQ.eigenvalues j-hQ.eigenvalues k-R l:ℝ):ℂ)) •
        (exteriorRankOne U i*exteriorRankOne V j*A*exteriorRankOne V k*exteriorRankOne U l*Y) := by
  intro U V R Y
  unfold exteriorContourSignal
  dsimp only
  rw [exteriorModular_exp_log,exteriorModular_exp_log,exp_smul_spectral hQ,exp_smul_spectral hQ]
  rw [exterior_diagonal_sum,exterior_diagonal_sum,exterior_diagonal_sum,exterior_diagonal_sum]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul,smul_eq_mul,
    mul_assoc,←Complex.exp_add]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [R]
  congr 1
  congr 1
  push_cast
  ring

end TFIMCKG
