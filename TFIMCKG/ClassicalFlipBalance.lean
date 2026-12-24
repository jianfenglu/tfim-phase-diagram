module
public import TFIMCKG.ClassicalSpinFlipBound
public import TFIMCKG.ClassicalPinchedEntropy
public import TFIMCKG.MagneticCenter

/-! Longitudinal Gibbs probability and its square root, with no discarded partition factor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix ComplexOrder

def classicalGibbsSqrt {L : ℕ} (b : Boundary) (K : ℝ) (s : SpinConfig (Site L)) : ℝ :=
  (Real.sqrt (partitionFunction (hamiltonian L b K 0)))⁻¹ * Real.exp (-(classicalSpinEnergy b K s)/2)

def classicalGibbsProb {L : ℕ} (b : Boundary) (K : ℝ) (s : SpinConfig (Site L)) : ℝ :=
  classicalGibbsSqrt b K s ^ 2

theorem zeroField_hamiltonian_eq_diagonal (L : ℕ) (b : Boundary) (K : ℝ) :
    hamiltonian L b K 0 = Matrix.diagonal (fun s => (classicalSpinEnergy b K s : ℂ)) := by
  simp [hamiltonian,classicalSpinEnergy]

theorem classical_gibbsSqrt_diag (L : ℕ) (b : Boundary) (K : ℝ) :
    gibbsSqrt (hamiltonian L b K 0) (hamiltonian_isHermitian L b K 0) =
      Matrix.diagonal (fun s => (classicalGibbsSqrt b K s : ℂ)) := by
  let Q := hamiltonian L b K 0
  have he : -((1/2:ℝ) • Q) =
      Matrix.diagonal (fun i => ((-classicalSpinEnergy b K i/2 : ℝ) : ℂ)) := by
    ext i j
    simp only [Q, zeroField_hamiltonian_eq_diagonal,Matrix.neg_apply,Matrix.smul_apply,
      Matrix.diagonal_apply, Complex.real_smul]
    split <;> simp
    ring
  change (Real.sqrt (partitionFunction Q))⁻¹ • NormedSpace.exp (-((1/2:ℝ) • Q)) = _
  rw [he,Matrix.exp_diagonal,← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply,Pi.exp_def,← Complex.exp_eq_exp_ℂ, ←Complex.ofReal_exp,
    Complex.real_smul,classicalGibbsSqrt,Complex.ofReal_mul,Q]

theorem classical_gibbs_diag (L : ℕ) (b : Boundary) (K : ℝ) :
    gibbsState (hamiltonian L b K 0) (hamiltonian_isHermitian L b K 0) =
      Matrix.diagonal (fun s => (classicalGibbsProb b K s : ℂ)) := by
  rw [← gibbsSqrt_mul_self, classical_gibbsSqrt_diag, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  simp [classicalGibbsProb,pow_two]

theorem classicalGibbsSqrt_pos {L : ℕ} (b : Boundary) (K : ℝ) (s : SpinConfig (Site L)) :
    0 < classicalGibbsSqrt b K s := by
  have hz := partitionFunction_pos _ (hamiltonian_isHermitian L b K 0)
  unfold classicalGibbsSqrt
  positivity

theorem classicalGibbsProb_pos {L : ℕ} (b : Boundary) (K : ℝ) (s : SpinConfig (Site L)) :
    0 < classicalGibbsProb b K s := sq_pos_of_pos (classicalGibbsSqrt_pos b K s)

theorem sum_classicalGibbsProb (L : ℕ) (b : Boundary) (K : ℝ) :
    ∑ s : SpinConfig (Site L), classicalGibbsProb b K s = 1 := by
  have h := gibbsState_trace _ (hamiltonian_isHermitian L b K 0)
  rw [classical_gibbs_diag,Matrix.trace_diagonal,←Complex.ofReal_sum] at h
  exact_mod_cast h

theorem classicalGibbsProb_flip {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L)
    (s : SpinConfig (Site L)) :
    classicalGibbsProb b K (flip x s) =
      classicalGibbsProb b K s * Real.exp (-classicalFlipEnergy b K x s) := by
  unfold classicalGibbsProb classicalGibbsSqrt classicalFlipEnergy
  rw [mul_pow,mul_pow,mul_assoc]
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  congr 2
  push_cast
  ring

theorem classical_detailed_balance {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L)
    (s : SpinConfig (Site L)) :
    classicalGibbsProb b K (flip x s) * classicalSingleFlipRate (classicalFlipEnergy b K x (flip x s)) =
      classicalGibbsProb b K s * classicalSingleFlipRate (classicalFlipEnergy b K x s) := by
  rw [classicalGibbsProb_flip,classicalFlipEnergy_flip,classicalSingleFlipRate_reflect]
  rw [mul_assoc,←mul_assoc (Real.exp _),←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

end TFIMCKG

