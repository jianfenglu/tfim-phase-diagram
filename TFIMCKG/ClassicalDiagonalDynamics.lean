module
public import TFIMCKG.ClassicalGaussianGenerator
public import TFIMCKG.GaussianParentGram

/-! The physical X,Y,Z proposal amplitudes and exact classical diagonal evolution. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix

def classicalProposalPerm (L : ℕ) (a : Site L × Fin 3) : SpinConfig (Site L) → SpinConfig (Site L) :=
  if a.2 = 2 then id else flip a.1

def classicalProposalPhase (L : ℕ) (a : Site L × Fin 3) (s : SpinConfig (Site L)) : ℂ :=
  Fin.cases 1 (fun i => Fin.cases (Complex.I*(spin (s a.1):ℂ)) (fun _ => (spin (s a.1):ℂ)) i) a.2

theorem classicalProposalPerm_involutive (L : ℕ) (a : Site L × Fin 3) :
    Function.Involutive (classicalProposalPerm L a) := by
  rw [classicalProposalPerm]
  split
  · exact fun _ => rfl
  · exact flip_flip _

theorem pauliProposals_eq_monomial (L : ℕ) (a : Site L × Fin 3) :
    pauliProposals L a = classicalMonomial (classicalProposalPerm L a) (classicalProposalPhase L a) := by
  rcases a with ⟨x,a⟩
  fin_cases a <;> rfl

theorem classicalProposalPhase_unit (L : ℕ) (a : Site L × Fin 3) (s : SpinConfig (Site L)) :
    star (classicalProposalPhase L a s)*classicalProposalPhase L a s = 1 := by
  rcases a with ⟨x,a⟩
  fin_cases a
  · change star (1:ℂ) * 1 = 1; simp
  · change star (Complex.I*(spin (s x):ℂ)) * (Complex.I*(spin (s x):ℂ)) = 1
    cases hh : s x <;> norm_num [spin]
  · change star (spin (s x):ℂ)*(spin (s x):ℂ)=1
    cases hh : s x <;> norm_num [spin]

theorem tfimGaussianCoherent_zero_field (L : ℕ) (b : Boundary) (K : ℝ) :
    gaussianCoherent (hamiltonian_isHermitian L b K 0) (pauliProposals L) = 0 := by
  rw [show pauliProposals L = _ from funext (pauliProposals_eq_monomial L)]
  exact gaussianCoherent_classicalMonomial_zero _ _ (zeroField_hamiltonian_eq_diagonal L b K)
    _ (classicalProposalPerm_involutive L) _

theorem tfim_classical_heisenberg_diag (L : ℕ) (b : Boundary) (K : ℝ)
    (A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) (s : SpinConfig (Site L)) :
    tfimGaussianHeisenberg L b K 0 A s s = ∑ x : Site L,
      ((2*classicalSingleFlipRate (classicalFlipEnergy b K x s) : ℝ) : ℂ) *
        (A (flip x s) (flip x s) - A s s) := by
  unfold tfimGaussianHeisenberg
  rw [show pauliProposals L = _ from funext (pauliProposals_eq_monomial L),
    gaussianHeisenberg_classicalMonomial_diagonal _ _ (zeroField_hamiltonian_eq_diagonal L b K)
      _ (classicalProposalPerm_involutive L) _ (classicalProposalPhase_unit L),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fin.sum_univ_three, classicalProposalPerm, Fin.reduceEq, ite_false, ite_true,
    id_eq, sub_self,mul_zero,add_zero,Complex.ofReal_mul, Complex.ofReal_ofNat,
    classicalFlipEnergy]
  ring

/-- Stationary KMS pairing with a diagonal first argument is a nonsymmetrized
classical expectation even when the second matrix is not diagonal. -/
theorem classical_diagonal_kmsPairing (L : ℕ) (b : Boundary) (K : ℝ)
    (f : SpinConfig (Site L) → ℝ) (B : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    kmsPairing (hamiltonian L b K 0) (hamiltonian_isHermitian L b K 0)
      (Matrix.diagonal (fun s => (f s : ℂ))) B =
      ∑ s, ((classicalGibbsProb b K s * f s : ℝ) : ℂ) * B s s := by
  unfold kmsPairing
  rw [classical_gibbsSqrt_diag,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.trace]
  apply Finset.sum_congr rfl
  intro s _
  simp [Matrix.mul_diagonal,Matrix.diagonal_mul, classicalGibbsProb]
  ring

end TFIMCKG

