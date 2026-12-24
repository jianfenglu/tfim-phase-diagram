module
public import TFIMCKG.ClassicalDirichlet
public import TFIMCKG.GaussianExactGap

/-! Centered diagonal test observables evaluate the exact KMS gap without
commuting the Heisenberg output past the state. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix ComplexOrder InnerProductSpace

def classicalCentredMoment {L : ℕ} (b : Boundary) (K : ℝ) (f : ClassicalConfiguration L → ℝ) : ℝ :=
  ∑s, classicalGibbsProb b K s * f s^2

def classicalCKGRate {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L) (s : ClassicalConfiguration L) : ℝ :=
  2 * classicalSingleFlipRate (classicalFlipEnergy b K x s)

def classicalHBRate {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L) (s : ClassicalConfiguration L) : ℝ :=
  classicalHeatBathFlipRate (classicalFlipEnergy b K x s)

theorem classicalCKGRate_balance {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L)
    (s : ClassicalConfiguration L) : classicalGibbsProb b K (flip x s)*classicalCKGRate b K x (flip x s)
    = classicalGibbsProb b K s*classicalCKGRate b K x s := by
  unfold classicalCKGRate
  linear_combination 2 * classical_detailed_balance b K x s

theorem classical_energy_pair {L : ℕ} (b : Boundary) (K : ℝ) (f : ClassicalConfiguration L → ℝ) :
    let q := hamiltonian_isHermitian L b K 0
    let A := Matrix.diagonal (fun s => (f s : ℂ));
    -(kmsPairing _ q A (tfimGaussianHeisenberg L b K 0 A)).re =
      classicalDirichlet (classicalGibbsProb b K) (classicalCKGRate b K) f := by
  dsimp only
  rw [classical_diagonal_kmsPairing,classicalDirichlet_pairing _ _ _ (classicalCKGRate_balance b K),
    Complex.re_sum,←Finset.sum_neg_distrib,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [tfim_classical_heisenberg_diag,Finset.mul_sum, Complex.re_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.diagonal_apply_eq,←Complex.ofReal_sub,←Complex.ofReal_mul,Complex.ofReal_re,
    classicalCKGRate]
  ring

theorem tfim_diagonal_poincare (L : ℕ) (b : Boundary) (K : ℝ) (hL : 0 < L)
    (f : ClassicalConfiguration L → ℝ) (hcent : ∑ s, classicalGibbsProb b K s*f s = 0) :
    tfimGaussianKMSGap L b K 0 * classicalCentredMoment b K f ≤
      classicalDirichlet (classicalGibbsProb b K) (classicalCKGRate b K) f := by
  let Q := hamiltonian L b K 0
  let q := hamiltonian_isHermitian L b K 0
  let A := Matrix.diagonal (fun s => (f s : ℂ))
  let F (B : Matrix (ClassicalConfiguration L) (ClassicalConfiguration L) ℂ) :=
    gaussianVectorizeEquiv _ (kmsSandwich Q q B)
  have hi (B C : Matrix (ClassicalConfiguration L) (ClassicalConfiguration L) ℂ) :
      inner ℂ (F B) (F C) = kmsPairing Q q B C := by
    rw [show inner ℂ (F B) (F C) = _ from gaussianVectorize_inner _ _,gaussianHSPairing,
      ← kmsPairing_eq_trace_sandwich]
  have h1 : F 1 = tfimGaussianGibbsVector L b K 0 := by simp [F,tfimGaussianGibbsVector,Q]
  have hA : inner ℂ (tfimGaussianGibbsVector L b K 0) (F A) = 0 := by
    rw [←h1,hi,kmsPairing_one_left]
    change (gibbsState _ (hamiltonian_isHermitian L b K 0)*Matrix.diagonal _).trace = 0
    rw [classical_gibbs_diag,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    exact_mod_cast hcent
  have hv : ‖F A‖^2 = classicalCentredMoment b K f := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),hi]
    change (kmsPairing _ (hamiltonian_isHermitian L b K 0) (Matrix.diagonal _) A).re = _
    rw [classical_diagonal_kmsPairing,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp [A,pow_two,mul_assoc]
  have hT : tfimGaussianVectorGenerator L b K 0 (F A) = F (tfimGaussianHeisenberg L b K 0 A) := by
    change gaussianVectorGenerator q _ (gaussianVectorizeEquiv _ (kmsSandwich Q q A)) =
      gaussianVectorizeEquiv _ (kmsSandwich Q q _)
    rw [gaussianVectorGenerator_vec,gaussianDoubledGenerator_kmsSandwich _ _ (pauliProposals_isHermitian L)]
    rfl
  have h := (tfimGaussianKMSGap_characterization L b K 0 hL).2.2.1 (F A) hA
  rw [hv,hT,hi] at h
  exact h.trans_eq (classical_energy_pair (L:=L) b K f)

end TFIMCKG

