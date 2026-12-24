module
public import TFIMCKG.ClassicalCoherenceForm
public import TFIMCKG.GaussianExactGap
/-! A nontrivial Heisenberg eigenmode that is invisible on the physical
diagonal pays the fixed dephasing cost, for every temperature. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix ComplexOrder BigOperators

private theorem classical_carre_eigen_identity {n ι : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype ι] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (A : Matrix n n ℂ) (d : ℝ)
    (hev : gaussianHeisenberg hQ p A = ((-d:ℝ):ℂ) • A) :
    gaussianCommutatorEnergy Q p A (gibbsSqrt Q hQ) =
      2*d*gaussianHSNormSq (A*gibbsSqrt Q hQ) := by
  let R := gibbsSqrt Q hQ
  have hR : Rᴴ = R := (gibbsSqrt_posDef Q hQ).isHermitian.eq
  have htr : ((Aᴴ*A)*gibbsState Q hQ).trace = (gaussianHSNormSq (A*R):ℂ) := by
    rw [←trace_conjTranspose_mul_eq_gaussianHSNormSq,Matrix.conjTranspose_mul,←gibbsSqrt_mul_self Q hQ]
    change ((Aᴴ*A)*(R*R)).trace = ((Rᴴ*Aᴴ)*(A*R)).trace
    rw [hR]
    simpa only [mul_assoc] using Matrix.trace_mul_cycle (Aᴴ*A) R R
  have hstar : gaussianHeisenberg hQ p Aᴴ = ((-d:ℝ):ℂ) • Aᴴ := by
    rw [←gaussianHeisenberg_conjTranspose hQ p,hev,Matrix.conjTranspose_smul]
    simp
  have hstat : (gaussianHeisenberg hQ p (Aᴴ*A) * gibbsState Q hQ).trace = 0 := by
    rw [←trace_mul_gaussianGenerator hQ,gaussianGenerator_gibbsState_eq_zero hQ p hp,mul_zero,Matrix.trace_zero]
  have he := trace_gaussianHeisenberg_carre_gibbs hQ p A
  rw [hev,hstar] at he
  simp only [Matrix.smul_mul,Matrix.mul_smul,sub_mul,Matrix.trace_sub,Matrix.trace_smul,
    hstat,htr,smul_eq_mul] at he
  have h' : 0 - (-d)*gaussianHSNormSq (A*R)-(-d)*gaussianHSNormSq (A*R) =
      gaussianCommutatorEnergy Q p A R := by exact_mod_cast he
  linarith

theorem tfim_zero_diag_eigen_rate_ge (L : ℕ) (b : Boundary) (K d : ℝ)
    (A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) (hA : A ≠ 0)
    (hd : ∀s,A s s = 0) (hev : tfimGaussianHeisenberg L b K 0 A = ((-d:ℝ):ℂ) • A) :
    2*classicalSingleFlipRate 0 ≤ d := by
  let R := gibbsSqrt _ (hamiltonian_isHermitian L b K 0)
  have hp : 0 < gaussianHSNormSq (A*R) := by
    apply lt_of_le_of_ne (gaussianHSNormSq_nonneg _)
    intro hz
    have hR : IsUnit R := (gibbsSqrt_posDef _ (hamiltonian_isHermitian L b K 0)).isUnit
    apply hA
    apply hR.mul_right_cancel
    rw [zero_mul]
    exact (gaussianHSNormSq_eq_zero_iff _).mp hz.symm
  have h := classical_zero_diag_carre_lower L b K A hd
  rw [classical_carre_eigen_identity _ _ (pauliProposals_isHermitian L) A d hev] at h
  have h' : 4*classicalSingleFlipRate 0 ≤ 2*d := le_of_mul_le_mul_right h hp
  linarith

end TFIMCKG

