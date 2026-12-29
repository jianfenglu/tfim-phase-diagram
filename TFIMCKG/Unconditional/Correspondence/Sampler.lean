module

public import TFIMCKG.CriticalQuantumShell
public import TFIMCKG.GaussianOperatorGain
import TFIMCKG.SpinCutSupport
import TFIMCKG.ModularTanhScreen

/-!
# Physical Hamiltonian and state generator at inverse temperature one

The square Hamiltonian uses one term for each unordered bond. The
commutator and its hyperbolic tangent act on the same matrix units.
Both the time integral and the frequency integrals use Lebesgue measure.
-/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

/-- The free or periodic TFIM in the computational spin basis.
Each element of the bond type is one unordered pair. -/
theorem hamiltonian_eq_pauli_sum (L : ℕ) (b : Boundary) (K g : ℝ) :
    hamiltonian L b K g =
      (-(K : ℂ)) • (∑ e : SpinSpatialBond L b,
        pauliZ (spinSpatialSrc e) * pauliZ (spinSpatialDst e)) -
      (g : ℂ) • ∑ x : Site L, pauliX x := by
  have hpair (e : SpinSpatialBond L b) :
      spinCutBond e.val = pauliZ (spinSpatialSrc e) * pauliZ (spinSpatialDst e) := by
    have hne : spinSpatialSrc e ≠ spinSpatialDst e :=
      (fkSpatialEdge_ends e).choose_spec.choose_spec.1
    rw [show e.val = {spinSpatialSrc e, spinSpatialDst e} from fkSpatialEdgePair_unordered e]
    ext r s
    by_cases h : r = s <;> simp [spinCutBond, Matrix.diagonal, Matrix.mul_apply, pauliZ, hne, h]
  rw [hamiltonian_eq_spinCut_sum, Finset.sum_subtype (p := fun e => e ∈ bonds L b)
    (F := inferInstanceAs (Fintype (SpinSpatialBond L b))) (bonds L b) (fun _ => Iff.rfl)]
  simp only [cutBondTerm, cutFieldTerm, hpair, Complex.ofReal_neg, Finset.smul_sum,
    neg_smul, sub_eq_add_neg, Finset.sum_neg_distrib]

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ}

/-- On each matrix unit in the energy basis, the commutator has
eigenvalue εᵢ − εⱼ. The filter in the coherent term applies tanh to
one quarter of that eigenvalue, with value zero on every equal-energy block. -/
theorem bohrMultiplier_tanh_eigenmatrix (hQ : Q.IsHermitian) (i j : n) :
    let U : Matrix n n ℂ := hQ.eigenvectorUnitary
    let F := U * Matrix.single i j (1 : ℂ) * Uᴴ
    let ν := hQ.eigenvalues i - hQ.eigenvalues j
    let T := bohrMultiplier hQ (fun ω => (Real.tanh (ω / 4) : ℂ))
    Q * F - F * Q = (ν : ℂ) • F ∧
      T F = (Real.tanh (ν / 4) : ℂ) • F ∧
      (hQ.eigenvalues i = hQ.eigenvalues j → T F = 0) := by
  intro U F ν T
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hF : Uᴴ * F * U = Matrix.single i j (1 : ℂ) := by
    calc
      _ = (Uᴴ * U) * Matrix.single i j (1 : ℂ) * (Uᴴ * U) := by
        simp only [F, mul_assoc]
      _ = _ := by rw [hU, one_mul, mul_one]
  have he (f : ℝ → ℂ) : bohrMultiplier hQ f F = f ν • F := by
    change U * (Matrix.of fun k l =>
      f (hQ.eigenvalues k - hQ.eigenvalues l) * (Uᴴ * F * U) k l) * Uᴴ =
        f ν • (U * Matrix.single i j (1 : ℂ) * Uᴴ)
    rw [hF, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext k l
    by_cases h : i = k ∧ j = l
    · rcases h with ⟨rfl, rfl⟩
      simp [ν]
    · simp [Matrix.single_apply, h]
  have ht : T F = (Real.tanh (ν / 4) : ℂ) • F := he _
  rw [← bohrMultiplier_frequency_eq_comm hQ]
  exact ⟨he _, ht, fun hij => by simp [ht, ν, hij]⟩

/-- Absolute integrability of the matrix Fourier integrand before
multiplication by the common normalization constant. -/
theorem integrable_gaussianJump_time (hQ : Q.IsHermitian) (S : Matrix n n ℂ) (ω : ℝ) :
    gaussianBochnerIntegrable (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2) - Complex.I * ω * t) •
      heisenbergTime Q S t) := by
  unfold gaussianBochnerIntegrable
  simp_rw [heisenbergTime_eq_bohrMultiplier hQ, bohrMultiplier_eq_sum, Finset.smul_sum,
    smul_smul]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  apply Integrable.smul_const
  simp_rw [← Complex.exp_add]
  simpa only [one_mul, add_zero, add_mul, sub_eq_add_neg, neg_mul, add_assoc] using
    integrable_cexp_quadratic' (b := (-1 : ℂ)) (by norm_num)
      (-(Complex.I * (ω : ℂ)) + Complex.I * ((hQ.eigenvalues i - hQ.eigenvalues j : ℝ) : ℂ)) 0

/-- The normalization is a single real factor outside the Fourier integral. -/
theorem gaussianJump_eq_fourier (Q S : Matrix n n ℂ) (ω : ℝ) :
    gaussianJump Q S ω =
      ((2 / Real.pi) ^ (1 / 4 : ℝ) / Real.sqrt (2 * Real.pi)) •
        ∫ t : ℝ, Complex.exp (-((t : ℂ) ^ 2) - Complex.I * ω * t) •
          (NormedSpace.exp ((Complex.I * t) • Q) * S *
            NormedSpace.exp ((-Complex.I * t) • Q)) := by
  unfold gaussianJump
  simp_rw [mul_smul (gaussianNormalization : ℂ), integral_smul, Complex.coe_smul]
  rfl

end Spectral

variable (L : ℕ) (b : Boundary) (K g : ℝ)

/-- The time integrand in each actual jump and the frequency integrands
for its contribution to the rate operator and state dissipator are Bochner
integrable in the norm used by the generator. -/
theorem tfimGaussianGenerator_integrable (a : Site L × Fin 3)
    (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    let Q := hamiltonian L b K g
    let S := pauliProposals L a
    let J := gaussianJump Q S
    (∀ ω : ℝ, gaussianBochnerIntegrable (fun t : ℝ =>
      ((gaussianNormalization : ℂ) * Complex.exp (-((t : ℂ) ^ 2) - Complex.I * ω * t)) •
        heisenbergTime Q S t)) ∧
    gaussianBochnerIntegrable (fun ω => gaussianWeight ω • ((J ω)ᴴ * J ω)) ∧
    gaussianBochnerIntegrable (fun ω => gaussianWeight ω •
      (J ω * ρ * (J ω)ᴴ - (1 / 2 : ℂ) • (((J ω)ᴴ * J ω) * ρ + ρ * ((J ω)ᴴ * J ω)))) := by
  intro Q S J
  have hQ : Q.IsHermitian := hamiltonian_isHermitian L b K g
  refine ⟨fun ω => ?_, ?_, ?_⟩
  · have h := integrable_gaussianJump_time hQ S ω
    unfold gaussianBochnerIntegrable at h ⊢
    simp_rw [mul_smul (gaussianNormalization : ℂ)]
    exact h.fun_smul _
  · exact integrable_weighted_gaussianJump hQ S (fun A => Aᴴ * A) (by fun_prop)
  · exact integrable_weighted_gaussianJump hQ S (fun A =>
      A * ρ * Aᴴ - (1 / 2 : ℂ) • ((Aᴴ * A) * ρ + ρ * (Aᴴ * A))) (by fun_prop)

/-- The state generator at β = 1 with extensive normalization. The
index a runs through the three single-site Pauli matrices at each site.
In the basis U of energy eigenvectors, the coherent filter acts by the
Bohr differences computed in bohrMultiplier_tanh_eigenmatrix. -/
theorem tfimGaussianGenerator_eq_physical
    (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    let Q := hamiltonian L b K g
    let U : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
      (hamiltonian_isHermitian L b K g).eigenvectorUnitary
    let ε := (hamiltonian_isHermitian L b K g).eigenvalues
    let γ := fun ω : ℝ => Real.exp (-((ω + 1) ^ 2) / 2)
    let J := fun (a : Site L × Fin 3) (ω : ℝ) =>
      ((2 / Real.pi) ^ (1 / 4 : ℝ) / Real.sqrt (2 * Real.pi)) •
        ∫ t : ℝ, Complex.exp (-((t : ℂ) ^ 2) - Complex.I * ω * t) •
          (NormedSpace.exp ((Complex.I * t) • Q) * pauliProposals L a *
            NormedSpace.exp ((-Complex.I * t) • Q))
    let R := ∑ a : Site L × Fin 3, ∫ ω : ℝ, γ ω • ((J a ω)ᴴ * J a ω)
    let H := (Complex.I / 2) • (U * (Matrix.of fun i j =>
      (Real.tanh ((ε i - ε j) / 4) : ℂ) * (Uᴴ * R * U) i j) * Uᴴ)
    tfimGaussianGenerator L b K g ρ = (-Complex.I) • (H * ρ - ρ * H) +
      ∑ a : Site L × Fin 3, ∫ ω : ℝ,
        let A := J a ω
        γ ω • (A * ρ * Aᴴ - (1 / 2 : ℂ) • ((Aᴴ * A) * ρ + ρ * (Aᴴ * A))) := by
  dsimp only [tfimGaussianGenerator, gaussianGenerator, gaussianCoherent, gaussianRateOperator]
  simp only [gaussianJump_eq_fourier]
  rfl

end TFIMCKG
