module

public import TFIMCKG.Unconditional.Mixing.Time
import TFIMCKG.NewResults.Erasure.Twirl
import TFIMCKG.PhysicalSemigroupTraceDual
import Mathlib.Basic.Real.Pointwise

/-!
# The clock of the dimensionless Gaussian sampler

The Pauli family has three proposals per site, each of unit square.
Rescaling the proposals rescales both the coherent Hamiltonian and the
dissipative part of the state generator by the square of the scale.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open MeasureTheory
open scoped Matrix ComplexOrder

section Scale

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ)

private theorem bohrMultiplier_real_smul_input (f : ℝ → ℂ) (c : ℝ) (S : Matrix n n ℂ) :
    bohrMultiplier hQ f (c • S) = c • bohrMultiplier hQ f S := by
  simp only [bohrMultiplier_eq_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : bohrEntry hQ (c • S) i j = c • bohrEntry hQ S i j := by
    simp only [bohrEntry, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, ← Matrix.smul_single]
  rw [he, smul_comm]

include hQ in
private theorem gaussianJump_real_smul (c : ℝ) (S : Matrix n n ℂ) (z : ℝ) :
    gaussianJump Q (c • S) z = c • gaussianJump Q S z := by
  rw [gaussianJump_eq_bohrMultiplier hQ, gaussianJump_eq_bohrMultiplier hQ,
    bohrMultiplier_real_smul_input]

omit [DecidableEq n] in
private theorem adjoint_mul_smul_sq (c : ℝ) (J : Matrix n n ℂ) :
    (c • J)ᴴ * (c • J) = c ^ 2 • (Jᴴ * J) := by
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

open scoped Matrix.Norms.Operator in
include hQ in
theorem gaussianRateOperator_smul_proposals (c : ℝ) :
    gaussianRateOperator Q (fun a => c • p a) = c ^ 2 • gaussianRateOperator Q p := by
  unfold gaussianRateOperator
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [gaussianJump_real_smul hQ, adjoint_mul_smul_sq, smul_comm (gaussianWeight _) (c ^ 2),
    integral_smul]

theorem gaussianCoherent_smul_proposals (c : ℝ) :
    gaussianCoherent hQ (fun a => c • p a) = c ^ 2 • gaussianCoherent hQ p := by
  rw [gaussianCoherent, gaussianCoherent, gaussianRateOperator_smul_proposals hQ p c,
    bohrMultiplier_real_smul_input, smul_comm]

omit [DecidableEq n] in
private theorem gain_loss_smul_sq (c : ℝ) (J ρ : Matrix n n ℂ) :
    (c • J) * ρ * (c • J)ᴴ - (1 / 2 : ℂ) •
        (((c • J)ᴴ * (c • J)) * ρ + ρ * ((c • J)ᴴ * (c • J))) =
      c ^ 2 • (J * ρ * Jᴴ - (1 / 2 : ℂ) • ((Jᴴ * J) * ρ + ρ * (Jᴴ * J))) := by
  rw [adjoint_mul_smul_sq, Matrix.conjTranspose_smul, star_trivial]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm (1 / 2 : ℂ) (c ^ 2),
    smul_smul c c, ← sq, smul_sub]

open scoped Matrix.Norms.Operator in
/-- A common real rescaling of the proposal matrices acts quadratically
on the full state generator, including the commutator. -/
theorem gaussianGenerator_smul_proposals (c : ℝ) (ρ : Matrix n n ℂ) :
    gaussianGenerator hQ (fun a => c • p a) ρ = c ^ 2 • gaussianGenerator hQ p ρ := by
  simp only [gaussianGenerator, gaussianCoherent_smul_proposals, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_sub, smul_comm (-Complex.I) (c ^ 2)]
  rw [smul_add, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [gaussianJump_real_smul hQ, gain_loss_smul_sq,
    smul_comm (gaussianWeight _) (c ^ 2), integral_smul]

open scoped Matrix.Norms.L2Operator in
/-- Scaling the proposals is equivalent to changing the time parameter
of the original state evolution. The equality holds as linear maps. -/
theorem gaussianStateEvolution_smul_proposals (c t : ℝ) :
    gaussianStateEvolution hQ (fun a => c • p a) t =
      gaussianStateEvolution hQ p (t * c ^ 2) := by
  have he :
      (t : ℂ) • (gaussianGeneratorLinearMap hQ (fun a => c • p a)).toContinuousLinearMap =
        ((t * c ^ 2 : ℝ) : ℂ) • (gaussianGeneratorLinearMap hQ p).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro ρ
    change (t : ℂ) • gaussianGenerator hQ (fun a => c • p a) ρ =
      ((t * c ^ 2 : ℝ) : ℂ) • gaussianGenerator hQ p ρ
    rw [gaussianGenerator_smul_proposals, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul, Complex.ofReal_mul]
    rfl
  apply LinearMap.ext
  intro ρ
  rw [gaussianStateEvolution_eq_physical_exp, gaussianStateEvolution_eq_physical_exp, he]

end Scale

section Pauli

/-- The three unscaled Pauli proposals at each site give the extensive
normalization with exactly `3 L²` summands. -/
theorem pauliProposals_sum_adjoint_mul (L : ℕ) :
    ∑ a, (pauliProposals L a)ᴴ * pauliProposals L a =
      (3 * L ^ 2 : ℕ) • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) := by
  have he (a : Site L × Fin 3) : (pauliProposals L a)ᴴ * pauliProposals L a = 1 := by
    rw [(pauliProposals_isHermitian L a).eq, pauliProposals_mul_self]
  simp only [he, Finset.sum_const, Finset.card_univ]
  rw [Fintype.card_prod, card_site, Fintype.card_fin, Nat.mul_comm (L ^ 2)]

/-- The same three Pauli matrices per site divided by the square root
of the total number of proposals. -/
def normalizedPauliProposals (L : ℕ) (a : Site L × Fin 3) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  (Real.sqrt (3 * (L : ℝ) ^ 2))⁻¹ • pauliProposals L a

private theorem pauli_scale_sq (L : ℕ) :
    (Real.sqrt (3 * (L : ℝ) ^ 2))⁻¹ ^ 2 = 1 / (3 * (L : ℝ) ^ 2) := by
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

theorem normalizedPauliProposals_isHermitian (L : ℕ) (a : Site L × Fin 3) :
    (normalizedPauliProposals L a).IsHermitian :=
  (pauliProposals_isHermitian L a).smul (by simp [IsSelfAdjoint])

theorem normalizedPauliProposals_sum_adjoint_mul {L : ℕ} (hL : 0 < L) :
    ∑ a, (normalizedPauliProposals L a)ᴴ * normalizedPauliProposals L a = 1 := by
  have hp : 0 < 3 * (L : ℝ) ^ 2 := by positivity
  simp only [normalizedPauliProposals, adjoint_mul_smul_sq, ← Finset.smul_sum,
    pauliProposals_sum_adjoint_mul, pauli_scale_sq]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    one_div, inv_mul_cancel₀ hp.ne', one_smul]

theorem gaussianRateOperator_normalizedPauli (L : ℕ) (b : Boundary) (K g : ℝ) :
    gaussianRateOperator (hamiltonian L b K g) (normalizedPauliProposals L) =
      (1 / (3 * (L : ℝ) ^ 2)) • gaussianRateOperator (hamiltonian L b K g) (pauliProposals L) := by
  unfold normalizedPauliProposals
  rw [gaussianRateOperator_smul_proposals (hamiltonian_isHermitian L b K g), pauli_scale_sq]

theorem gaussianCoherent_normalizedPauli (L : ℕ) (b : Boundary) (K g : ℝ) :
    gaussianCoherent (hamiltonian_isHermitian L b K g) (normalizedPauliProposals L) =
      (1 / (3 * (L : ℝ) ^ 2)) •
        gaussianCoherent (hamiltonian_isHermitian L b K g) (pauliProposals L) := by
  unfold normalizedPauliProposals
  rw [gaussianCoherent_smul_proposals, pauli_scale_sq]

/-- The full state generator for the normalized proposals, measured
relative to the original extensive TFIM generator. -/
theorem gaussianGenerator_normalizedPauli (L : ℕ) (b : Boundary) (K g : ℝ)
    (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    gaussianGenerator (hamiltonian_isHermitian L b K g) (normalizedPauliProposals L) ρ =
      (1 / (3 * (L : ℝ) ^ 2)) • tfimGaussianGenerator L b K g ρ := by
  unfold normalizedPauliProposals tfimGaussianGenerator
  rw [gaussianGenerator_smul_proposals, pauli_scale_sq]

/-- A time `(3 L²)t` on the normalized clock is exactly time `t`
on the original clock. -/
theorem gaussianStateEvolution_normalizedPauli {L : ℕ} (hL : 0 < L)
    (b : Boundary) (K g t : ℝ) :
    gaussianStateEvolution (hamiltonian_isHermitian L b K g) (normalizedPauliProposals L)
        (3 * (L : ℝ) ^ 2 * t) =
      gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t := by
  have hp : 0 < 3 * (L : ℝ) ^ 2 := by positivity
  unfold normalizedPauliProposals
  rw [gaussianStateEvolution_smul_proposals, pauli_scale_sq, one_div, mul_comm _ t,
    mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

end Pauli

namespace Mixing

/-- All half-trace distances at time `t` for the normalized proposals.
As for `distances`, the initial states may be singular. -/
def normalizedPauliDistances (L : ℕ) (b : Boundary) (K g t : ℝ) : Set ℝ :=
  {d | ∃ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
      matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
        (normalizedPauliProposals L) t ρ - gibbsState _ (hamiltonian_isHermitian L b K g)) / 2 = d}

theorem normalizedPauliDistances_scale {L : ℕ} (hL : 0 < L)
    (b : Boundary) (K g t : ℝ) :
    normalizedPauliDistances L b K g (3 * (L : ℝ) ^ 2 * t) = distances L b K g t := by
  unfold normalizedPauliDistances distances
  rw [gaussianStateEvolution_normalizedPauli hL]

open scoped Pointwise in
theorem normalizedPauli_times {L : ℕ} (hL : 0 < L)
    (b : Boundary) (K g ε : ℝ) :
    {u : ℝ | 0 ≤ u ∧ sSup (normalizedPauliDistances L b K g u) ≤ ε} =
      (3 * (L : ℝ) ^ 2) • {t : ℝ | 0 ≤ t ∧ sSup (distances L b K g t) ≤ ε} := by
  let r := 3 * (L : ℝ) ^ 2
  have hr : 0 < r := by
    unfold r
    positivity
  ext u
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨hu, hd⟩
    have he : r * (u / r) = u := mul_div_cancel₀ _ hr.ne'
    refine ⟨u / r, ⟨div_nonneg hu hr.le, ?_⟩, he⟩
    rw [← normalizedPauliDistances_scale hL, he]
    exact hd
  · rintro ⟨t, ⟨ht, hd⟩, rfl⟩
    refine ⟨mul_nonneg hr.le ht, ?_⟩
    rw [smul_eq_mul, normalizedPauliDistances_scale hL]
    exact hd

/-- The normalized time set is nonempty for physical couplings and
positive error. -/
theorem normalizedPauli_timeSet_nonempty {L : ℕ} {b : Boundary} {K g ε : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hg : 0 ≤ g) (hε : 0 < ε) :
    {u : ℝ | 0 ≤ u ∧ sSup (normalizedPauliDistances L b K g u) ≤ ε}.Nonempty := by
  obtain ⟨t, ht, hm⟩ := timeSet_nonempty (b := b) hL hK hg hε
  refine ⟨3 * (L : ℝ) ^ 2 * t, by positivity, ?_⟩
  rw [normalizedPauliDistances_scale hL]
  exact (mixed_iff_sup ht).mp hm

/-- The worst-case mixing time grows by the factor `3 L²` when
the proposals are divided by the square root of their number. -/
theorem normalizedPauli_mixingTime {L : ℕ} (hL : 0 < L) (b : Boundary) (K g ε : ℝ) :
    sInf {u : ℝ | 0 ≤ u ∧ sSup (normalizedPauliDistances L b K g u) ≤ ε} =
      3 * (L : ℝ) ^ 2 * mixingTime L b K g ε := by
  rw [normalizedPauli_times hL, Real.sInf_smul_of_nonneg (by positivity : 0 ≤ 3 * (L : ℝ) ^ 2),
    smul_eq_mul, mixingTime_eq_inf_sup]

end Mixing

end TFIMCKG
