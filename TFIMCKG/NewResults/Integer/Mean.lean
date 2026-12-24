module

public import TFIMCKG.NewResults.Integer.Double
public import TFIMCKG.NewResults.Integer.Normalize
public import TFIMCKG.NewResults.Lift.Mean

/-!
# From the normalized pair of integer currents to support observables

Appendix I.2.1, p. 108, L4542–4546 and Appendix J.9.5, p. 142, L5422–5432.
The pair law first retains both individual parities, then passes to their
sum modulo two. The support throughout is that of the full integer sum.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

/-- The normalized law retaining the two separate odd graphs. -/
theorem tsum_neutralCurrentMass_pair_div_sq
    (F : (E → Bool) → (E → Bool) → (E → Bool) → ℝ) :
    (∑' N : (E → ℕ) × (E → ℕ),
      neutralCurrentMass s d J N.1 * neutralCurrentMass s d J N.2 *
        F (integerParity N.1) (integerParity N.2) (integerSupport (N.1 + N.2))) /
      neutralCurrentZ s d J ^ 2 =
    (∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
      ∑ ω, reserveWeight J ω * F P R (P ⊔ R ⊔ ω)) / (∑ P, cycleMass s d J P) ^ 2 := by
  rw [(hasSum_neutralCurrentMass_pair s d J F).tsum_eq, neutralCurrentZ_eq_sum_cycleMass,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero _
      (Finset.prod_pos fun e _ => Real.cosh_pos (J e)).ne')]

/-- An arbitrary joint test of the aggregate parity and pooled support. -/
theorem tsum_neutralCurrentMass_pooled_div_sq
    (F : (E → Bool) → (E → Bool) → ℝ) :
    (∑' N : (E → ℕ) × (E → ℕ),
      neutralCurrentMass s d J N.1 * neutralCurrentMass s d J N.2 *
        F (integerParity (N.1 + N.2)) (integerSupport (N.1 + N.2))) /
      neutralCurrentZ s d J ^ 2 = pooledMean s d J F := by
  simp only [integerParity_add]
  exact tsum_neutralCurrentMass_pair_div_sq s d J (fun P R => F (exteriorSpinXor P R))

/-- Mean for two independent integer currents with the same neutral law. -/
def neutralCurrentPairMean : ((E → Bool) → (E → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun F :=
    (∑' N : (E → ℕ) × (E → ℕ),
      neutralCurrentMass s d J N.1 * neutralCurrentMass s d J N.2 *
        F (integerParity (N.1 + N.2)) (integerSupport (N.1 + N.2))) /
      neutralCurrentZ s d J ^ 2
  map_add' F G := by
    rw [tsum_neutralCurrentMass_pooled_div_sq, tsum_neutralCurrentMass_pooled_div_sq,
      tsum_neutralCurrentMass_pooled_div_sq, map_add]
  map_smul' c F := by
    rw [tsum_neutralCurrentMass_pooled_div_sq, tsum_neutralCurrentMass_pooled_div_sq, map_smul]
    rfl

theorem neutralCurrentPairMean_apply (F : (E → Bool) → (E → Bool) → ℝ) :
    neutralCurrentPairMean s d J F =
    (∑' N : (E → ℕ) × (E → ℕ),
      neutralCurrentMass s d J N.1 * neutralCurrentMass s d J N.2 *
        F (integerParity (N.1 + N.2)) (integerSupport (N.1 + N.2))) /
      neutralCurrentZ s d J ^ 2 :=
  rfl

theorem neutralCurrentPairMean_eq_pooledMean :
    neutralCurrentPairMean s d J = pooledMean s d J :=
  LinearMap.ext (tsum_neutralCurrentMass_pooled_div_sq s d J)

theorem neutralCurrentPairMean_nonneg (hJ : 0 ≤ J) {F : (E → Bool) → (E → Bool) → ℝ}
    (hF : 0 ≤ F) : 0 ≤ neutralCurrentPairMean s d J F := by
  rw [neutralCurrentPairMean_apply]
  have hN := neutralCurrentMass_nonneg s d J hJ
  exact div_nonneg (tsum_nonneg fun N => mul_nonneg (mul_nonneg (hN N.1) (hN N.2)) (hF _ _))
    (sq_nonneg _)

variable [Fintype V]

theorem neutralCurrentPairMean_one : neutralCurrentPairMean s d J (fun _ _ => 1) = 1 := by
  have h := hasSum_neutralCurrentMass s d J
  rw [neutralCurrentPairMean_apply]
  simp only [mul_one]
  rw [(hasSum_real_pair h h).tsum_eq, ← sq, ← neutralCurrentZ_eq_sum_cycleMass,
    div_self (pow_ne_zero _ (neutralCurrentZ_pos s d J).ne')]

variable [DecidableEq V]

/-- The aggregate seam character is the square of the single ratio. -/
theorem neutralCurrentPairMean_simonChar (p : E → Bool) :
    neutralCurrentPairMean s d J (fun Q _ => simonChar false (seamCharge Q p)) =
      signedRatio s d J p ^ 2 := by
  have hc (U) : ∃ x, fkTwistCompatible s d (fun _ => false) U x :=
    ⟨fun _ => false, fun _ _ => rfl⟩
  have hp : exteriorSpinXor (fun _ => false) p = p := by
    funext e
    simp [exteriorSpinXor]
  rw [neutralCurrentPairMean_eq_pooledMean]
  simpa only [hc, ite_true, hp, sq] using pooledMean_charge s d J (fun _ => false) p

end TFIMCKG
