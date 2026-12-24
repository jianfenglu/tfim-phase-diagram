module

public import TFIMCKG.NewResults.Integer.Law
public import TFIMCKG.NewResults.Charge.Fourier

/-!
# Normalization of the neutral integer current

Appendix I.2.1, p. 108, L4542–4546 and Appendix I.6.1, p. 115, L4744.
The zero-field spin partition is the neutral factorial series times
the number of spin configurations. Normalizing the odd graph law
cancels the product of hyperbolic cosines.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

/-- Total factorial mass of all integer currents with even degree. -/
def neutralCurrentZ : ℝ := ∑' N, neutralCurrentMass s d J N

theorem hasSum_neutralCurrentMass :
    HasSum (neutralCurrentMass s d J)
      ((∏ e, Real.cosh (J e)) * ∑ P, cycleMass s d J P) := by
  simpa only [mul_one] using hasSum_neutralCurrentMass_parity s d J (fun _ => 1)

theorem neutralCurrentZ_eq_sum_cycleMass :
    neutralCurrentZ s d J = (∏ e, Real.cosh (J e)) * ∑ P, cycleMass s d J P :=
  (hasSum_neutralCurrentMass s d J).tsum_eq

/-- Mean of a test of the odd graph under the normalized count weights. -/
def neutralCurrentMean : ((E → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun F :=
    (∑' N, neutralCurrentMass s d J N * F (integerParity N)) / neutralCurrentZ s d J
  map_add' F G := by
    simp only [Pi.add_apply, mul_add]
    rw [Summable.tsum_add (hasSum_neutralCurrentMass_parity s d J F).summable
      (hasSum_neutralCurrentMass_parity s d J G).summable, add_div]
  map_smul' c F := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
      tsum_mul_left, mul_div_assoc]

theorem neutralCurrentMean_apply (F : (E → Bool) → ℝ) :
    neutralCurrentMean s d J F =
      (∑' N, neutralCurrentMass s d J N * F (integerParity N)) / neutralCurrentZ s d J :=
  rfl

theorem neutralCurrentMean_eq_cycleMass (F : (E → Bool) → ℝ) :
    neutralCurrentMean s d J F =
      (∑ P, cycleMass s d J P * F P) / ∑ P, cycleMass s d J P := by
  rw [neutralCurrentMean_apply, (hasSum_neutralCurrentMass_parity s d J F).tsum_eq,
    neutralCurrentZ_eq_sum_cycleMass, mul_div_mul_left _ _
      (Finset.prod_pos fun e _ => Real.cosh_pos (J e)).ne']

theorem neutralCurrentMean_nonneg (hJ : 0 ≤ J) {F : (E → Bool) → ℝ} (hF : 0 ≤ F) :
    0 ≤ neutralCurrentMean s d J F := by
  rw [neutralCurrentMean_apply]
  have hN := neutralCurrentMass_nonneg s d J hJ
  exact div_nonneg (tsum_nonneg fun N => mul_nonneg (hN N) (hF _)) (tsum_nonneg hN)

variable [Fintype V]

theorem neutralCurrentZ_pos : 0 < neutralCurrentZ s d J := by
  rw [neutralCurrentZ_eq_sum_cycleMass]
  exact mul_pos (Finset.prod_pos fun _ _ => Real.cosh_pos _) (sum_cycleMass_pos s d J)

theorem neutralCurrentMean_one : neutralCurrentMean s d J (fun _ => 1) = 1 := by
  simp only [neutralCurrentMean_apply, mul_one]
  exact div_self (neutralCurrentZ_pos s d J).ne'

variable [DecidableEq V]

/-- The spin sum accounts for precisely the number of spin configurations. -/
theorem exp_fieldLogZ_eq_card_mul_neutralCurrentZ :
    Real.exp (fieldLogZ s d J 0) =
      (Fintype.card (SpinConfig V) : ℝ) * neutralCurrentZ s d J := by
  rw [exp_fieldLogZ_eq_sum_cycleMass, neutralCurrentZ_eq_sum_cycleMass, mul_assoc]

theorem neutralCurrentZ_eq_exp_fieldLogZ_div_card :
    neutralCurrentZ s d J =
      Real.exp (fieldLogZ s d J 0) / (Fintype.card (SpinConfig V) : ℝ) := by
  rw [exp_fieldLogZ_eq_card_mul_neutralCurrentZ, mul_div_cancel_left₀ _ (by positivity)]

/-- A single seam character under the count law gives the signed spin ratio. -/
theorem neutralCurrentMean_simonChar (p : E → Bool) :
    neutralCurrentMean s d J (fun P => simonChar false (seamCharge P p)) =
      signedRatio s d J p := by
  rw [neutralCurrentMean_eq_cycleMass, div_eq_iff (sum_cycleMass_pos s d J).ne',
    signedRatio_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end TFIMCKG
