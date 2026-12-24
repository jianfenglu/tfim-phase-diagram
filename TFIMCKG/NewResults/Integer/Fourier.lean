module

public import TFIMCKG.NewResults.Integer.Mean

/-!
# The four charge sectors under the count law

Appendix I.2.1, p. 108, L4542 and Appendix I.6.1, p. 115, L4744–4748.
For the pair law the three nonconstant Fourier coefficients are squares.
In particular the two aggregate charges vanish together with mass at
least one quarter.
-/

public noncomputable section
namespace TFIMCKG

private theorem charge_sector_indicator (x y a b : ZMod 2) :
    4 * (if x = a ∧ y = b then (1 : ℝ) else 0) =
      1 + simonChar false a * simonChar false x + simonChar false b * simonChar false y +
        simonChar false (a + b) * simonChar false (x + y) := by
  have h (u v : ZMod 2) : 2 * (if u = v then (1 : ℝ) else 0) =
      1 + simonChar false v * simonChar false u := by
    rcases simonBit_eq_zero_or_one u with rfl | rfl <;>
      rcases simonBit_eq_zero_or_one v with rfl | rfl <;>
      norm_num [simonChar_zero, simonChar_one, spin]
  calc
    _ = (2 * (if x = a then (1 : ℝ) else 0)) * (2 * (if y = b then 1 else 0)) := by
      rw [mul_mul_mul_comm, ite_zero_mul_ite_zero, one_mul]
      norm_num
    _ = _ := by
      rw [h, h, simonChar_add, simonChar_add]
      ring

variable {V E : Type} [Fintype E]

private theorem charge_sector_fourier (W : ((E → Bool) → ℝ) →ₗ[ℝ] ℝ)
    (p q : E → Bool) (a b : ZMod 2) :
    4 * W (fun P => if seamCharge P p = a ∧ seamCharge P q = b then 1 else 0) =
      W (fun _ => 1) + simonChar false a * W (fun P => simonChar false (seamCharge P p)) +
        simonChar false b * W (fun P => simonChar false (seamCharge P q)) +
        simonChar false (a + b) *
          W (fun P => simonChar false (seamCharge P (exteriorSpinXor p q))) := by
  simp only [← smul_eq_mul, ← map_smul, ← map_add]
  refine congrArg W ?_
  funext P
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show exteriorSpinXor p q = (fun e => p e ^^ q e) from rfl, seamCharge_xor]
  exact charge_sector_indicator _ _ _ _

variable [Fintype V] [DecidableEq V] (s d : E → V) (J : E → ℝ)

/-- Fourier inversion for the individual odd graph, including both sectors
used in the opposite-charge estimate. -/
theorem neutralCurrentMean_fourier (p q : E → Bool) (a b : ZMod 2) :
    4 * neutralCurrentMean s d J
      (fun P => if seamCharge P p = a ∧ seamCharge P q = b then 1 else 0) =
      1 + simonChar false a * signedRatio s d J p + simonChar false b * signedRatio s d J q +
        simonChar false (a + b) * signedRatio s d J (exteriorSpinXor p q) := by
  rw [charge_sector_fourier, neutralCurrentMean_one, neutralCurrentMean_simonChar,
    neutralCurrentMean_simonChar, neutralCurrentMean_simonChar]

/-- Fourier inversion for the total edge multiplicities modulo two. -/
theorem neutralCurrentPairMean_fourier (p q : E → Bool) (a b : ZMod 2) :
    4 * neutralCurrentPairMean s d J
      (fun Q _ => if seamCharge Q p = a ∧ seamCharge Q q = b then 1 else 0) =
      1 + simonChar false a * signedRatio s d J p ^ 2 +
        simonChar false b * signedRatio s d J q ^ 2 +
        simonChar false (a + b) * signedRatio s d J (exteriorSpinXor p q) ^ 2 := by
  let W : ((E → Bool) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun F := neutralCurrentPairMean s d J (fun Q _ => F Q)
      map_add' F G := map_add (neutralCurrentPairMean s d J)
        (fun Q (_ : E → Bool) => F Q) (fun Q (_ : E → Bool) => G Q)
      map_smul' c F := map_smul (neutralCurrentPairMean s d J) c
        (fun Q (_ : E → Bool) => F Q) }
  simpa only [W, LinearMap.coe_mk, AddHom.coe_mk, neutralCurrentPairMean_one,
    neutralCurrentPairMean_simonChar] using charge_sector_fourier W p q a b

omit [DecidableEq V] in
/-- The one-quarter bound on zero aggregate charge, including coincident seams. -/
theorem one_div_four_le_neutralCurrentPairMean_zero_charge (p q : E → Bool) :
    1 / 4 ≤ neutralCurrentPairMean s d J
      (fun Q _ => if seamCharge Q p = 0 ∧ seamCharge Q q = 0 then 1 else 0) := by
  classical
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 4), neutralCurrentPairMean_fourier]
  simp only [add_zero, simonChar_zero, one_mul]
  exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))

end TFIMCKG
