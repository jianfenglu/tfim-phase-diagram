module

public import TFIMCKG.RegionalDissipativeCut
public import TFIMCKG.GaussianOperatorGain

/-! A regular real-time representation of the *physical* Gaussian coherent
correction. The imaginary modular shifts can be eliminated exactly, before
applying any operator-norm bound. -/

@[expose] public noncomputable section

namespace TFIMCKG
open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Completing the square for an arbitrary modular shift. -/
theorem gaussianModularAt_jump_shift {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (s z : ℝ) :
    gaussianModularAt Q (gaussianJump Q S z) s =
      Real.exp (s*z+s^2) • gaussianJump Q S (z+2*s) := by
  unfold gaussianModularAt
  rw [gaussianJump_eq_bohrMultiplier hQ, gaussianJump_eq_bohrMultiplier hQ,
    exp_mul_bohrMultiplier_mul_exp hQ, real_smul_bohrMultiplier]
  congr 1
  funext ω
  have hex : Real.exp (s * ω) * Real.exp (-((ω-z)^2)/4) =
      Real.exp (s*z+s^2) * Real.exp (-((ω-(z+2*s))^2)/4) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    _ = (((Real.exp (s*ω) * Real.exp (-((ω-z)^2)/4) : ℝ) : ℂ) *
      (gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ)) := by push_cast; ring
    _ = _ := by rw [hex]; push_cast; ring

private theorem cModMul (Q A B : Matrix n n ℂ) (s : ℝ) :
    gaussianModularAt Q (A*B) s = gaussianModularAt Q A s * gaussianModularAt Q B s := by
  let C := (s : ℂ) • Q
  have hex : NormedSpace.exp (-C) * NormedSpace.exp C = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl C).neg_left, neg_add_cancel, NormedSpace.exp_zero]
  simp only [gaussianModularAt, Complex.ofReal_neg, neg_smul]
  change NormedSpace.exp C * (A*B) * NormedSpace.exp (-C) =
    (NormedSpace.exp C*A*NormedSpace.exp (-C))*(NormedSpace.exp C*B*NormedSpace.exp (-C))
  rw [show (NormedSpace.exp C*A*NormedSpace.exp (-C))*(NormedSpace.exp C*B*NormedSpace.exp (-C)) =
    NormedSpace.exp C*A*(NormedSpace.exp (-C)*NormedSpace.exp C)*B*NormedSpace.exp (-C) by
    simp only [mul_assoc], hex, mul_one, mul_assoc (NormedSpace.exp C) A B]

/-- The two frequency-dependent amplitudes cancel exactly in the rate product. -/
theorem gaussianModularAt_jumpRate_shift {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (hS : S.IsHermitian) (s z : ℝ) :
    gaussianModularAt Q ((gaussianJump Q S z)ᴴ * gaussianJump Q S z) s =
      Real.exp (2*s^2) • (gaussianJump Q S (-z+2*s) * gaussianJump Q S (z+2*s)) := by
  rw [cModMul, gaussianJump_conjTranspose hQ, hS.eq, gaussianModularAt_jump_shift hQ,
    gaussianModularAt_jump_shift hQ, smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add]
  congr 2; ring

private theorem cModBohr {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ) (s : ℝ) :
    gaussianModularAt Q T s = bohrMultiplier hQ (fun ω => (Real.exp (s*ω) : ℂ)) T := by
  conv_lhs => rw [← bohrMultiplier_one hQ T]
  simp only [gaussianModularAt, exp_mul_bohrMultiplier_mul_exp hQ, mul_one]

/-- The unbounded-frequency tanh multiplier is given by the difference of two
quarter-modular shifts followed by the regular, absolutely integrable sech kernel. -/
theorem gaussianTanh_eq_sech_modular {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ) :
    bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T =
      ∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q
        (gaussianModularAt Q T (1/4) - gaussianModularAt Q T (-1/4)) v := by
  rw [integral_gaussianParentTimeWeight_heisenbergTime hQ, cModBohr hQ, cModBohr hQ,
    ← bohrMultiplier_sub_filter, bohrMultiplier_comp]
  congr 1
  funext ω
  rw [gaussianParentBohrTimeMultiplier_eq, show (1/4:ℝ)*ω=ω/4 by ring,
    show (-1/4:ℝ)*ω= -(ω/4) by ring]
  have h := Real.cosh_pos (ω/4)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  push_cast
  field_simp [show (Real.cosh (ω/4):ℂ) ≠ 0 by exact_mod_cast h.ne']

private def cTime (Q : Matrix n n ℂ) (v : ℝ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (LinearMap.mulLeftRight ℝ
    (NormedSpace.exp ((Complex.I*(v:ℂ)) • Q), NormedSpace.exp ((-Complex.I*(v:ℂ)) • Q))).toContinuousLinearMap

private def cMod (Q : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (LinearMap.mulLeftRight ℝ
    (NormedSpace.exp ((s:ℂ) • Q), NormedSpace.exp ((↑(-s):ℂ) • Q))).toContinuousLinearMap

/-- Evolved, amplitude-normalized integrand. No imaginary-time propagation or
frequency-dependent growing scalar remains. -/
def shiftedRatePair (Q S : Matrix n n ℂ) (s v z : ℝ) : Matrix n n ℂ :=
  Real.exp (2*s^2) •
    (heisenbergTime Q (gaussianJump Q S (-z+2*s)) v *
      heisenbergTime Q (gaussianJump Q S (z+2*s)) v)

theorem shiftedRatePair_exact {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (hS : S.IsHermitian) (s v z : ℝ) :
    heisenbergTime Q (gaussianModularAt Q ((gaussianJump Q S z)ᴴ * gaussianJump Q S z) s) v =
      shiftedRatePair Q S s v z := by
  rw [gaussianModularAt_jumpRate_shift hQ S hS, shiftedRatePair, ← heisenbergTime_mul]
  exact (map_smul (cTime Q v) _ _)

theorem integrable_shiftedRatePair {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (hS : S.IsHermitian) (s v : ℝ) :
    gaussianBochnerIntegrable (fun z => gaussianWeight z • shiftedRatePair Q S s v z) := by
  simp_rw [← shiftedRatePair_exact hQ S hS]
  exact integrable_weighted_gaussianJump hQ S
    (fun J => cTime Q v (cMod Q s (Jᴴ*J))) (by fun_prop)

theorem gaussianModularAt_rate_realTime {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) (s v : ℝ) :
    heisenbergTime Q (gaussianModularAt Q (gaussianRateOperator Q p) s) v =
      ∑ a, ∫ z : ℝ, gaussianWeight z • shiftedRatePair Q (p a) s v z := by
  let L := (cTime Q v).comp (cMod Q s)
  change L (∑ a, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  let F (z : ℝ) := gaussianWeight z • ((gaussianJump Q (p a) z)ᴴ * gaussianJump Q (p a) z)
  have hF := integrable_weighted_gaussianJump hQ (p a) (fun J => Jᴴ*J) (by fun_prop)
  change L (∫ z : ℝ, F z) = _
  have hcomm : (∫ z : ℝ, L (F z)) = L (∫ z : ℝ, F z) := L.integral_comp_comm (φ := F) hF
  rw [← hcomm]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [F]
  rw [map_smul]
  exact congrArg (gaussianWeight z • ·) (shiftedRatePair_exact hQ (p a) (hp a) s v z)

/-- Literal physical coherent correction as a difference of two regular, nested
integrals over real times and frequencies, for any Hermitian proposal family. -/
theorem gaussianCoherent_realTime_shifted_integral {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) :
    gaussianCoherent hQ p = (Complex.I/2) • ∫ v : ℝ, gaussianParentTimeWeight v •
      ((∑ a, ∫ z : ℝ, gaussianWeight z • shiftedRatePair Q (p a) (1/4) v z) -
        (∑ a, ∫ z : ℝ, gaussianWeight z • shiftedRatePair Q (p a) (-1/4) v z)) := by
  rw [gaussianCoherent, gaussianTanh_eq_sech_modular hQ]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  congr 1
  simp only [← gaussianModularAt_rate_realTime hQ p hp]
  exact map_sub (cTime Q v) _ _

end TFIMCKG
