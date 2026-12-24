module

public import TFIMCKG.GaussianFormIdentity

/-! Exact operator recombination for §4.1. This file treats the whole frequency
family, not a model of independent scalar jumps. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two filters multiply pointwise under composition, including degenerate
Bohr frequencies. -/
theorem bohrMultiplier_comp {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (f g : ℝ → ℂ) (T : Matrix n n ℂ) :
    bohrMultiplier hQ f (bohrMultiplier hQ g T) =
      bohrMultiplier hQ (fun ω => f ω * g ω) T := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let A := Uᴴ * T * U
  let B := Matrix.of (fun i j => g (hQ.eigenvalues i - hQ.eigenvalues j) * A i j)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hinner : Uᴴ * (U * B * Uᴴ) * U = B := by
    calc
      _ = (Uᴴ * U) * B * (Uᴴ * U) := by simp only [mul_assoc]
      _ = _ := by simp only [hU, one_mul, mul_one]
  unfold bohrMultiplier
  change U *
    (Matrix.of fun i j => f (hQ.eigenvalues i - hQ.eigenvalues j) *
      (Uᴴ * (U * B * Uᴴ) * U) i j) * Uᴴ = _
  rw [hinner]
  congr 2
  ext i j
  simp only [B, Matrix.of_apply, A, U, mul_assoc]

@[simp] theorem bohrMultiplier_one {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ) :
    bohrMultiplier hQ (fun _ => 1) T = T := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  unfold bohrMultiplier
  simp only [one_mul]
  change U * (Uᴴ * T * U) * Uᴴ = _
  calc
    _ = (U * Uᴴ) * T * (U * Uᴴ) := by simp only [mul_assoc]
    _ = _ := by simp only [hU, one_mul, mul_one]

theorem bohrMultiplier_add_filter {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (f g : ℝ → ℂ) (T : Matrix n n ℂ) :
    bohrMultiplier hQ (fun ω => f ω + g ω) T =
      bohrMultiplier hQ f T + bohrMultiplier hQ g T := by
  simp only [bohrMultiplier_eq_sum, add_smul, Finset.sum_add_distrib]

theorem bohrMultiplier_sub_filter {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (f g : ℝ → ℂ) (T : Matrix n n ℂ) :
    bohrMultiplier hQ (fun ω => f ω - g ω) T =
      bohrMultiplier hQ f T - bohrMultiplier hQ g T := by
  simp only [bohrMultiplier_eq_sum, sub_smul, Finset.sum_sub_distrib]

theorem bohrMultiplier_smul_filter {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (c : ℂ) (f : ℝ → ℂ) (T : Matrix n n ℂ) :
    bohrMultiplier hQ (fun ω => c * f ω) T =
      c • bohrMultiplier hQ f T := by
  simp only [bohrMultiplier_eq_sum, Finset.smul_sum, smul_smul]

private theorem hamiltonian_exp_mul_exp (Q : Matrix n n ℂ) (c : ℝ) :
    NormedSpace.exp ((c : ℂ) • Q) * NormedSpace.exp ((↑(-c) : ℂ) • Q) = 1 := by
  let A : Matrix n n ℂ := (c : ℂ) • Q
  rw [Complex.ofReal_neg, neg_smul]
  change NormedSpace.exp A * NormedSpace.exp (-A) = 1
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

private theorem gibbsFourthRoot_eq_exp [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) :
    gibbsFourthRoot Q hQ = (Real.sqrt (Real.sqrt (partitionFunction Q)))⁻¹ •
      NormedSpace.exp ((↑(-(1/4 : ℝ)) : ℂ) • Q) := by
  unfold gibbsFourthRoot gibbsWeight
  rw [← neg_smul]
  rfl

/-- The left coherent/anticommutator factor, conjugated to Hilbert--Schmidt
coordinates, equals the real-time average of the original rate. -/
theorem gaussian_left_loss_fourthRoot [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (T : Matrix n n ℂ) :
    let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
    let R := gibbsFourthRoot Q hQ
    R * ((1/2 : ℂ) • (T + B)) = (bohrMultiplier hQ gaussianParentBohrTimeMultiplier T) * R := by
  let t (ω : ℝ) := (Real.tanh (ω/4) : ℂ)
  let f (ω : ℝ) := (1/2 : ℂ) * (1 + t ω)
  have hF :
      bohrMultiplier hQ f T =
        (1/2 : ℂ) • (T + bohrMultiplier hQ t T) := by
    rw [bohrMultiplier_smul_filter, bohrMultiplier_add_filter, bohrMultiplier_one]
  let E := NormedSpace.exp ((↑(-(1/4 : ℝ)) : ℂ) • Q)
  let W := NormedSpace.exp ((↑(-(-(1/4 : ℝ))) : ℂ) • Q)
  let M := bohrMultiplier hQ gaussianParentBohrTimeMultiplier T
  have heq : E * bohrMultiplier hQ f T * W = M := by
    dsimp only [E, W, M]
    rw [exp_mul_bohrMultiplier_mul_exp hQ (-(1/4 : ℝ))]
    congr 1
    funext ω
    have hsc : (-(1/4 : ℝ)) * ω = -ω/4 := by ring
    rw [hsc, ← (gaussianParent_loss_coefficients ω).1]
    unfold f t
    ring
  have hWE : W * E = 1 := by
    simpa [W, E] using hamiltonian_exp_mul_exp Q (1/4)
  have heq' := congrArg (fun A : Matrix n n ℂ => A * E) heq
  have hL : E * bohrMultiplier hQ f T = M * E := by
    simpa only [mul_assoc, hWE, mul_one] using heq'
  change gibbsFourthRoot Q hQ * ((1/2 : ℂ) • (T + bohrMultiplier hQ t T)) =
    M * gibbsFourthRoot Q hQ
  rw [← hF, gibbsFourthRoot_eq_exp, Matrix.smul_mul, Matrix.mul_smul, hL]

/-- The right coherent/anticommutator factor requires the opposite sign of
the modular conjugation but gives the very same time-averaged rate. -/
theorem gaussian_right_loss_fourthRoot [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (T : Matrix n n ℂ) :
    let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
    let R := gibbsFourthRoot Q hQ
    ((1/2 : ℂ) • (T - B)) * R = R * (bohrMultiplier hQ gaussianParentBohrTimeMultiplier T) := by
  let t (ω : ℝ) := (Real.tanh (ω/4) : ℂ)
  let f (ω : ℝ) := (1/2 : ℂ) * (1 - t ω)
  have hF :
      bohrMultiplier hQ f T =
        (1/2 : ℂ) • (T - bohrMultiplier hQ t T) := by
    rw [bohrMultiplier_smul_filter, bohrMultiplier_sub_filter, bohrMultiplier_one]
  let E := NormedSpace.exp ((↑(-(1/4 : ℝ)) : ℂ) • Q)
  let W := NormedSpace.exp (((1/4 : ℝ) : ℂ) • Q)
  let M := bohrMultiplier hQ gaussianParentBohrTimeMultiplier T
  have heq : W * bohrMultiplier hQ f T * E = M := by
    dsimp only [E, W, M]
    rw [exp_mul_bohrMultiplier_mul_exp hQ (1/4 : ℝ)]
    congr 1
    funext ω
    have hsc : (1/4 : ℝ) * ω = ω/4 := by ring
    rw [hsc, ← (gaussianParent_loss_coefficients ω).2]
    unfold f t
    ring
  have hEW : E * W = 1 := by
    simpa [W, E] using hamiltonian_exp_mul_exp Q (-(1/4 : ℝ))
  have heq' := congrArg (fun A : Matrix n n ℂ => E * A) heq
  have hR : bohrMultiplier hQ f T * E = E * M := by
    simpa only [← mul_assoc, hEW, one_mul] using heq'
  change ((1/2 : ℂ) • (T - bohrMultiplier hQ t T)) * gibbsFourthRoot Q hQ =
    gibbsFourthRoot Q hQ * M
  rw [← hF, gibbsFourthRoot_eq_exp, Matrix.smul_mul, Matrix.mul_smul, hR]

variable {ι : Type*} [Fintype ι]

/-- The gain portion of the literal observable dynamics. -/
def gaussianObservableGain (Q : Matrix n n ℂ) (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∑ a : ι, ∫ z : ℝ, gaussianWeight z •
    ((gaussianJump Q (p a) z)ᴴ * A * gaussianJump Q (p a) z)

private theorem gaussianObservableGain_split {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    let T := gaussianRateOperator Q p
    let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
    gaussianHeisenberg hQ p A =
      gaussianObservableGain Q p A + (-(1/2 : ℂ)) • ((T+B)*A + A*(T-B)) := by
  have hterm (a : ι) := integral_gaussian_dissipation_split hQ (p a) A
    (fun J => Jᴴ*A*J) (by fun_prop)
  simp only [gaussianHeisenberg, heisenbergJumpDissipator, gaussianCoherent,
    gaussianRateOperator, gaussianObservableGain]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hc : Complex.I * (Complex.I / 2) = -(1/2 : ℂ) := by
    rw [← mul_div_assoc, Complex.I_mul_I]
    ring
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul,
    hc, Matrix.add_mul, Matrix.mul_sub, neg_smul]
  abel

/-- Exact loss decomposition of the negative doubled generator, with the
original coherent term already absorbed in the common time-averaged multiplier.
Only the genuine KMS-sandwiched gain remains to be matched against the two
mixed gradient covariances. -/
theorem neg_gaussianDoubledGenerator_eq_losses_sub_gain [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ)
    (hp : ∀ a, (p a).IsHermitian) (A : Matrix n n ℂ) :
    let T := gaussianRateOperator Q p
    let M := (∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q T v)
    let Y := kmsSandwich Q hQ A;
    -(gaussianDoubledGenerator hQ p Y) =
      M * Y + Y * M - kmsSandwich Q hQ (gaussianObservableGain Q p A) := by
  let T := gaussianRateOperator Q p
  let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
  let R := gibbsFourthRoot Q hQ
  let M := bohrMultiplier hQ gaussianParentBohrTimeMultiplier T
  let Y := kmsSandwich Q hQ A
  change -(gaussianDoubledGenerator hQ p Y) =
    (∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q T v) * Y +
      Y * (∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q T v) -
        kmsSandwich Q hQ (gaussianObservableGain Q p A)
  rw [integral_gaussianParentTimeWeight_heisenbergTime hQ]
  rw [show Y = kmsSandwich Q hQ A from rfl,
    gaussianDoubledGenerator_kmsSandwich hQ p hp, gaussianObservableGain_split]
  have hl : R * ((1/2 : ℂ) • (T+B)) = M * R := gaussian_left_loss_fourthRoot hQ T
  have hr : ((1/2 : ℂ) • (T-B)) * R = R * M := gaussian_right_loss_fourthRoot hQ T
  have hhalf : (1/2 : ℂ) • ((T+B)*A + A*(T-B)) =
    ((1/2 : ℂ) • (T+B))*A + A*((1/2 : ℂ) • (T-B)) := by
    rw [smul_add]
    congr 1
    · rw [Matrix.smul_mul]
    · rw [Matrix.mul_smul]
  change -(R * (gaussianObservableGain Q p A + (-(1/2 : ℂ)) • ((T+B)*A + A*(T-B))) * R) =
    M * (R * A * R) + (R * A * R) * M - R * gaussianObservableGain Q p A * R
  rw [neg_smul, hhalf]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
  have hleft : R * (((1/2 : ℂ) • (T+B))*A) * R = M * (R * A * R) := by
    rw [← mul_assoc R _ A, hl]
    simp only [mul_assoc]
  have hright : R * (A*((1/2 : ℂ) • (T-B))) * R = (R*A*R) * M := by
    rw [← mul_assoc R A _, mul_assoc (R*A), hr]
    simp only [mul_assoc]
  rw [hleft, hright]
  abel

/-- The exact real-time conjugation preserves products, including time-zero
and degenerate-spectrum cases. -/
theorem heisenbergTime_mul (Q A B : Matrix n n ℂ) (v : ℝ) :
    heisenbergTime Q (A * B) v = heisenbergTime Q A v * heisenbergTime Q B v := by
  let C : Matrix n n ℂ := (Complex.I * (v : ℂ)) • Q
  let U := NormedSpace.exp C
  let W := NormedSpace.exp (-C)
  have hNeg : (-Complex.I * (v : ℂ)) • Q = -C := by
    dsimp only [C]
    rw [neg_mul, neg_smul]
  have hWU : W * U = 1 := by
    dsimp only [W, U]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl C).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  simp only [heisenbergTime, hNeg]
  change U * (A * B) * W = (U*A*W)*(U*B*W)
  calc
    _ = U*A*(W*U)*B*W := by rw [hWU, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- Real-time conjugation commutes with the Hilbert-space adjoint. -/
theorem heisenbergTime_conjTranspose {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (v : ℝ) :
    (heisenbergTime Q A v)ᴴ = heisenbergTime Q Aᴴ v := by
  let C : Matrix n n ℂ := (Complex.I * (v : ℂ)) • Q
  have hNeg : (-Complex.I * (v : ℂ)) • Q = -C := by
    dsimp only [C]
    rw [neg_mul, neg_smul]
  have hC : Cᴴ = -C := by
    dsimp only [C]
    simp [Matrix.conjTranspose_smul, hQ.eq]
  simp only [heisenbergTime, hNeg]
  change (NormedSpace.exp C * A * NormedSpace.exp (-C))ᴴ =
    NormedSpace.exp C * Aᴴ * NormedSpace.exp (-C)
  simp only [Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_neg, hC, neg_neg, mul_assoc]

private def heisenbergTimeCLM (Q : Matrix n n ℂ) (v : ℝ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (LinearMap.mulLeftRight ℝ
    (NormedSpace.exp ((Complex.I * (v : ℂ)) • Q),
      NormedSpace.exp ((-Complex.I * (v : ℂ)) • Q))).toContinuousLinearMap

private theorem heisenbergTimeCLM_apply (Q A : Matrix n n ℂ) (v : ℝ) :
    heisenbergTimeCLM Q v A = heisenbergTime Q A v := rfl

/-- Frequency-integrated square of the actual transformed left jump, at one
fixed real time. -/
theorem integral_gaussian_left_loss_at_time {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (v : ℝ) :
    (∫ z : ℝ, gaussianWeight z •
      ((heisenbergTime Q (gaussianJump Q S z) v)ᴴ * heisenbergTime Q (gaussianJump Q S z) v)) =
      heisenbergTime Q
        (∫ z : ℝ, gaussianWeight z • ((gaussianJump Q S z)ᴴ * gaussianJump Q S z)) v := by
  let F (z : ℝ) := gaussianWeight z • ((gaussianJump Q S z)ᴴ * gaussianJump Q S z)
  have hF := integrable_weighted_gaussianJump hQ S (fun J => Jᴴ * J) (by fun_prop)
  let L := heisenbergTimeCLM Q v
  change _ = L (∫ z : ℝ, F z)
  have hcomm : (∫ z : ℝ, L (F z)) = L (∫ z : ℝ, F z) :=
    L.integral_comp_comm (φ := F) hF
  rw [← hcomm]
  apply integral_congr_ae
  filter_upwards with z
  rw [heisenbergTime_conjTranspose hQ, ← heisenbergTime_mul]
  change gaussianWeight z • (L ((gaussianJump Q S z)ᴴ * gaussianJump Q S z)) = L (F z)
  exact (map_smul L _ _).symm

/-- Frequency-integrated square of the actual rotated right endpoint.
Hermiticity of the proposal is precisely what allows the reflection. -/
theorem integral_gaussian_right_loss_at_time {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (hS : S.IsHermitian) (v : ℝ) :
    (∫ z : ℝ, gaussianWeight z •
      (heisenbergTime Q (gaussianRightEndpoint Q S z) v *
        (heisenbergTime Q (gaussianRightEndpoint Q S z) v)ᴴ)) =
      heisenbergTime Q
        (∫ z : ℝ, gaussianWeight z • ((gaussianJump Q S z)ᴴ * gaussianJump Q S z)) v := by
  let E (J : Matrix n n ℂ) := NormedSpace.exp ((1/2 : ℂ) • Q) * J *
    NormedSpace.exp ((-1/2 : ℂ) • Q)
  let F (z : ℝ) := gaussianWeight z •
    (gaussianRightEndpoint Q S z * (gaussianRightEndpoint Q S z)ᴴ)
  have hF := integrable_weighted_gaussianJump hQ S
    (fun J => E J * (E J)ᴴ) (by unfold E; fun_prop)
  rw [← integral_gaussianRightEndpoint_loss_eq_left hQ hS]
  let L := heisenbergTimeCLM Q v
  change _ = L (∫ z : ℝ, F z)
  have hcomm : (∫ z : ℝ, L (F z)) = L (∫ z : ℝ, F z) :=
    L.integral_comp_comm (φ := F) hF
  rw [← hcomm]
  apply integral_congr_ae
  filter_upwards with z
  rw [heisenbergTime_conjTranspose hQ, ← heisenbergTime_mul]
  change gaussianWeight z • (L (gaussianRightEndpoint Q S z *
      (gaussianRightEndpoint Q S z)ᴴ)) = L (F z)
  exact (map_smul L _ _).symm

/-- The two diagonal square terms of the exact gradient both give the common
time-averaged rate appearing in the negative doubled generator. -/
theorem gaussianParent_integrated_diagonal_losses
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) :
    let M := (∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q (gaussianRateOperator Q p) v)
    (∫ v : ℝ, gaussianParentTimeWeight v • (∑ a : ι, ∫ z : ℝ, gaussianWeight z •
       ((heisenbergTime Q (gaussianJump Q (p a) z) v)ᴴ *
         heisenbergTime Q (gaussianJump Q (p a) z) v))) = M ∧
    (∫ v : ℝ, gaussianParentTimeWeight v • (∑ a : ι, ∫ z : ℝ, gaussianWeight z •
       (heisenbergTime Q (gaussianRightEndpoint Q (p a) z) v *
         (heisenbergTime Q (gaussianRightEndpoint Q (p a) z) v)ᴴ))) = M := by
  have hsum (v : ℝ) :
      (∑ a : ι, heisenbergTime Q (∫ z : ℝ, gaussianWeight z •
        ((gaussianJump Q (p a) z)ᴴ * gaussianJump Q (p a) z)) v) =
        heisenbergTime Q (gaussianRateOperator Q p) v := by
    let L := heisenbergTimeCLM Q v
    change (∑ a : ι, L (∫ z : ℝ, gaussianWeight z •
      ((gaussianJump Q (p a) z)ᴴ * gaussianJump Q (p a) z))) = L (gaussianRateOperator Q p)
    rw [gaussianRateOperator, map_sum]
  constructor
  · simp_rw [integral_gaussian_left_loss_at_time hQ, hsum]
  · simp_rw [fun a : ι => integral_gaussian_right_loss_at_time hQ (p a) (hp a), hsum]

end TFIMCKG
