module
public import TFIMCKG.GaussianCutWeights
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Dimension-free Hilbert–Schmidt estimates for the two endpoints. -/

@[expose] public noncomputable section

namespace TFIMCKG
open scoped BigOperators Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section
open scoped Matrix.Norms.Frobenius

/-- Unnormalized Hilbert–Schmidt norm. -/
def cutHSNorm (Y : Matrix n n ℂ) : ℝ := ‖Y‖

theorem cutHSNorm_sq (Y : Matrix n n ℂ) : cutHSNorm Y ^ 2 = gaussianHSNormSq Y := by
  unfold cutHSNorm gaussianHSNormSq
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have ht (a : ℝ) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := Real.rpow_natCast a 2
  simp only [ht]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem cutHSNorm_nonneg (Y : Matrix n n ℂ) : 0 ≤ cutHSNorm Y := norm_nonneg _

theorem cutHSNorm_sub_le (Y Z : Matrix n n ℂ) : cutHSNorm (Y-Z) ≤ cutHSNorm Y + cutHSNorm Z :=
  norm_sub_le _ _

theorem cutHSNorm_conjTranspose (Y : Matrix n n ℂ) : cutHSNorm Yᴴ = cutHSNorm Y :=
  Matrix.frobenius_norm_conjTranspose _

theorem cutHSNorm_sq_diff (Y Z : Matrix n n ℂ) :
    |gaussianHSNormSq Y - gaussianHSNormSq Z| ≤
      (cutHSNorm Y + cutHSNorm Z) * cutHSNorm (Y - Z) := by
  rw [← cutHSNorm_sq, ← cutHSNorm_sq]
  exact cut_abs_norm_sq_sub_le Y Z
end

section
open scoped Matrix.Norms.L2Operator

/-- Left multiplication in Hilbert–Schmidt norm costs only the spectral norm. -/
theorem cutHSNorm_mul_left (A Y : Matrix n n ℂ) :
    cutHSNorm (A*Y) ≤ ‖A‖ * cutHSNorm Y := by
  apply (sq_le_sq₀ (cutHSNorm_nonneg _) (mul_nonneg (norm_nonneg _) (cutHSNorm_nonneg _))).mp
  rw [mul_pow, cutHSNorm_sq, cutHSNorm_sq]
  unfold gaussianHSNormSq
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i j => ‖Y i j‖ ^ 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let x : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun i => Y i j)
  have h := Matrix.l2_opNorm_mulVec A x
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hh
  change (∑ i, ‖(A * Y) i j‖ ^ 2) ≤ ‖A‖ ^ 2 * ∑ i, ‖Y i j‖ ^ 2 at hh
  exact hh

/-- Right multiplication in Hilbert–Schmidt norm costs only the spectral norm. -/
theorem cutHSNorm_mul_right (Y A : Matrix n n ℂ) :
    cutHSNorm (Y*A) ≤ ‖A‖ * cutHSNorm Y := by
  have h := cutHSNorm_mul_left Aᴴ Yᴴ
  rw [← Matrix.conjTranspose_mul, cutHSNorm_conjTranspose,
      Matrix.l2_opNorm_conjTranspose, cutHSNorm_conjTranspose] at h
  exact h
end


section
open scoped Matrix.Norms.L2Operator

private theorem realTime_smul (Q X : Matrix n n ℂ) (v c : ℝ) :
    heisenbergTime Q (c • X) v = c • heisenbergTime Q X v := by
  simp only [heisenbergTime, Matrix.mul_smul, Matrix.smul_mul]

/-- The only norm inputs needed for the exact Gram comparison are
spectral-norm estimates on the filtered left endpoint. The right endpoint
is controlled by the proved modular frequency shift. -/
theorem gaussianCut_gradientDensity_of_filtered_bound
    {Q K : Matrix n n ℂ} (hQ : Q.IsHermitian) (hK : K.IsHermitian)
    (S Y : Matrix n n ℂ) {B D x ν : ℝ} (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (h1 : ∀ v z, ‖heisenbergTime Q (gaussianJump Q S z) v‖ ≤ B)
    (h2 : ∀ v z, ‖heisenbergTime K (gaussianJump K S z) v‖ ≤ B)
    (hδ : ∀ v z, ‖heisenbergTime Q (gaussianJump Q S z) v -
      heisenbergTime K (gaussianJump K S z) v‖ ≤ D * min 1 (Real.exp (-x + ν * |v|)))
    (v z : ℝ) :
    |gaussianHSNormSq (gaussianParentGradient Q S v z Y) -
     gaussianHSNormSq (gaussianParentGradient K S v z Y)| ≤
      (2 * B * D * cutHSNorm Y ^ 2) * (1 + Real.exp (z / 2 + 1 / 4))^2 *
        min 1 (Real.exp (-x + ν * |v|)) := by
  let L (H : Matrix n n ℂ) (z : ℝ) := heisenbergTime H (gaussianJump H S z) v
  let R (H : Matrix n n ℂ) := heisenbergTime H (gaussianRightEndpoint H S z) v
  let c := Real.exp (z / 2 + 1 / 4)
  let m := min 1 (Real.exp (-x + ν * |v|))
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hm : 0 ≤ m := le_min zero_le_one (Real.exp_pos _).le
  have shift {H : Matrix n n ℂ} (hH : H.IsHermitian) : R H = c • L H (z + 1) := by
    dsimp [R, c, L]
    rw [gaussianRightEndpoint_eq_shift hH, realTime_smul]
  have endpoint {H : Matrix n n ℂ} (hH : H.IsHermitian) (hN : ∀ z, ‖L H z‖ ≤ B) :
      cutHSNorm (gaussianParentGradient H S v z Y) ≤ B * (1 + c) * cutHSNorm Y := by
    change cutHSNorm (L H z * Y - Y * R H) ≤ _
    have hr : ‖R H‖ ≤ c * B := by
      rw [shift hH, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hN _) hc
    calc
      _ ≤ cutHSNorm (L H z * Y) + cutHSNorm (Y * R H) := cutHSNorm_sub_le _ _
      _ ≤ B * cutHSNorm Y + (c * B) * cutHSNorm Y :=
        add_le_add ((cutHSNorm_mul_left _ _).trans
          (mul_le_mul_of_nonneg_right (hN _) (cutHSNorm_nonneg _)))
          ((cutHSNorm_mul_right _ _).trans (mul_le_mul_of_nonneg_right hr (cutHSNorm_nonneg _)))
      _ = _ := by ring
  have hrδ : ‖R Q - R K‖ ≤ c * (D * m) := by
    rw [shift hQ, shift hK, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hδ v (z+1)) hc
  have hd : cutHSNorm (gaussianParentGradient Q S v z Y - gaussianParentGradient K S v z Y) ≤
      D * m * (1 + c) * cutHSNorm Y := by
    change cutHSNorm ((L Q z * Y - Y * R Q) - (L K z * Y - Y * R K)) ≤ _
    rw [show (L Q z * Y - Y * R Q) - (L K z * Y - Y * R K) =
      (L Q z - L K z) * Y - Y * (R Q - R K) by
        simp only [sub_mul, mul_sub]; abel_nf]
    calc
      _ ≤ cutHSNorm ((L Q z - L K z) * Y) + cutHSNorm (Y * (R Q - R K)) :=
        cutHSNorm_sub_le _ _
      _ ≤ (D*m) * cutHSNorm Y + (c*(D*m)) * cutHSNorm Y :=
        add_le_add ((cutHSNorm_mul_left _ _).trans
          (mul_le_mul_of_nonneg_right (hδ v z) (cutHSNorm_nonneg _)))
          ((cutHSNorm_mul_right _ _).trans (mul_le_mul_of_nonneg_right hrδ (cutHSNorm_nonneg _)))
      _ = _ := by ring
  refine (cutHSNorm_sq_diff _ _).trans ?_
  calc
    _ ≤ (B * (1+c) * cutHSNorm Y + B * (1+c) * cutHSNorm Y) *
          (D * m * (1+c) * cutHSNorm Y) :=
      mul_le_mul (add_le_add (endpoint hQ (h1 v)) (endpoint hK (h2 v))) hd
        (cutHSNorm_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg hB (by linarith)) (cutHSNorm_nonneg _))
          (mul_nonneg (mul_nonneg hB (by linarith)) (cutHSNorm_nonneg _)))
    _ = _ := by change _ = (2*B*D*cutHSNorm Y^2)*(1+c)^2*m; ring
/-- Dimension-free size bound for the actual doubled gradient. -/
theorem cutHSNorm_gradient_bound
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S Y : Matrix n n ℂ) {B : ℝ}
    (hB : ∀ v z, ‖heisenbergTime Q (gaussianJump Q S z) v‖ ≤ B)
    (v z : ℝ) :
    cutHSNorm (gaussianParentGradient Q S v z Y) ≤
      B * (1 + Real.exp (z / 2 + 1 / 4)) * cutHSNorm Y := by
  let L (z : ℝ) := heisenbergTime Q (gaussianJump Q S z) v
  let R := heisenbergTime Q (gaussianRightEndpoint Q S z) v
  let c := Real.exp (z / 2 + 1 / 4)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hr : ‖R‖ ≤ c * B := by
    dsimp [R, c]
    rw [gaussianRightEndpoint_eq_shift hQ, realTime_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hB _ _) hc
  change cutHSNorm (L z * Y - Y * R) ≤ B * (1+c) * cutHSNorm Y
  calc
    _ ≤ cutHSNorm (L z * Y) + cutHSNorm (Y * R) := cutHSNorm_sub_le _ _
    _ ≤ B * cutHSNorm Y + (c * B) * cutHSNorm Y :=
      add_le_add ((cutHSNorm_mul_left _ _).trans
        (mul_le_mul_of_nonneg_right (hB _ _) (cutHSNorm_nonneg _)))
        ((cutHSNorm_mul_right _ _).trans (mul_le_mul_of_nonneg_right hr (cutHSNorm_nonneg _)))
    _ = _ := by ring

/-- Lift exact left-filter spectral estimates all the way to the local
Gaussian parent form, with an explicit volume-independent cost. -/
theorem gaussianParentProposalForm_cut_of_filtered_bound [Nonempty n]
    {Q K : Matrix n n ℂ} (hQ : Q.IsHermitian) (hK : K.IsHermitian)
    (S Y : Matrix n n ℂ) {B D x ν θ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hν : θ*ν < 2*Real.pi)
    (h1 : ∀ v z, ‖heisenbergTime Q (gaussianJump Q S z) v‖ ≤ B)
    (h2 : ∀ v z, ‖heisenbergTime K (gaussianJump K S z) v‖ ≤ B)
    (hδ : ∀ v z, ‖heisenbergTime Q (gaussianJump Q S z) v -
      heisenbergTime K (gaussianJump K S z) v‖ ≤ D * min 1 (Real.exp (-x + ν * |v|))) :
    |gaussianParentProposalForm Q S Y - gaussianParentProposalForm K S Y| ≤
      (2 * B * D * cutHSNorm Y ^ 2) *
        (∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) *
        ((∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi - θ * ν) * |v|)) *
         Real.exp (-θ * x)) :=
  gaussianParentProposalForm_cut_of_density hQ hK S Y (by positivity) hθ0 hθ1 hν
    (gaussianCut_gradientDensity_of_filtered_bound hQ hK S Y hB hD h1 h2 hδ)

end

end TFIMCKG
