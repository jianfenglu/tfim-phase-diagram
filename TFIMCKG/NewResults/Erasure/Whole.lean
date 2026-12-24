module

public import TFIMCKG.NewResults.Erasure.Telescope
public import TFIMCKG.NewResults.Erasure.Interior

/-! Whole-square (L.4) from the pointwise short-root budget.
The scalar is a Gibbs-weighted trace. The error is the sum of the
prefix errors from L5801. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder ContinuousFunctionalCalculus

private theorem whole_erasure_constant (L : ℕ) {u v q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) :
    let C := 2 + 2*u + v
    (L : ℝ)^2 * (2 * (1/4 * (3 * (u*q))) * Real.exp (v * L)) ≤
      Real.exp (C * ((L : ℝ)+1)) * q ∧
    Real.exp (v * L) ≤ Real.exp (C * ((L : ℝ)+1)) := by
  intro C
  have hL : (0:ℝ) ≤ L := by positivity
  have he : 2 * L + 2*u + v * L ≤ C * ((L : ℝ) + 1) := by
    unfold C
    nlinarith [mul_nonneg hu hL]
  refine ⟨?_, Real.exp_le_exp.mpr (by linarith)⟩
  have h1 : (L : ℝ)^2 ≤ Real.exp (2*L) := by
    rw [show (2:ℝ)*L = L + (L : ℝ) by ring, Real.exp_add, sq]
    have hl : (L : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    exact mul_self_le_mul_self hL hl
  have h2 : 3/2 * u ≤ Real.exp (2*u) := by linarith [Real.add_one_le_exp (2*u)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hq)
  rw [Real.exp_add, Real.exp_add]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) (Real.exp_pos (v*L)).le) hq using 1
  ring

/-- Whole-square erasure. For each m above the local imaginary-time
threshold the two estimates use the same trace scalar and the same
constant. The input to this statement is just the pointwise defect
budget in the definition of TFIMWholeErasure. -/
theorem tfim_wholeErasure (K g : ℝ) : TFIMWholeErasure K g := by
  obtain ⟨n, hn⟩ := exists_nat_gt (10 * max |K| |g|)
  refine ⟨n, fun m hle hm A hA => ?_⟩
  let s := (2 * (m : ℝ))⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hsmall : 10 * max |K| |g| * |s| ≤ 1/2 := by
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast hle
    rw [abs_of_pos hs]
    unfold s
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  let v := 384 * |K| * s
  have hv : 0 ≤ v := by unfold v; positivity
  refine ⟨2 + 2*A^s + v, by positivity, ?_⟩
  intro L b _ Y hy h1 hd _ σ
  let R := (Y^2)^s
  let F := R * σ^(-s)
  let a := (σ * F).trace
  have hinv : σ^(-s) * σ^s = 1 :=
    CFC.rpow_neg_mul_rpow s (gibbsDensity _ (hamiltonian_isHermitian L b K g)).posDef.isStrictlyPositive
  have hF : F * σ^s = R := by rw [show F = R * σ^(-s) from rfl, mul_assoc, hinv, mul_one]
  let q := gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y
  have hq : 0 ≤ q := gaussianParentForm_nonneg _ _ _
  obtain ⟨hcost, hcost'⟩ := whole_erasure_constant L (Real.rpow_nonneg hA.le s)
    hv (Real.rpow_nonneg hq s)
  have hvL : v * (L : ℝ) = 384 * |K| * L * s := by unfold v; ring
  rw [hvL] at hcost hcost'
  refine ⟨a, ?_, ?_⟩
  · have ht := erasure_telescope hm b hsmall F (erasure_commutator_le hm b K g Y hA hd)
    change schattenEven m ((F - a • (1 : SpinCutMatrix (Site L))) * σ^s) ≤ _ at ht
    rw [sub_mul, hF, Matrix.smul_mul, one_mul] at ht
    exact ht.trans hcost
  · have ht := erasure_row_cost hm b hsmall (le_refl (L*L)) F
    change schattenEven m (spinPrefix (erasureSites L (L*L)) σ F * σ^s) ≤
      schattenEven m (F * σ^s) * _ at ht
    have hr : schattenEven m R = 1 := (schattenEven_unit_root hy h1 hm).2
    rw [erasureSites_full, spinPrefix_univ, Matrix.smul_mul, one_mul, hF, hr, one_mul] at ht
    exact ht.trans hcost'

end TFIMCKG
